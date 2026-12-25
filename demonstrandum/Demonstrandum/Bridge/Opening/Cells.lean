module

public import Demonstrandum.Bridge.Opening.Entry
public import Demonstrandum.Bridge.Opening.Grounds
public import Demonstrandum.Bridge.Opening.CheckedStage
public import Demonstrandum.Bridge.Goal.Deployed

/-!
# The cells of a table of services

A table of services answers the operations of code by random oracles: the line's cell at the
bytes said so far, and one primitive for all of its hashes. This module compares a run of code
under the table with the acceptance of a proof on a line of wire messages
(`Demonstrandum.Opening.wireAccepts`), by fixing every answer at once.

**The cells** (`ServiceTable.Cells`, `served`, `asCell`, `overCells`): the family of the line's
cells beside the primitive, the keys that a cell answers, and a process read as a program over
the cells. A run under a valid assembly is that program under the random oracles of the cells
(`run_overCells`).

**At a table** (`fixedAt`, `settled_overCells`): a table gives every cell its answer. The program
over the cells at a table is the process settled at the fixed functions that the table gives,
where no served operation is an interaction. Those functions then answer no operation of the
interaction (`fixedAt_quiet`).

**The acceptance on the line as one program** (`wireProgram`, `wireAccepts_lazily`,
`wireProgram_atTable`): the replay asks the cells and the check asks the primitive. The acceptance
on the line is the lazy run of that program from the two caches joined. At a table the program
gives `true` where the replay at the table's seeds ends at a transcript whose assertions pass the
check at the table's primitive.

**The comparison** (`accepts_le_of_tables`, `reads_of_tables`): a verifier's process whose
acceptance at every table is an acceptance on the line at that table accepts at most as often
under the random oracles. This is the premise that the entry asks of a verifier's run
(`ServiceTable.entry`), from a comparison at fixed functions.

SKELETON: real.
-/

@[expose] public section

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp

namespace Demonstrandum.Opening.ServiceTable

variable {v : Vocabulary} {X Seed : Type} [DecidableEq X] [SampleableType Seed]
  (a : ServiceTable v X Seed)

/-- An operation that the line's port pays is answered by the line's random oracle. -/
theorem run_cell_bind (valid : a.assembly.valid = true) (op : Operation a.model.interpretation)
    (paid : within (a.linePorts.map (·.operation)) op = true) {α : Type}
    (rest : El a.model.interpretation.carrier op.reply → Process a.model.interpretation α)
    (lineCache : (X →ₒ Seed).QueryCache) (hashCache : a.prim.QueryCache) :
    (Execution.run a.model.services (perform op >>= rest)).run (a.state lineCache hashCache) =
      ((X →ₒ Seed).randomOracle (a.linePort.project ⟨op, paid⟩).val).run lineCache >>=
        fun answer => (Execution.run a.model.services
          (rest (cast (a.linePort.project ⟨op, paid⟩).property answer.1))).run
            (a.state answer.2 hashCache) := by
  let ref : Ideal.Reference a.lineService.install a.model.ideals := .here _
  refine (Assembly.run_service_bind valid ref op paid rest [] []
    (lineCache, HashService.states a.hashes hashCache)).trans ?_
  erw [a.linePort.answer ⟨_, paid⟩ lineCache, bind_map_left]
  rfl

/-- An operation of a hash is answered by the primitive's random oracle at its query, with the
cache of the line as it was. -/
theorem run_hash_bind (valid : a.assembly.valid = true) (op : Operation a.model.interpretation)
    (hashed : within (HashService.operations a.hashes) op = true) {α : Type}
    (rest : El a.model.interpretation.carrier op.reply → Process a.model.interpretation α)
    (lineCache : (X →ₒ Seed).QueryCache) (hashCache : a.prim.QueryCache) :
    (Execution.run a.model.services (perform op >>= rest)).run (a.state lineCache hashCache) =
      (a.prim.randomOracle (HashService.project a.hashes ⟨op, hashed⟩).val).run hashCache >>=
        fun answer => (Execution.run a.model.services
          (rest (cast (HashService.project a.hashes ⟨op, hashed⟩).property answer.1))).run
            (a.state lineCache answer.2) := by
  obtain ⟨h, location, owns, routed⟩ := HashService.served a.hashes op hashed hashCache
  let ref : Ideal.Reference h.service.install a.model.ideals := .there _ location
  refine (Assembly.run_service_bind valid ref op owns rest [] []
    (lineCache, HashService.states a.hashes hashCache)).trans ?_
  have asked : (a.prim.randomOracle (HashService.project a.hashes ⟨op, hashed⟩).val).run hashCache
      >>= (fun answer => (Execution.run a.model.services
        (rest (cast (HashService.project a.hashes ⟨op, hashed⟩).property answer.1))).run
          (a.state lineCache answer.2)) =
      HashService.ask a.hashes op hashed hashCache >>= fun r =>
        (Execution.run a.model.services (rest r.1)).run (a.model.state [] [] (lineCache, r.2)) := by
    unfold HashService.ask HashService.answer
    rw [bind_map_left]
    rfl
  rw [asked, routed]
  erw [bind_map_left]
  rfl


/-- The family of cells of a table of services: the line's cells beside the primitive. -/
abbrev Cells := (X →ₒ Seed) + a.prim

/-- The keys of the operations that a cell answers. -/
def served : List OperationKey :=
  a.linePorts.map (·.operation) ++ HashService.operations a.hashes

/-- **Each served operation as its cell**: an operation of the line's port asks the line's cell at
its projection, an operation of a hash asks the primitive at its query, any other operation is a
fault, and an end ends. -/
noncomputable def asCell : QueryImpl (signature a.model.interpretation)
    (ExceptT Ending (OracleComp a.Cells)) :=
  ⟨fun
    | .inl op =>
      if paid : within (a.linePorts.map (·.operation)) op = true then
        ExceptT.lift (cast (a.linePort.project ⟨op, paid⟩).property <$>
          (liftM (a.Cells.query (.inl (a.linePort.project ⟨op, paid⟩).val)) :
            OracleComp a.Cells Seed))
      else if hashed : within (HashService.operations a.hashes) op = true then
        ExceptT.lift (cast (HashService.project a.hashes ⟨op, hashed⟩).property <$>
          (liftM (a.Cells.query (.inr (HashService.project a.hashes ⟨op, hashed⟩).val)) :
            OracleComp a.Cells _))
      else throw .fault
    | .inr which => throw which⟩

/-- A process as a program over the cells, with its end. -/
noncomputable def overCells {α : Type} (p : Process a.model.interpretation α) :
    OracleComp a.Cells (Except Ending α) :=
  (simulateQ a.asCell p).run

/-- Over the cells, an operation of the line's port asks the line's cell at its projection. -/
theorem overCells_line (op : Operation a.model.interpretation)
    (paid : within (a.linePorts.map (·.operation)) op = true) {α : Type}
    (rest : (signature a.model.interpretation).Range (.inl op) →
      Process a.model.interpretation α) :
    a.overCells (liftM ((signature a.model.interpretation).query (.inl op)) >>= rest) =
      (liftM (a.Cells.query (.inl (a.linePort.project ⟨op, paid⟩).val)) :
        OracleComp a.Cells Seed) >>= fun seed =>
          a.overCells (rest (cast (a.linePort.project ⟨op, paid⟩).property seed)) := by
  unfold overCells
  rw [simulateQ_bind, simulateQ_spec_query]
  show (a.asCell (.inl op) >>= _).run = _
  simp only [asCell, dite_eq_left paid]
  rw [ExceptT.run_bind]
  simp [ExceptT.lift]

/-- Over the cells, an operation of a hash asks the primitive at its query. -/
theorem overCells_hash (op : Operation a.model.interpretation)
    (unpaid : ¬ within (a.linePorts.map (·.operation)) op = true)
    (hashed : within (HashService.operations a.hashes) op = true) {α : Type}
    (rest : (signature a.model.interpretation).Range (.inl op) →
      Process a.model.interpretation α) :
    a.overCells (liftM ((signature a.model.interpretation).query (.inl op)) >>= rest) =
      (liftM (a.Cells.query (.inr (HashService.project a.hashes ⟨op, hashed⟩).val)) :
        OracleComp a.Cells _) >>= fun digest => a.overCells
          (rest (cast (HashService.project a.hashes ⟨op, hashed⟩).property digest)) := by
  unfold overCells
  rw [simulateQ_bind, simulateQ_spec_query]
  show (a.asCell (.inl op) >>= _).run = _
  simp only [asCell, dite_eq_right unpaid, dite_eq_left hashed]
  rw [ExceptT.run_bind]
  simp [ExceptT.lift]

/-- A served operation that the line's port does not pay is an operation of a hash. -/
theorem hashed_of_served (op : Operation a.model.interpretation)
    (member : op.declaration.key ∈ a.served)
    (unpaid : ¬ within (a.linePorts.map (·.operation)) op = true) :
    within (HashService.operations a.hashes) op = true := by
  simp only [within, served, List.mem_append, List.contains_iff_mem] at member unpaid ⊢
  exact member.resolve_left unpaid

/-- **The model's run of a process that asks only served operations is a lazy run over the
cells**, from the caches joined. -/
theorem run_overCells (valid : a.assembly.valid = true) {α : Type}
    (p : Process a.model.interpretation α) (only : Effects.Only a.served p)
    (lineCache : (X →ₒ Seed).QueryCache) (hashCache : a.prim.QueryCache) :
    (Execution.run a.model.services p).run' (a.state lineCache hashCache) =
      Tables.lazily (a.overCells p)
        (QueryCache.addEquiv (X →ₒ Seed) a.prim (lineCache, hashCache)) := by
  induction p using OracleComp.inductionOn generalizing lineCache hashCache with
  | pure value =>
    simp only [overCells, Tables.lazily, simulateQ_pure]
    rfl
  | query_bind q rest ih =>
    cases q with
    | inr which =>
      show Prod.fst <$> (Execution.run a.model.services
        (liftM ((signature a.model.interpretation).query (.inr which)) >>= rest)).run
          (a.state lineCache hashCache) = _
      erw [Execution.run_exit_bind]
      simp only [overCells, Tables.lazily, simulateQ_bind, simulateQ_spec_query]
      rfl
    | inl op =>
      have later := only.2
      by_cases paid : within (a.linePorts.map (·.operation)) op = true
      · have cell := a.overCells_line op paid rest
        show Prod.fst <$> (Execution.run a.model.services (perform op >>= rest)).run
          (a.state lineCache hashCache) = _
        erw [a.run_cell_bind valid op paid rest lineCache hashCache]
        rw [cell, map_bind]
        unfold Tables.lazily
        rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind,
          LeftPrimitive.paired, bind_map_left, map_bind]
        refine bind_congr fun answer => ?_
        exact ih _ (later _) answer.2 hashCache
      · have hashed := a.hashed_of_served op only.1 paid
        have cell := a.overCells_hash op paid hashed rest
        show Prod.fst <$> (Execution.run a.model.services (perform op >>= rest)).run
          (a.state lineCache hashCache) = _
        erw [a.run_hash_bind valid op hashed rest lineCache hashCache]
        rw [cell, map_bind]
        unfold Tables.lazily
        rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind,
          RightPrimitive.paired, bind_map_left, map_bind]
        refine bind_congr fun answer => ?_
        exact ih _ (later _) lineCache answer.2


/-- The answers of a table of cells: a served operation has the table's value at its cell, and no
other operation has one. -/
noncomputable def fixedAt (table : (index : X ⊕ HashService.Asked a.hashes) → a.Cells.Range index)
    (op : Operation a.model.interpretation) :
    Option (El a.model.interpretation.carrier op.reply) :=
  if paid : within (a.linePorts.map (·.operation)) op = true then
    some (cast (a.linePort.project ⟨op, paid⟩).property
      (table (.inl (a.linePort.project ⟨op, paid⟩).val)))
  else if hashed : within (HashService.operations a.hashes) op = true then
    some (cast (HashService.project a.hashes ⟨op, hashed⟩).property
      (table (.inr (HashService.project a.hashes ⟨op, hashed⟩).val)))
  else none

/-- **A table answers no operation of the interaction**, where no served operation is one. -/
theorem fixedAt_quiet (apart : ∀ key ∈ a.served, Core.isInteraction key = false)
    (table : (index : X ⊕ HashService.Asked a.hashes) → a.Cells.Range index)
    (op : Operation a.model.interpretation)
    (is : Core.isInteraction op.declaration.key = true) : a.fixedAt table op = none := by
  unfold fixedAt
  split
  · rename_i paid
    have member : op.declaration.key ∈ a.served := by
      simp only [within, served, List.mem_append, List.contains_iff_mem] at paid ⊢
      exact .inl paid
    rw [apart _ member] at is
    cases is
  · split
    · rename_i hashed
      have member : op.declaration.key ∈ a.served := by
        simp only [within, served, List.mem_append, List.contains_iff_mem] at hashed ⊢
        exact .inr hashed
      rw [apart _ member] at is
      cases is
    · rfl

/-- **At a table, the program over the cells is the process with its operations answered by the
table**: a process that asks only served operations, none of them an interaction, with each
answered by the table's value, is the end of its program over the cells at the table. -/
theorem settled_overCells (apart : ∀ key ∈ a.served, Core.isInteraction key = false) {α : Type}
    (p : Process a.model.interpretation α) (only : Effects.Only a.served p)
    (table : (index : X ⊕ HashService.Asked a.hashes) → a.Cells.Range index) :
    simulateQ (settling a.model.interpretation (a.fixedAt table)) p =
      orEnd (Tables.atTable table (a.overCells p)) := by
  induction p using OracleComp.inductionOn with
  | pure value =>
    simp only [overCells, Tables.atTable, simulateQ_pure]
    rfl
  | query_bind q rest ih =>
    cases q with
    | inr which =>
      rw [simulateQ_bind, simulateQ_spec_query]
      have ended : a.overCells (liftM ((signature a.model.interpretation).query (.inr which)) >>=
          rest) = pure (.error which) := by
        unfold overCells
        rw [simulateQ_bind, simulateQ_spec_query]
        rfl
      rw [ended]
      exact congrArg _ (funext fun impossible => nomatch impossible)
    | inl op =>
      have calm : Core.isInteraction op.declaration.key = false := apart _ only.1
      rw [simulateQ_bind, simulateQ_spec_query]
      by_cases paid : within (a.linePorts.map (·.operation)) op = true
      · rw [a.overCells_line op paid rest, Tables.atTable_ask]
        have step : settling a.model.interpretation (a.fixedAt table) (.inl op) =
            pure (cast (a.linePort.project ⟨op, paid⟩).property
              (table (.inl (a.linePort.project ⟨op, paid⟩).val))) := by
          simp only [settling, calm, Bool.false_eq_true, ↓reduceIte, fixedAt, dite_eq_left paid]
          rfl
        rw [step]
        exact (pure_bind _ _).trans (ih _ (only.2 _))
      · have hashed := a.hashed_of_served op only.1 paid
        rw [a.overCells_hash op paid hashed rest, Tables.atTable_ask]
        have step : settling a.model.interpretation (a.fixedAt table) (.inl op) =
            pure (cast (HashService.project a.hashes ⟨op, hashed⟩).property
              (table (.inr (HashService.project a.hashes ⟨op, hashed⟩).val))) := by
          simp only [settling, calm, Bool.false_eq_true, ↓reduceIte, fixedAt, dite_eq_right paid,
            dite_eq_left hashed]
          rfl
        rw [step]
        exact (pure_bind _ _).trans (ih _ (only.2 _))

/-- **A comparison at every table of cells bounds the chance that the model's run accepts**: at a
valid assembly, for a process that asks only served operations, none of them an interaction, where
at every table the process with its operations answered by the table returns a value that reads as
an acceptance only if a program over the cells gives true at that table, the model's run of the
process from two caches accepts at most as often as the lazy run of the program from the caches
joined gives true. -/
theorem accepts_le_of_tables (valid : a.assembly.valid = true)
    (apart : ∀ key ∈ a.served, Core.isInteraction key = false) {α : Type}
    (p : Process a.model.interpretation α) (only : Effects.Only a.served p)
    (program : OracleComp a.Cells Bool)
    (pointwise : ∀ table outcome,
      simulateQ (settling a.model.interpretation (a.fixedAt table)) p = orEnd outcome →
        accepts outcome = true → Tables.atTable table program = true)
    (lineCache : (X →ₒ Seed).QueryCache) (hashCache : a.prim.QueryCache) :
    Pr{let accepted ← ((accepts <$> Execution.run a.model.services p).run'
        (a.state lineCache hashCache))}[accepted = true] ≤
      Pr{let accepted ← (Tables.lazily program
        (QueryCache.addEquiv (X →ₒ Seed) a.prim (lineCache, hashCache)))}[accepted = true] := by
  have run : (accepts <$> Execution.run a.model.services p).run' (a.state lineCache hashCache) =
      accepts <$> Tables.lazily (a.overCells p)
        (QueryCache.addEquiv (X →ₒ Seed) a.prim (lineCache, hashCache)) := by
    rw [← a.run_overCells valid p only]
    show Prod.fst <$> (accepts <$> Execution.run a.model.services p).run
        (a.state lineCache hashCache) =
      accepts <$> (Prod.fst <$> (Execution.run a.model.services p).run
        (a.state lineCache hashCache))
    erw [StateT.run_map]
    simp only [Functor.map_map]
  rw [run]
  have compared := Tables.prEvent_le_of_tables (a.overCells p) program
    (fun outcome => accepts outcome = true) (· = true)
    (QueryCache.addEquiv (X →ₒ Seed) a.prim (lineCache, hashCache))
    (fun table _ accepted => pointwise table _ (a.settled_overCells apart p only table) accepted)
  simpa using compared

end Demonstrandum.Opening.ServiceTable


open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp

namespace Demonstrandum.Opening

section Sides

variable {ι κ : Type} {prim : OracleSpec.{0, 0} ι} {other : OracleSpec.{0, 0} κ}
  [DecidableEq ι] [∀ i, SampleableType (prim.Range i)]
  [DecidableEq κ] [∀ i, SampleableType (other.Range i)]

/-- A program over the first primitive, lifted to the sum and run under its random oracle from a
pair of caches, runs as the program at the first cache and leaves the second untouched. -/
theorem LeftPrimitive.runs {α : Type} (prog : OracleComp prim α) (c : prim.QueryCache)
    (d : other.QueryCache) :
    (simulateQ (prim + other).randomOracle (liftComp prog (prim + other))).run
        (QueryCache.addEquiv prim other (c, d)) =
      (fun z => (z.1, QueryCache.addEquiv prim other (z.2, d))) <$>
        (simulateQ prim.randomOracle prog).run c := by
  induction prog using OracleComp.inductionOn generalizing c with
  | pure value => simp
  | query_bind t next ih =>
    rw [liftComp_bind, liftComp_query]
    change (simulateQ (prim + other).randomOracle
      (liftM ((prim + other).query (.inl t)) >>= fun v =>
        liftComp (next v) (prim + other))).run _ = _
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, LeftPrimitive.paired,
      bind_map_left, map_bind]
    refine bind_congr fun z => ?_
    exact ih z.1 _

/-- The same at the second primitive. -/
theorem RightPrimitive.runs {α : Type} (prog : OracleComp other α) (c : prim.QueryCache)
    (d : other.QueryCache) :
    (simulateQ (prim + other).randomOracle (liftComp prog (prim + other))).run
        (QueryCache.addEquiv prim other (c, d)) =
      (fun z => (z.1, QueryCache.addEquiv prim other (c, z.2))) <$>
        (simulateQ other.randomOracle prog).run d := by
  induction prog using OracleComp.inductionOn generalizing d with
  | pure value => simp
  | query_bind t next ih =>
    rw [liftComp_bind, liftComp_query]
    change (simulateQ (prim + other).randomOracle
      (liftM ((prim + other).query (.inr t)) >>= fun v =>
        liftComp (next v) (prim + other))).run _ = _
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, RightPrimitive.paired,
      bind_map_left, map_bind]
    refine bind_congr fun z => ?_
    exact ih z.1 _

end Sides

section Wire

variable {ι : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label CoinType : Type}
  {Coin : CoinType → Type} {Position Reply Com Payload Evidence : Label → Type}
  {Claim View Output : Type} [∀ type, SampleableType (Coin type)]
  [DecidableEq ι] [∀ i, SampleableType (prim.Range i)]
  (P : Opening.Rules prim Com Payload Position Reply Evidence)

/-- The acceptance of a proof on a line of wire messages as one program over the cells of the line
and the primitive: the replay asks the cells, the check asks the primitive. -/
noncomputable def wireProgram {X Wire : Type} [DecidableEq X]
    (wire : Claim → Hearing Wire CoinType Coin
      (Opening.Transcript Com Position Reply Evidence View Output))
    (line : Line Claim Wire X) (drawing : Drawing CoinType Coin)
    (input : Claim × Option (List Wire)) : OracleComp ((X →ₒ drawing.Seed) + prim) Bool :=
  match input.2 with
  | none => pure false
  | some said => do
    let replayed ← liftComp (replay drawing.draw
      (fun before => ((X →ₒ drawing.Seed).query (line.write (input.1, before)) :
        OracleComp (X →ₒ drawing.Seed) drawing.Seed))
      (wire input.1) [] said) ((X →ₒ drawing.Seed) + prim)
    match replayed with
    | none => pure false
    | some (_, transcript) =>
      (fun result : Report _ => result.passed) <$>
        liftComp (P.check transcript.2.2) ((X →ₒ drawing.Seed) + prim)

/-- **The acceptance on the line is a lazy run over one family**: from the cache of the line and
the cache of the primitive, joined. -/
theorem wireAccepts_lazily {X Wire : Type} [DecidableEq X]
    (wire : Claim → Hearing Wire CoinType Coin
      (Opening.Transcript Com Position Reply Evidence View Output))
    (line : Line Claim Wire X) (drawing : Drawing CoinType Coin)
    (input : Claim × Option (List Wire))
    (lineCache : (X →ₒ drawing.Seed).QueryCache) (hashCache : prim.QueryCache) :
    wireAccepts P wire line drawing prim.randomOracle input lineCache hashCache =
      Tables.lazily (wireProgram P wire line drawing input)
        (QueryCache.addEquiv (X →ₒ drawing.Seed) prim (lineCache, hashCache)) := by
  unfold wireAccepts wireProgram Tables.lazily
  rcases input with ⟨claim, said⟩
  cases said with
  | none => simp
  | some said =>
    dsimp only
    rw [simulateQ_bind]
    simp only [StateT.run'_eq, StateT.run_bind, LeftPrimitive.runs, simulateQ_replay, map_bind,
      bind_map_left, simulateQ_spec_query]
    refine bind_congr fun z => ?_
    rcases z with ⟨_ | ⟨path, transcript⟩, cache⟩
    · simp
    · simp only [Rules.verdict, simulateQ_map, StateT.run_map, RightPrimitive.runs,
        Functor.map_map, bind_pure_comp]
      refine congrArg (· <$> _) (funext fun a => ?_)
      simp

end Wire

end Demonstrandum.Opening


namespace Demonstrandum.Opening.ServiceTable

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp

variable {v : Vocabulary} {X : Type} [DecidableEq X]
  {Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output Wire : Type}
  [∀ type, SampleableType (Coin type)]

/-- **A verifier's process whose acceptance at every table of cells is an acceptance on the line
of wire messages at that table accepts at most as often**: the premise that the entry asks of a
verifier's run, from a comparison at fixed functions. -/
theorem reads_of_tables (drawing : Drawing CoinType Coin) (a : ServiceTable v X drawing.Seed)
    (valid : a.assembly.valid = true)
    (apart : ∀ key ∈ a.served, Core.isInteraction key = false)
    (P : Opening.Rules a.prim Com Payload Position Reply Evidence)
    (wire : Claim → Hearing Wire CoinType Coin
      (Opening.Transcript Com Position Reply Evidence View Output))
    (line : Line Claim Wire X) {α : Type}
    (p : Process a.model.interpretation α) (only : Effects.Only a.served p)
    (input : Claim × Option (List Wire))
    (pointwise : ∀ table outcome,
      simulateQ (settling a.model.interpretation (a.fixedAt table)) p = orEnd outcome →
        accepts outcome = true →
          Tables.atTable table (wireProgram P wire line drawing input) = true)
    (lineCache : (X →ₒ drawing.Seed).QueryCache) (hashCache : a.prim.QueryCache) :
    Pr{let accepted ← ((accepts <$> Execution.run a.model.services p).run'
        (a.state lineCache hashCache))}[accepted = true] ≤
      Pr{let accepted ← (wireAccepts P wire line drawing a.prim.randomOracle input lineCache
        hashCache)}[accepted = true] := by
  rw [wireAccepts_lazily]
  exact a.accepts_le_of_tables valid apart p only _ pointwise lineCache hashCache

end Demonstrandum.Opening.ServiceTable

namespace Demonstrandum.Opening.Tables

open OracleSpec OracleComp

/-- A program over the first family, lifted to the sum, at a table: the program at the table's
first side. -/
theorem simulateQ_liftComp_left {ι κ : Type} {first : OracleSpec.{0, 0} ι}
    {second : OracleSpec.{0, 0} κ} {α : Type}
    (table : (index : ι ⊕ κ) → (first + second).Range index) (program : OracleComp first α) :
    simulateQ (⟨table⟩ : QueryImpl (first + second) Id) (liftComp program (first + second)) =
      simulateQ (⟨fun index => table (.inl index)⟩ : QueryImpl first Id) program := by
  induction program using OracleComp.inductionOn with
  | pure value => simp
  | query_bind asked next ih =>
    rw [liftComp_bind, liftComp_query]
    change simulateQ _ (liftM ((first + second).query (.inl asked)) >>= fun value =>
      liftComp (next value) (first + second)) = _
    rw [simulateQ_query_bind, simulateQ_query_bind]
    exact ih _

/-- A program over the second family, lifted to the sum, at a table: the program at the table's
second side. -/
theorem simulateQ_liftComp_right {ι κ : Type} {first : OracleSpec.{0, 0} ι}
    {second : OracleSpec.{0, 0} κ} {α : Type}
    (table : (index : ι ⊕ κ) → (first + second).Range index) (program : OracleComp second α) :
    simulateQ (⟨table⟩ : QueryImpl (first + second) Id) (liftComp program (first + second)) =
      simulateQ (⟨fun index => table (.inr index)⟩ : QueryImpl second Id) program := by
  induction program using OracleComp.inductionOn with
  | pure value => simp
  | query_bind asked next ih =>
    rw [liftComp_bind, liftComp_query]
    change simulateQ _ (liftM ((first + second).query (.inr asked)) >>= fun value =>
      liftComp (next value) (first + second)) = _
    rw [simulateQ_query_bind, simulateQ_query_bind]
    exact ih _

end Demonstrandum.Opening.Tables

namespace Demonstrandum.Opening

open OracleSpec OracleComp

variable {ι : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label CoinType : Type}
  {Coin : CoinType → Type} {Position Reply Com Payload Evidence : Label → Type}
  {Claim View Output : Type} [∀ type, SampleableType (Coin type)]
  [DecidableEq ι] [∀ i, SampleableType (prim.Range i)]
  (P : Opening.Rules prim Com Payload Position Reply Evidence)

omit [DecidableEq ι] [∀ i, SampleableType (prim.Range i)] in
/-- **The program over the wire at a table**: where the replay of the messages said, at the
table's seeds, ends at a transcript, and the check of its assertions passes at the table's
primitive, the program gives `true`. -/
theorem wireProgram_atTable {X Wire : Type} [DecidableEq X]
    (wire : Claim → Hearing Wire CoinType Coin
      (Opening.Transcript Com Position Reply Evidence View Output))
    (line : Line Claim Wire X) (drawing : Drawing CoinType Coin)
    (claim : Claim) (said : List Wire)
    (table : (index : X ⊕ ι) → ((X →ₒ drawing.Seed) + prim).Range index)
    (path : Path Wire CoinType Coin)
    (transcript : Opening.Transcript Com Position Reply Evidence View Output)
    (replayed : replay (m := Id) drawing.draw
      (fun before => table (.inl (line.write (claim, before)))) (wire claim) [] said =
        some (path, transcript))
    (passes : (simulateQ (⟨fun asked => table (.inr asked)⟩ : QueryImpl prim Id)
      (P.check transcript.2.2)).run = .pass) :
    Tables.atTable table (wireProgram P wire line drawing (claim, some said)) = true := by
  unfold Tables.atTable wireProgram
  simp only [simulateQ_bind, Tables.simulateQ_liftComp_left, simulateQ_replay]
  have cell : (fun before => simulateQ
      (⟨fun index => table (.inl index)⟩ : QueryImpl (X →ₒ drawing.Seed) Id)
      (liftM ((X →ₒ drawing.Seed).query (line.write (claim, before))))) =
      fun before => (table (.inl (line.write (claim, before))) : Id drawing.Seed) := by
    funext before
    exact simulateQ_spec_query _ _
  rw [cell]
  erw [replayed]
  show (simulateQ (⟨table⟩ : QueryImpl ((X →ₒ drawing.Seed) + prim) Id)
    ((fun result : Report _ => result.passed) <$>
      liftComp (P.check transcript.2.2) ((X →ₒ drawing.Seed) + prim))).run = true
  rw [simulateQ_map, Tables.simulateQ_liftComp_right]
  show Report.passed (simulateQ (⟨fun asked => table (.inr asked)⟩ : QueryImpl prim Id)
    (P.check transcript.2.2)).run = true
  rw [passes]
  rfl

end Demonstrandum.Opening

end
