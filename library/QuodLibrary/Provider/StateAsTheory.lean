module

public import QuodLibrary.Provider.Answers
public import QuodLibrary.Provider.Checks
public import QuodLibrary.Provider.Hearing

/-!
# A filled state as the theory's handles and openings

What the hearing of a provider's code gives is a transcript and a filled state
(`QuodLibrary.Provider.Filled`). The theory of a commitment's provider has the same as a list
of handles, each a label with a commitment, and the plain openings of each; the read-back of
the hearing (`readBack`) gives them. This module reads the two computations on the state that
follow the hearing as the theory's, at a share of a commitment.

**The handles and the openings made** (`CommitmentShare.madeHandles`,
`CommitmentShare.madeOpened`): the commitments at the names below the state's count, read as
the theory's and each with the share's label, and the openings filed under each, read as plain
openings. They are the parts of the read-back (`CommitmentShare.readBack_made`).

**The walk of the checks is the theory's loop** (`CommitmentShare.stateChecks_asProcess`): at a
filled state, the walk of the state's checks (`stateChecks`) is the theory's verification of
each opening of each handle made, in the same order, as a process
(`CommitmentShare.asProcess`): its queries of the hash asked as the unit's operation
(`CommitmentShare.asking`), and a failure a rejection. The names from the count on hold nothing
and the walk does nothing there, so a state that is only typed would not do.

**The typed lookup is the theory's table** (`CommitmentShare.table_answer`): at a filled state
and a name below its count, the first opening at a position among the handles made whose
commitment is the name's, as the theory's table searches it, is the answer of the typed lookup
(`stateAnswer`), read as a leaf.

**The hash's port** (`CommitmentShare.run_asking`): at a valid table, a program of the theory's
hash asked as the unit's operation runs in the model's world as the program at the hash's
random function from the hash's cache, and the line's cache stays as it was.

The lemmas on lists of a function over positions that these use come first.

SKELETON: real. The comparison that these serve is `QuodLibrary.Provider.CommitmentShare.reads`.
-/

namespace QuodLibrary.Provider

open Quod.Datum Quod.Datum.Binders Demonstrandum OracleSpec OracleComp QuodLibrary.Transport

public section

/-! ## Lists of a function over positions -/

/-- A search from a round over a number of rounds is the first result in the list of its
picks. -/
theorem firstFoundFrom_ofFn {ρ : Type} (pick : Nat → Option ρ) :
    ∀ remaining round, firstFoundFrom pick remaining round =
      (List.ofFn fun place : Fin remaining => pick (round + place.val)).findSome? id
  | 0, _ => rfl
  | remaining + 1, round => by
    rw [List.ofFn_succ, List.findSome?_cons]
    simp only [firstFoundFrom, Fin.val_zero, Nat.add_zero, id_eq]
    cases pick round with
    | some result => rfl
    | none =>
      simp only
      rw [firstFoundFrom_ofFn pick remaining (round + 1)]
      congr 2
      funext place
      simp only [Fin.val_succ]
      congr 1
      omega

/-- A search below a bound is the first result in the list of its picks. -/
theorem firstFound_ofFn {ρ : Type} (bound : Nat) (pick : Fin bound → Option ρ) :
    firstFound bound pick = (List.ofFn pick).findSome? id := by
  unfold firstFound
  rw [firstFoundFrom_ofFn]
  congr 2
  funext place
  simp only [Nat.zero_add, place.isLt, dite_true]

/-- The first result over a list of positions, where the result at each position is another's
through a function, is the other's first result through the function. -/
theorem findSome_ofFn_map {α β γ : Type} (change : β → γ) :
    ∀ {count : Nat} (left : Fin count → α) (first : α → Option γ) (right : Fin count → Option β),
      (∀ place, first (left place) = (right place).map change) →
      (List.ofFn left).findSome? first = ((List.ofFn right).findSome? id).map change
  | 0, _, _, _, _ => rfl
  | count + 1, left, first, right, same => by
    rw [List.ofFn_succ, List.ofFn_succ, List.findSome?_cons, List.findSome?_cons, same 0]
    cases right 0 with
    | some value => rfl
    | none =>
      exact findSome_ofFn_map change (fun place => left place.succ) first
        (fun place => right place.succ) fun place => same place.succ

/-- The first result of a list of positions that hold nothing from a count on is the first
result of the positions below the count. -/
theorem findSome_ofFn_first {ρ : Type} :
    ∀ (count length : Nat) (items : Fin length → Option ρ) (within : count ≤ length),
      (∀ place : Fin length, count ≤ place.val → items place = none) →
      (List.ofFn items).findSome? id =
        (List.ofFn fun place : Fin count => items (Fin.castLE within place)).findSome? id
  | 0, 0, _, _, _ => rfl
  | 0, length + 1, items, _, quiet => by
    rw [List.ofFn_succ, List.findSome?_cons, quiet 0 (Nat.zero_le _)]
    exact findSome_ofFn_first 0 length (fun place => items place.succ) (Nat.zero_le _)
      fun place _ => quiet place.succ (Nat.zero_le _)
  | count + 1, 0, _, within, _ => absurd within (Nat.not_succ_le_zero count)
  | count + 1, length + 1, items, within, quiet => by
    rw [List.ofFn_succ, List.ofFn_succ, List.findSome?_cons, List.findSome?_cons]
    have tail := findSome_ofFn_first count length (fun place => items place.succ)
      (Nat.le_of_succ_le_succ within) fun place past =>
        quiet place.succ (Nat.succ_le_succ past)
    rw [tail]
    rfl

/-- Two lists of a function over the same positions, paired, are the list of the pairs. -/
theorem zip_ofFn {α β : Type} : ∀ {count : Nat} (left : Fin count → α) (right : Fin count → β),
    (List.ofFn left).zip (List.ofFn right) = List.ofFn fun place => (left place, right place)
  | 0, _, _ => rfl
  | count + 1, left, right => by
    simp only [List.ofFn_succ, List.zip_cons_cons]
    exact congrArg _ (zip_ofFn (fun place => left place.succ) fun place => right place.succ)

/-- Two loops over lists of a function over the same positions, whose steps are equal at each
position, are equal. -/
theorem forM_ofFn_congr {m : Type → Type} [Monad m] {α β : Type} :
    ∀ {count : Nat} (left : Fin count → α) (first : α → m PUnit) (right : Fin count → β)
      (second : β → m PUnit), (∀ place, first (left place) = second (right place)) →
      (List.ofFn left).forM first = (List.ofFn right).forM second
  | 0, _, _, _, _, _ => rfl
  | count + 1, left, first, right, second, same => by
    simp only [List.ofFn_succ, List.forM_eq_forM, List.forM_cons]
    rw [same 0]
    refine bind_congr fun _ => ?_
    have tail := forM_ofFn_congr (fun place => left place.succ) first
      (fun place => right place.succ) second fun place => same place.succ
    simp only [List.forM_eq_forM] at tail
    exact tail

/-- A loop whose every step does nothing does nothing. -/
theorem forM_ofFn_quiet {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} :
    ∀ {count : Nat} (items : Fin count → α) (each : α → m PUnit),
      (∀ place, each (items place) = pure ⟨⟩) → (List.ofFn items).forM each = pure ⟨⟩
  | 0, _, _, _ => rfl
  | count + 1, items, each, quiet => by
    simp only [List.ofFn_succ, List.forM_eq_forM, List.forM_cons]
    rw [quiet 0, pure_bind]
    have tail := forM_ofFn_quiet (fun place => items place.succ) each fun place =>
      quiet place.succ
    simp only [List.forM_eq_forM] at tail
    exact tail

/-- A loop over positions whose steps do nothing from a count on is the loop over the positions
below the count. -/
theorem forM_ofFn_first {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (each : α → m PUnit) :
    ∀ (count length : Nat) (items : Fin length → α) (within : count ≤ length),
      (∀ place : Fin length, count ≤ place.val → each (items place) = pure ⟨⟩) →
      (List.ofFn items).forM each =
        (List.ofFn fun place : Fin count => items (Fin.castLE within place)).forM each
  | 0, _, items, _, quiet => forM_ofFn_quiet items each fun place => quiet place (Nat.zero_le _)
  | count + 1, 0, _, within, _ => absurd within (Nat.not_succ_le_zero count)
  | count + 1, length + 1, items, within, quiet => by
    simp only [List.ofFn_succ, List.forM_eq_forM, List.forM_cons]
    refine bind_congr fun _ => ?_
    have tail := forM_ofFn_first each count length (fun place => items place.succ)
      (Nat.le_of_succ_le_succ within) fun place past =>
        quiet place.succ (Nat.succ_le_succ past)
    simp only [List.forM_eq_forM] at tail
    exact tail

/-- A value through an equation of types and back is the value. -/
theorem cast_symm_cast {α β : Type} (same : α = β) (value : α) :
    cast same.symm (cast same value) = value := by
  subst same
  rfl

/-! ## At a share of a commitment -/

section Share

variable {v : Vocabulary} {X Seed A D : Type} [DecidableEq X] [SampleableType Seed]
  [DecidableEq A] [DecidableEq D] [SampleableType D]
  {a : ProviderTable v X Seed A D} {code : CommitmentCode} {Payload : OracleLabel → Type}
  {C : Hashed.Checking A D (List UInt8) OracleLabel (QueryPosition a.library.interpretation)
    (AnswerOf a.library.interpretation) Payload} {label : OracleLabel}

/-- The theory's hash asked as the operation of the unit that the share names, with the reply
at the hash's range. -/
@[expose] def CommitmentShare.asking (share : CommitmentShare a code C label) :
    QueryImpl (A →ₒ D) (Process a.library.interpretation) :=
  ⟨fun asked =>
    cast (a.hashPort.project ⟨share.asks asked, share.asks_within asked⟩).property.symm <$>
      perform (share.asks asked)⟩

/-- **A program of the theory's hash, asked as the unit's operation, runs at a valid table as
the program at the hash's random function** from the hash's cache, and then what follows it
from the cache that it leaves; the line's cache stays as it was. Each query is the unit's
operation at the hash's port (`ProviderTable.run_hash_bind`), whose input is the query
(`asks_port`). -/
theorem CommitmentShare.run_asking (share : CommitmentShare a code C label)
    (valid : a.assembly.valid = true) {α β : Type} (program : OracleComp (A →ₒ D) α) :
    ∀ (rest : α → Process a.library.interpretation β) (lineCache : (X →ₒ Seed).QueryCache)
      (hashCache : (A →ₒ D).QueryCache),
      (Execution.run a.model.services
        (simulateQ share.asking program >>= rest)).run (a.state lineCache hashCache) =
      (simulateQ (A →ₒ D).randomOracle program).run hashCache >>= fun answer =>
        (Execution.run a.model.services (rest answer.1)).run (a.state lineCache answer.2) := by
  induction program using OracleComp.inductionOn with
  | pure value =>
    intro rest lineCache hashCache
    simp only [simulateQ_pure, StateT.run_pure]
    exact congrArg (fun process => (Execution.run a.model.services process).run
      (a.state lineCache hashCache)) (pure_bind value rest)
  | query_bind asked next ih =>
    intro rest lineCache hashCache
    have moved : ∀ (input : A) (_ : input = asked) {γ : Type}
        (after : D × (A →ₒ D).QueryCache → ProbComp γ),
        ((A →ₒ D).randomOracle input).run hashCache >>= after =
          ((A →ₒ D).randomOracle asked).run hashCache >>= after := by
      rintro _ rfl _ _
      rfl
    have step : ∀ process : Process a.library.interpretation β,
        process = perform (share.asks asked) >>= (fun reply =>
          simulateQ share.asking (next (cast (a.hashPort.project
            ⟨share.asks asked, share.asks_within asked⟩).property.symm reply)) >>= rest) →
        (Execution.run a.model.services process).run (a.state lineCache hashCache) =
          ((A →ₒ D).randomOracle asked).run hashCache >>= fun answer =>
            (Execution.run a.model.services
              (simulateQ share.asking (next answer.1) >>= rest)).run
              (a.state lineCache answer.2) := by
      rintro _ rfl
      refine (ProviderTable.run_hash_bind a valid (share.asks asked) (share.asks_within asked)
        _ lineCache hashCache).trans ?_
      refine (moved _ (share.asks_port asked) _).trans ?_
      refine bind_congr fun answer => ?_
      exact congrArg (fun reply => (Execution.run a.model.services
        (simulateQ share.asking (next reply) >>= rest)).run (a.state lineCache answer.2))
        (cast_symm_cast _ answer.1)
    refine (step _ ?_).trans ?_
    · simp only [simulateQ_bind, simulateQ_query, bind_assoc, CommitmentShare.asking,
        map_eq_bind_pure_comp, Function.comp_def, pure_bind]
      rfl
    · have theory : (simulateQ (A →ₒ D).randomOracle
            (liftM (OracleSpec.query asked) >>= next)).run hashCache =
          ((A →ₒ D).randomOracle asked).run hashCache >>= fun answer =>
            (simulateQ (A →ₒ D).randomOracle (next answer.1)).run answer.2 := by
        rw [simulateQ_query_bind, StateT.run_bind]
        rfl
      rw [theory, bind_assoc]
      exact bind_congr (m := ProbComp) fun answer => ih answer.1 rest lineCache answer.2

/-- A program of the theory that may fail, as a process: its queries of the hash asked as the
unit's operation, and a failure a rejection. -/
@[expose] def CommitmentShare.asProcess (share : CommitmentShare a code C label) {α : Type}
    (program : OptionT (OracleComp (A →ₒ D)) α) : Process a.library.interpretation α :=
  simulateQ share.asking program.run >>= fun outcome =>
    match outcome with
    | some value => pure value
    | none => exit .reject

omit [DecidableEq X] [SampleableType Seed] [DecidableEq A] [SampleableType D] in
/-- A value of the theory, as a process, is the value. -/
theorem CommitmentShare.asProcess_pure (share : CommitmentShare a code C label) {α : Type}
    (value : α) : share.asProcess (pure value) = pure value := by
  simp only [CommitmentShare.asProcess, OptionT.run_pure, simulateQ_pure, pure_bind]

omit [DecidableEq X] [SampleableType Seed] [DecidableEq A] [SampleableType D] in
/-- A program of the theory and then another, as a process, is the first as a process and then
the other as a process. -/
theorem CommitmentShare.asProcess_bind (share : CommitmentShare a code C label) {α β : Type}
    (program : OptionT (OracleComp (A →ₒ D)) α)
    (next : α → OptionT (OracleComp (A →ₒ D)) β) :
    share.asProcess (program >>= next) =
      share.asProcess program >>= fun value => share.asProcess (next value) := by
  simp only [CommitmentShare.asProcess, OptionT.run_bind, Option.elimM, simulateQ_bind,
    bind_assoc]
  refine bind_congr fun outcome => ?_
  cases outcome with
  | none => simp only [Option.elim_none, simulateQ_pure, pure_bind, exit_bind]
  | some value => simp only [Option.elim_some, pure_bind]

omit [DecidableEq X] [SampleableType Seed] [DecidableEq A] [SampleableType D] in
/-- A loop of the theory, as a process, is the loop of its steps as processes. -/
theorem CommitmentShare.asProcess_forM (share : CommitmentShare a code C label) {α : Type}
    (each : α → OptionT (OracleComp (A →ₒ D)) PUnit) :
    ∀ items : List α, share.asProcess (items.forM each) =
      items.forM fun item => share.asProcess (each item)
  | [] => share.asProcess_pure _
  | item :: rest => by
    simp only [List.forM_eq_forM, List.forM_cons]
    rw [share.asProcess_bind]
    refine bind_congr fun _ => ?_
    have tail := CommitmentShare.asProcess_forM share each rest
    simp only [List.forM_eq_forM] at tail
    exact tail

omit [DecidableEq X] [SampleableType Seed] [DecidableEq A] [SampleableType D] in
/-- The check of one opening against a commitment that passes or rejects is the theory's
verification of the two as they read, as a process. -/
theorem CommitmentShare.passes_asProcess (share : CommitmentShare a code C label)
    (root : El a.library.interpretation.carrier share.comG)
    (opening : El a.library.interpretation.carrier (openedG share.itemG share.more)) :
    passes share.checks root opening =
      share.asProcess (C.verify label (share.readCom root) (share.readOpened opening)) := by
  simp only [passes, CommitmentShare.checks, CommitmentShare.asProcess, bind_map_left]
  refine bind_congr fun outcome => ?_
  cases outcome <;> rfl

/-- The handles that a filled state made, as the theory has them: the commitment at each name
below the count, read as the theory's, with the share's label. -/
@[expose] def CommitmentShare.madeHandles (share : CommitmentShare a code C label)
    {handles openings : Nat}
    (state : El a.library.interpretation.carrier
      (stateG share.comG share.itemG share.more handles openings)) (filled : Filled state) :
    Handles OracleLabel fun _ => D :=
  List.ofFn fun handle => ⟨label, share.readCom (comMade state filled handle)⟩

/-- The plain openings of each handle that a filled state made: the openings filed under each
name below the count, read as the theory's. -/
@[expose] def CommitmentShare.madeOpened (share : CommitmentShare a code C label)
    {handles openings : Nat}
    (state : El a.library.interpretation.carrier
      (stateG share.comG share.itemG share.more handles openings)) (filled : Filled state) :
    List (List (List UInt8)) :=
  List.ofFn fun handle => List.ofFn fun place =>
    share.readOpened (itemAt (rowMade state filled handle) place)

omit [DecidableEq X] [SampleableType Seed] [DecidableEq A] [SampleableType D] in
/-- The read-back of what a hearing gives is its transcript with the handles made, and the
openings made. -/
theorem CommitmentShare.readBack_made (share : CommitmentShare a code C label)
    {handles openings : Nat}
    (heard : Val a.library.interpretation.carrier ×
      {state : El a.library.interpretation.carrier
        (stateG share.comG share.itemG share.more handles openings) // Filled state}) :
    readBack share.readCom share.readOpened label heard =
      ((heard.1, share.madeHandles heard.2.val heard.2.property),
        share.madeOpened heard.2.val heard.2.property) := rfl

omit [DecidableEq X] [SampleableType Seed] [DecidableEq A] [SampleableType D] in
/-- **The walk of the checks of a filled state is the theory's loop of verifications**, as a
process: each opening of each handle made against the handle's commitment, in the order of the
handles and of the openings. The walk does nothing at a name from the count on, which holds no
commitment, and at a name below the count it finds the commitment and the openings that the
filling gives. -/
theorem CommitmentShare.stateChecks_asProcess (share : CommitmentShare a code C label)
    {handles openings : Nat}
    (state : El a.library.interpretation.carrier
      (stateG share.comG share.itemG share.more handles openings))
    (filled : Filled state) :
    stateChecks share.checks state =
      share.asProcess (((share.madeHandles state filled).zip
        (share.madeOpened state filled)).forM
        fun entry => entry.2.forM (C.verify entry.1.1 entry.1.2)) := by
  unfold CommitmentShare.madeHandles CommitmentShare.madeOpened
  rw [zip_ofFn, share.asProcess_forM]
  unfold stateChecks
  rw [forM_ofFn_first _ (natOf (firstOf (itemsOf state))) handles _ filled.1.1]
  · refine forM_ofFn_congr _ _ _ _ fun handle => ?_
    have made : readOption (itemAt (firstOf (restOf (itemsOf state)))
        (Fin.castLE filled.1.1 handle)) = some (comMade state filled handle) :=
      (Option.some_get _).symm
    have held : readOption (itemAt (firstOf (restOf (restOf (itemsOf state))))
        (Fin.castLE filled.1.1 handle)) = some (rowMade state filled handle) :=
      (Option.some_get _).symm
    simp only [handleChecks, made, held]
    rw [share.asProcess_forM]
    exact forM_ofFn_congr _ _ _ _ fun place => share.passes_asProcess _ _
  · intro place past
    have none : readOption (itemAt (firstOf (restOf (itemsOf state))) place) = none := by
      cases found : readOption (itemAt (firstOf (restOf (itemsOf state))) place) with
      | none => rfl
      | some value =>
        exact absurd ((filled.1.2 place).mp (by rw [found]; rfl)) (Nat.not_lt.mpr past)
    simp only [handleChecks, none]

omit [DecidableEq X] [SampleableType Seed] [DecidableEq A] [SampleableType D] in
/-- **The typed lookup of a filled state is the search of the theory's table**: among the
handles made whose commitment reads as the commitment of a name below the count, the first
opening at a position is the answer of the typed lookup at the name and the position, read as a
leaf. The lookup compares commitments as they read (`CommitmentShare.agree`), reads a typed
opening's position and item as the theory claims them (`claimed_law`), and finds nothing at a
name from the count on. -/
theorem CommitmentShare.table_answer (share : CommitmentShare a code C label)
    {handles openings : Nat}
    (state : El a.library.interpretation.carrier
      (stateG share.comG share.itemG share.more handles openings))
    (filled : Filled state) (name : Fin (natOf (firstOf (itemsOf state)))) (asked : Nat) :
    (((share.madeHandles state filled).zip (share.madeOpened state filled)).findSome?
      fun entry =>
        if entry.1 = ⟨label, share.readCom (comMade state filled name)⟩ then
          C.leafOpened asked entry.2
        else none) =
      (stateAnswer share.agree state name.val asked).map share.leafOf := by
  have below : name.val < handles := Nat.lt_of_lt_of_le name.isLt filled.1.1
  have root : readOption (itemAt (firstOf (restOf (itemsOf state))) ⟨name.val, below⟩) =
      some (comMade state filled name) := (Option.some_get _).symm
  unfold CommitmentShare.madeHandles CommitmentShare.madeOpened
  rw [zip_ofFn]
  simp only [stateAnswer, below, dite_true, nameAnswer, root]
  rw [firstFound_ofFn, findSome_ofFn_first (natOf (firstOf (itemsOf state))) handles _
    filled.1.1]
  · refine findSome_ofFn_map share.leafOf _ _ _ fun handle => ?_
    have made : readOption (itemAt (firstOf (restOf (itemsOf state)))
        (Fin.castLE filled.1.1 handle)) = some (comMade state filled handle) :=
      (Option.some_get _).symm
    have held : readOption (itemAt (firstOf (restOf (restOf (itemsOf state))))
        (Fin.castLE filled.1.1 handle)) = some (rowMade state filled handle) :=
      (Option.some_get _).symm
    simp only [handleAnswer, made, held, CommitmentShare.agree, decide_eq_true_eq,
      Sigma.mk.injEq, heq_eq_eq, true_and]
    by_cases same : share.readCom (comMade state filled handle) =
        share.readCom (comMade state filled name)
    · simp only [same, ite_true]
      rw [firstFound_ofFn]
      unfold Hashed.Checking.leafOpened
      refine findSome_ofFn_map share.leafOf _ _ _ fun place => ?_
      rw [share.claimed_law]
      change (if natOf (firstOf (itemsOf (itemAt (rowMade state filled handle) place))) = asked
        then some (share.leafOf (firstOf (restOf (itemsOf
          (itemAt (rowMade state filled handle) place))))) else none) = _
      simp only [openingAnswer]
      split <;> rfl
    · simp only [same, ite_false, Option.map_none]
  · intro place past
    have none : readOption (itemAt (firstOf (restOf (itemsOf state))) place) = none := by
      cases found : readOption (itemAt (firstOf (restOf (itemsOf state))) place) with
      | none => rfl
      | some value =>
        exact absurd ((filled.1.2 place).mp (by rw [found]; rfl)) (Nat.not_lt.mpr past)
    simp only [handleAnswer, none]

end Share

end

end QuodLibrary.Provider
