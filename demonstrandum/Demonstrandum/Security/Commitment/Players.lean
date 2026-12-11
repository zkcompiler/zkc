module

public import Demonstrandum.Security.Commitment.Notes

/-!
# The two built players of the commitment route

The built player of the ideal game answers the hash by a world of its own and asks each cell
at the key with the payloads of the commitments seen. Under the ideal game's world it is the
committed game's world: the trace evolves as in the committed game, and the ideal table is
the committed table at the keys resolved, as every key that the committed table holds has its
commitments seen. The built player of the game of the package passes the hash on, declares
the commitments of each key as the key is asked, and answers the cells from a table of its
own. Under the world of that game it is the committed game's world with its two states
swapped.

The built player of the ideal game asks a cell for each cell that the given player asks and
nothing else that is counted; the built player of the game of the package asks the hash as
the given player does and declares at most `messages` commitments for each cell.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section


section Under

variable {ι κ : Type} {spec : OracleSpec.{0, 0} ι} {inner : OracleSpec.{0, 0} κ} {σ ρ : Type}

/-- A handler into computations that a world then answers, as one handler over the two
states. -/
def underWorld (handler : QueryImpl spec (StateT σ (OracleComp inner)))
    (world : QueryImpl inner (StateT ρ ProbComp)) : QueryImpl spec (StateT (σ × ρ) ProbComp) :=
  ⟨fun asked => StateT.mk fun state =>
    (fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ world ((handler asked).run state.1)).run state.2⟩

/-- A computation under a handler and then a world is the computation under the two as one
handler. -/
theorem run_simulateQ_under (handler : QueryImpl spec (StateT σ (OracleComp inner)))
    (world : QueryImpl inner (StateT ρ ProbComp)) {α : Type} (computation : OracleComp spec α)
    (state : σ) (other : ρ) :
    (simulateQ world ((simulateQ handler computation).run state)).run other =
      (fun result => ((result.1, result.2.1), result.2.2)) <$>
        (simulateQ (underWorld handler world) computation).run (state, other) := by
  induction computation using OracleComp.inductionOn generalizing state other with
  | pure value => simp
  | query_bind asked continuation same =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, underWorld,
      StateT.run_mk, bind_map_left, map_bind]
    refine bind_congr fun result => ?_
    exact same result.1.1 result.1.2 result.2

/-- Draws lifted beside other oracles, under a world that passes draws on, are the draws and
keep the world's state. -/
theorem run_simulateQ_liftComp {others : OracleSpec.{0, 0} κ}
    (world : QueryImpl (unifSpec + others) (StateT ρ ProbComp))
    (passes : ∀ (asked : ℕ) (state : ρ), (world (.inl asked)).run state =
      (fun value => (value, state)) <$> (liftM (unifSpec.query asked) : ProbComp (Fin (asked + 1))))
    {α : Type} (computation : ProbComp α) (state : ρ) :
    (simulateQ world (liftComp computation (unifSpec + others))).run state =
      (fun value => (value, state)) <$> computation := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp
  | query_bind asked continuation same =>
    rw [liftComp_bind, liftComp_query]
    change (simulateQ world (liftM ((unifSpec + others).query (Sum.inl asked)) >>=
      fun value => liftComp (continuation value) (unifSpec + others))).run state = _
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, passes, bind_map_left,
      same, map_bind]

end Under

section Extraction

variable {ι τ : Type} {hash : OracleSpec.{0, 0} ι} {Plain Label : Type}
  {Com : Label → Type} {Claim Seed : Type}
  [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim]
  [∀ label, DecidableEq (Com label)] [SampleableType Seed]
  (world : QueryImpl hash (StateT τ ProbComp))
  (declaring : QueryImpl (unifSpec + (hash + Package.Declares Label Com))
    (StateT (Package.Trace τ hash Label Com) ProbComp))

omit [DecidableEq Plain] [DecidableEq Claim] [SampleableType Seed] in
/-- Declarations of commitments, each taken note of at what has been asked, take note of all
of them. -/
theorem run_simulateQ_forM_declares
    (declares : ∀ entry (trace : Package.Trace τ hash Label Com),
      (declaring (.inr (.inr entry))).run trace =
        pure ((), (trace.1, trace.2.1, trace.2.2.note trace.2.1 [entry]))) :
    ∀ (entries : Handles Label Com) (trace : Package.Trace τ hash Label Com),
      (simulateQ declaring (forM entries fun entry =>
        (liftM ((unifSpec + (hash + Package.Declares Label Com)).query (.inr (.inr entry))) :
          OracleComp (unifSpec + (hash + Package.Declares Label Com)) PUnit))).run trace =
        pure ((), (trace.1, trace.2.1, trace.2.2.note trace.2.1 entries))
  | [], trace => by simp [Seen.note]
  | entry :: rest, (state, log, seen) => by
    simp only [List.forM_cons, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, declares,
      pure_bind]
    rw [run_simulateQ_forM_declares declares rest]
    rfl

/-- The constructed player of the game of the package and the world of that game are, as one
handler, the world of the committed game with its two states swapped. -/
theorem run_simulateQ_extractionHandler (messages : Nat)
    (draws : ∀ (asked : ℕ) (trace : Package.Trace τ hash Label Com),
      (declaring (.inl asked)).run trace =
        (fun value => (value, trace)) <$>
          (liftM (unifSpec.query asked) : ProbComp (Fin (asked + 1))))
    (hashes : ∀ asked (trace : Package.Trace τ hash Label Com),
      (declaring (.inr (.inl asked))).run trace = (Package.logged world asked).run trace)
    (declares : ∀ entry (trace : Package.Trace τ hash Label Com),
      (declaring (.inr (.inr entry))).run trace =
        pure ((), (trace.1, trace.2.1, trace.2.2.note trace.2.1 [entry])))
    {α : Type}
    (computation : OracleComp ((unifSpec + hash) + Cells Claim (Heard Plain Label Com) Seed) α)
    (trace : Package.Trace τ hash Label Com)
    (cells : (Cells Claim (Heard Plain Label Com) Seed).QueryCache) :
    (simulateQ declaring ((simulateQ (Package.extractionHandler messages) computation).run
        cells)).run trace =
      (fun result => ((result.1, result.2.2), result.2.1)) <$>
        (simulateQ (tableWorld (drawsAnd (Package.logged world)) (Package.notes messages))
          computation).run (trace, cells) := by
  have swapped := map_run_simulateQ_eq_of_query_map_eq
    (tableWorld (drawsAnd (Package.logged world)) (Package.notes messages))
    (underWorld (Package.extractionHandler messages) declaring) Prod.swap ?_ computation
    (trace, cells)
  · rw [Prod.swap_prod_mk] at swapped
    rw [run_simulateQ_under, ← swapped, Functor.map_map]
    rfl
  rintro ((asked | asked) | key) ⟨trace, cells⟩
  · simp [tableWorld, drawsAnd, underWorld, Package.extractionHandler, draws]
  · simp [tableWorld, drawsAnd, underWorld, Package.extractionHandler, hashes]
  · simp only [tableWorld, underWorld, Package.extractionHandler, StateT.run_mk, simulateQ_bind,
      StateT.run_bind, List.forM_eq_forM, run_simulateQ_forM_declares declaring declares, pure_bind,
      run_simulateQ_liftComp declaring draws, Prod.swap_prod_mk]
    simp [Package.notes]

end Extraction

section Ideal

variable {ι τ : Type} {hash : OracleSpec.{0, 0} ι} {Plain Label : Type}
  {Position Reply Com Payload : Label → Type} {Opening Claim Seed : Type}
  [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim]
  [∀ label, DecidableEq (Com label)] [∀ label, DecidableEq (Payload label)] [SampleableType Seed]
  (package : Package hash Plain Label Position Reply Com Payload Opening) (messages : Nat)

/-- The table of the ideal game that a table of the committed game is, at the commitments
seen: a key with payloads holds the seed of the key with commitments where the payloads are
the ones that the commitments resolve to, and nothing elsewhere. -/
def Package.idealCells (seen : Seen hash Label Com)
    (cells : (Cells Claim (Heard Plain Label Com) Seed).QueryCache) :
    (Cells Claim (Heard Plain Label (Salted Com Payload)) Seed).QueryCache :=
  QueryCache.ofFn fun key =>
    if package.resolve messages seen 0 (key.2.map Heard.withoutPayload) = key.2 then
      cells (key.1, key.2.map Heard.withoutPayload)
    else none

omit [DecidableEq Claim] [SampleableType Seed] in
/-- The ideal table of an empty table is empty. -/
theorem Package.idealCells_empty (seen : Seen hash Label Com) :
    package.idealCells messages seen (∅ : (Cells Claim (Heard Plain Label Com) Seed).QueryCache) =
      ∅ := by
  ext key
  simp [Package.idealCells]

omit [DecidableEq Claim] [SampleableType Seed] in
/-- The ideal table holds at a key resolved what the table holds at the key. -/
theorem Package.idealCells_resolve (seen : Seen hash Label Com)
    (cells : (Cells Claim (Heard Plain Label Com) Seed).QueryCache) (claim : Claim)
    (heard : List (Heard Plain Label Com)) :
    package.idealCells messages seen cells (claim, package.resolve messages seen 0 heard) =
      cells (claim, heard) := by
  simp only [Package.idealCells, QueryCache.ofFn_apply]
  rw [Package.map_withoutPayload_resolve]
  simp

omit [DecidableEq Plain] [∀ label, DecidableEq (Payload label)] [DecidableEq Claim]
  [SampleableType Seed] in
/-- Resolving heard values at commitments that were all seen is resolving them at the
commitments taken note of at a later log. -/
theorem Package.resolve_note_of_seen (seen : Seen hash Label Com) (log : QueryLog hash)
    (more : Handles Label Com) (heard : List (Heard Plain Label Com))
    (held : ∀ entry ∈ Heard.handles (heard.take messages), (seen.lookup entry).isSome) :
    package.resolve messages (seen.note log more) 0 heard = package.resolve messages seen 0 heard :=
  package.resolve_congr messages _ _ 0 heard fun entry member =>
    Seen.logOf_note_of_isSome log seen more (held entry (by simpa using member))

omit [SampleableType Seed] in
/-- A seed drawn for a key that the table did not hold: the ideal table, at the commitments
taken note of, holds it at the key resolved. -/
theorem Package.idealCells_cacheQuery (seen : Seen hash Label Com) (log : QueryLog hash)
    (cells : (Cells Claim (Heard Plain Label Com) Seed).QueryCache)
    (key : Claim × List (Heard Plain Label Com)) (seed : Seed)
    (held : ∀ other, (cells other).isSome →
      ∀ entry ∈ Heard.handles (other.2.take messages), (seen.lookup entry).isSome)
    (absent : cells key = none) :
    package.idealCells messages (seen.note log (Heard.handles (key.2.take messages)))
        (cells.cacheQuery key seed) =
      (package.idealCells messages seen cells).cacheQuery
        (key.1, package.resolve messages
          (seen.note log (Heard.handles (key.2.take messages))) 0 key.2) seed := by
  refine QueryCache.ext fun ⟨claim, heard⟩ => ?_
  by_cases same : (claim, heard) = (key.1, package.resolve messages
      (seen.note log (Heard.handles (key.2.take messages))) 0 key.2)
  · rw [same, QueryCache.cacheQuery_self, Package.idealCells_resolve, QueryCache.cacheQuery_self]
  · rw [QueryCache.cacheQuery_of_ne _ _ same]
    simp only [Package.idealCells, QueryCache.ofFn_apply]
    by_cases atKey : (claim, heard.map Heard.withoutPayload) = key
    · subst atKey
      have differs : package.resolve messages (seen.note log (Heard.handles
          ((heard.map Heard.withoutPayload).take messages))) 0 (heard.map Heard.withoutPayload) ≠
          heard := fun equal => same (by rw [equal])
      simp [differs, absent]
    · rw [QueryCache.cacheQuery_of_ne _ _ atKey]
      rcases found : cells (claim, heard.map Heard.withoutPayload) with _ | other
      · simp
      · rw [package.resolve_note_of_seen messages seen log _ (heard.map Heard.withoutPayload)
          (held (claim, heard.map Heard.withoutPayload) (by simp [found]))]

/-- Every key that a table of the committed game holds has the commitments among its first
`messages` values seen. -/
def cellsSeen (state : Package.Trace τ hash Label Com ×
    (Cells Claim (Heard Plain Label Com) Seed).QueryCache) : Prop :=
  ∀ key, (state.2 key).isSome → ∀ entry ∈ Heard.handles (key.2.take messages),
    (state.1.2.2.lookup entry).isSome

variable (world : QueryImpl hash (StateT τ ProbComp))

omit [∀ label, DecidableEq (Payload label)] in
/-- A query of the committed game keeps every key of its table seen. -/
theorem cellsSeen_query
    (asked : (unifSpec + hash) + Cells Claim (Heard Plain Label Com) Seed |>.Domain)
    (state : Package.Trace τ hash Label Com × (Cells Claim (Heard Plain Label Com) Seed).QueryCache)
    (held : cellsSeen messages state) :
    ∀ result ∈ support ((tableWorld (drawsAnd (Package.logged world)) (Package.notes messages)
      asked).run state), cellsSeen messages result.2 := by
  obtain ⟨⟨stateOfWorld, log, seen⟩, cells⟩ := state
  rcases asked with (asked | asked) | key
  · simp only [tableWorld, drawsAnd, StateT.run_mk]
    intro result member
    simp at member
    obtain ⟨_, rfl⟩ := member
    exact held
  · simp only [tableWorld, drawsAnd, Package.logged, StateT.run_mk]
    intro result member
    simp at member
    obtain ⟨_, _, _, rfl⟩ := member
    exact held
  · simp only [tableWorld, StateT.run_mk]
    intro result member
    rw [randomOracle.run_eq] at member
    have noted : ∀ entry, (seen.lookup entry).isSome →
        ((Package.notes messages key (stateOfWorld, log, seen)).2.2.lookup entry).isSome :=
      fun entry found => by
        simp only [Package.notes]
        rw [Seen.lookup_note_of_isSome log seen _ found]
        exact found
    rcases found : cells.toFn key with _ | seed
    · simp only [found] at member
      simp at member
      obtain ⟨seed, rfl⟩ := member
      intro other present entry member
      by_cases same : other = key
      · subst same
        exact Seen.isSome_lookup_note log seen _ (Or.inr member)
      · rw [QueryCache.cacheQuery_of_ne _ _ same] at present
        exact noted entry (held other present entry member)
    · simp only [found] at member
      simp at member
      subst member
      exact fun other present entry member => noted entry (held other present entry member)

/-- The ideal table of a world of draws passes draws on. -/
theorem tableWorld_ownDraws_draw (asked : ℕ)
    (state : Unit × (Cells Claim (Heard Plain Label (Salted Com Payload)) Seed).QueryCache) :
    ((tableWorld ownDraws fun (_ : Claim × List (Heard Plain Label (Salted Com Payload)))
        (state : Unit) => state) (.inl asked)).run state =
      (fun value => (value, state)) <$>
        (liftM (unifSpec.query asked) : ProbComp (Fin (asked + 1))) := by
  simp [tableWorld, ownDraws]

/-- A query of the committed game, with its state taken to the constructed player's and the
ideal table, is the query under the constructed player's handler and the ideal game's
world, where every key of the table is seen. -/
theorem idealHandler_query
    (asked : (unifSpec + hash) + Cells Claim (Heard Plain Label Com) Seed |>.Domain)
    (state : Package.Trace τ hash Label Com × (Cells Claim (Heard Plain Label Com) Seed).QueryCache)
    (held : cellsSeen messages state) :
    Prod.map id (fun state => (state.1, ((), package.idealCells messages state.1.2.2 state.2))) <$>
        (tableWorld (drawsAnd (Package.logged world)) (Package.notes messages) asked).run state =
      (underWorld (package.idealHandler messages world)
        (tableWorld ownDraws fun (_ : Claim × List (Heard Plain Label (Salted Com Payload)))
          (state : Unit) => state) asked).run
        (state.1, ((), package.idealCells messages state.1.2.2 state.2)) := by
  obtain ⟨⟨stateOfWorld, log, seen⟩, cells⟩ := state
  rcases asked with (asked | asked) | key
  · simp [tableWorld, drawsAnd, underWorld, Package.idealHandler, ownDraws]
  · simp only [underWorld, Package.idealHandler, StateT.run_mk, simulateQ_bind, simulateQ_pure,
      StateT.run_bind, run_simulateQ_liftComp _ tableWorld_ownDraws_draw]
    simp [tableWorld, drawsAnd, Package.logged]
  · simp only [tableWorld, underWorld, Package.idealHandler, StateT.run_mk, simulateQ_bind,
      simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure, map_bind]
    rw [randomOracle.run_eq, randomOracle.run_eq]
    rcases found : cells.toFn key with _ | seed
    · have absentIdeal : (package.idealCells messages seen cells).toFn (key.1, package.resolve
          messages (seen.note log (Heard.handles (key.2.take messages))) 0 key.2) = none := by
        simp only [Package.idealCells, QueryCache.ofFn_apply]
        rw [Package.map_withoutPayload_resolve]
        simp [found]
      simp only [absentIdeal]
      simp [Package.notes, package.idealCells_cacheQuery messages seen log cells key _
        (fun other present => held other present) found]
    · have seenSame : seen.note log (Heard.handles (key.2.take messages)) = seen :=
        Seen.note_of_forall_isSome log seen _ (held key (by simp [found]))
      have presentIdeal : (package.idealCells messages seen cells).toFn (key.1, package.resolve
          messages (seen.note log (Heard.handles (key.2.take messages))) 0 key.2) = some seed := by
        rw [seenSame, Package.idealCells_resolve]
        exact found
      simp only [presentIdeal]
      simp [seenSame, Package.notes]

/-- The constructed player of the ideal game under that game's world is the committed game's
world, with the trace kept and the table taken to the ideal one, where every key of the table
is seen. -/
theorem run_simulateQ_idealHandler {α : Type}
    (computation : OracleComp ((unifSpec + hash) + Cells Claim (Heard Plain Label Com) Seed) α)
    (trace : Package.Trace τ hash Label Com)
    (cells : (Cells Claim (Heard Plain Label Com) Seed).QueryCache)
    (held : cellsSeen messages (trace, cells)) :
    (simulateQ (tableWorld ownDraws fun (_ : Claim × List (Heard Plain Label (Salted Com Payload)))
        (state : Unit) => state)
      ((simulateQ (package.idealHandler messages world) computation).run trace)).run
        ((), package.idealCells messages trace.2.2 cells) =
      (fun result => ((result.1, result.2.1),
          ((), package.idealCells messages result.2.1.2.2 result.2.2))) <$>
        (simulateQ (tableWorld (drawsAnd (Package.logged world)) (Package.notes messages))
          computation).run (trace, cells) := by
  have projected := map_run_simulateQ_eq_of_query_map_eq_inv'
    (tableWorld (drawsAnd (Package.logged world)) (Package.notes messages))
    (underWorld (package.idealHandler messages world)
      (tableWorld ownDraws fun (_ : Claim × List (Heard Plain Label (Salted Com Payload)))
        (state : Unit) => state))
    (cellsSeen messages)
    (fun state => (state.1, ((), package.idealCells messages state.1.2.2 state.2)))
    (fun asked state held => cellsSeen_query messages world asked state held)
    (fun asked state held => idealHandler_query package messages world asked state held)
    computation (trace, cells) held
  rw [run_simulateQ_under, ← projected, Functor.map_map]
  rfl

end Ideal

section Counts

variable {ι τ : Type} {hash : OracleSpec.{0, 0} ι} {Plain Label CoinType : Type}
  {Coin : CoinType → Type} {Position Reply Com Payload : Label → Type}
  {Opening Claim View Output Witness OutputWitness : Type}
  [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim]
  [∀ label, DecidableEq (Com label)] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)]

/-- A computation of draws lifted beside other oracles asks none of them. -/
theorem isQueryBoundP_liftComp_left {κ : Type} {others : OracleSpec.{0, 0} κ} {α : Type}
    (counted : ℕ ⊕ κ → Prop) [DecidablePred counted] (free : ∀ n, ¬ counted (.inl n))
    (computation : ProbComp α) :
    IsQueryBoundP (liftComp computation (unifSpec + others)) counted 0 := by
  induction computation using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t mx ih =>
      rw [liftComp_bind, liftComp_query]
      change IsQueryBoundP (liftM ((unifSpec + others).query (Sum.inl t)) >>=
        fun u ↦ liftComp (mx u) (unifSpec + others)) counted 0
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (free t), fun u ↦ by simpa [free t] using ih u⟩

omit [DecidableEq Plain] [DecidableEq Claim] [∀ label, DecidableEq (Payload label)] in
/-- The built player of the ideal game asks no more cells than the given player. -/
theorem toIdeal_cells (package : Package hash Plain Label Position Reply Com Payload Opening)
    (messages : Nat) (world : QueryImpl hash (StateT τ ProbComp)) (start : τ) {Seed Answer : Type}
    (player : Unit → OracleComp ((unifSpec + hash) + Cells Claim (Heard Plain Label Com) Seed)
      (Claim × List (Heard Plain Label Com) × Answer)) (count : Nat)
    (held : (player ()).IsQueryBoundP (fun index => index.isRight = true) count) :
    (package.toIdeal messages world start player ()).IsQueryBoundP
      (fun index => index.isRight = true) count := by
  simp only [Package.toIdeal, bind_pure_comp]
  refine (isQueryBoundP_map_iff _ _ _).2 (held.simulateQ_run_StateT_of_step ?_ _)
  rintro ((n | asked) | key) ⟨state, log, seen⟩
  · simp [Package.idealHandler]
  · simp only [Package.idealHandler, StateT.run_mk, Sum.isRight_inl, Bool.false_eq_true,
      ↓reduceIte]
    exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_liftComp_left _ (by simp) _)
      fun _ => by simp
  · simp [Package.idealHandler]

/-- Steps over a list, each of which asks a class at most a number of times, ask it at most
that number for each item. -/
theorem isQueryBoundP_forM {κ : Type} {spec : OracleSpec.{0, 0} κ} {α : Type}
    (counted : κ → Prop) [DecidablePred counted] (step : α → OracleComp spec Unit) (each : ℕ)
    (single : ∀ item, IsQueryBoundP (step item) counted each) :
    ∀ items : List α, IsQueryBoundP (items.forM step) counted (items.length * each)
  | [] => by simp
  | item :: rest => by
    rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact isQueryBoundP_bind (single item) fun _ _ =>
      isQueryBoundP_forM counted step each single rest

omit [DecidableEq Label] [DecidableEq Plain] in
/-- Heard values have no more handles than values. -/
theorem Heard.length_handles {Handle : Label → Type} :
    ∀ heard : List (Heard Plain Label Handle), (Heard.handles heard).length ≤ heard.length
  | [] => le_rfl
  | .plain _ :: rest => (Heard.length_handles rest).trans (Nat.le_succ _)
  | .oracle _ _ :: rest => Nat.succ_le_succ (Heard.length_handles rest)

/-- The built player of the game of the package declares at most `messages` commitments for
each cell that the given player asks. -/
theorem toExtraction_declared (messages : Nat) {Seed Answer : Type} [SampleableType Seed]
    (player : Unit → OracleComp ((unifSpec + hash) + Cells Claim (Heard Plain Label Com) Seed)
      (Claim × List (Heard Plain Label Com) × Answer)) (count : Nat)
    (held : (player ()).IsQueryBoundP (fun index => index.isRight = true) count) :
    (Package.toExtraction messages player ()).IsQueryBoundP
      (fun index : ℕ ⊕ (ι ⊕ (label : Label) × Com label) =>
        (match index with | .inr (.inr _) => true | _ => false) = true) (count * messages) := by
  simp only [Package.toExtraction, bind_pure_comp]
  refine (isQueryBoundP_map_iff _ _ _).2 (held.simulateQ_run_of_step_le ?_ ?_ _)
  · rintro ((n | asked) | key) cell table
    · simp at cell
    · simp at cell
    · simp only [Package.extractionHandler, StateT.run_mk]
      refine isQueryBoundP_bind_le (isQueryBoundP_forM _ _ 1 (fun entry => by simp) _)
        (fun _ _ => isQueryBoundP_liftComp_left _ (by simp) _) ?_
      simpa using (Heard.length_handles _).trans (List.length_take_le _ _)
  · rintro ((n | asked) | key) cell table
    · simp [Package.extractionHandler]
    · simp [Package.extractionHandler]
    · simp at cell

/-- The built player of the game of the package asks a class of the hash no more often than
the given player. -/
theorem toExtraction_hash (messages : Nat) {Seed Answer : Type} [SampleableType Seed]
    (player : Unit → OracleComp ((unifSpec + hash) + Cells Claim (Heard Plain Label Com) Seed)
      (Claim × List (Heard Plain Label Com) × Answer)) (count : Nat) (counted : ι → Bool)
    (held : (player ()).IsQueryBoundP
      (fun index => Sum.elim (Sum.elim (fun _ => false) counted) (fun _ => false) index = true)
      count) :
    (Package.toExtraction messages player ()).IsQueryBoundP
      (fun index : ℕ ⊕ (ι ⊕ (label : Label) × Com label) =>
        (match index with | .inr (.inl asked) => counted asked | _ => false) = true) count := by
  simp only [Package.toExtraction, bind_pure_comp]
  refine (isQueryBoundP_map_iff _ _ _).2 (held.simulateQ_run_StateT_of_step ?_ _)
  rintro ((n | asked) | key) table
  · simp [Package.extractionHandler]
  · by_cases hit : counted asked <;> simp [Package.extractionHandler, hit]
  · simp only [Package.extractionHandler, StateT.run_mk]
    refine isQueryBoundP_bind_zero _ _ ?_ (fun _ => isQueryBoundP_liftComp_left _ (by simp) _)
    have bound := isQueryBoundP_forM (spec := unifSpec + (hash + Package.Declares Label Com))
      (fun index => (match index with | .inr (.inl asked) => counted asked | _ => false) = true)
      (fun entry => (liftM ((unifSpec + (hash + Package.Declares Label Com)).query
        (.inr (.inr entry))) : OracleComp _ Unit)) 0 (fun entry => by simp)
      (Heard.handles (key.2.take messages))
    rw [Nat.mul_zero] at bound
    exact bound

/-- The built player of the ideal game keeps to the budget of a player of the committed
game. -/
theorem Package.toIdeal_within
    (package : Package hash Plain Label Position Reply Com Payload Opening)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (drawing : Drawing CoinType Coin) (messages : Nat)
    (read : (label : Label) → Payload label → Position label → Reply label)
    (world : QueryImpl hash (StateT τ ProbComp)) (start : τ) (classes : List (Key × (ι → Bool)))
    (relationIn : Claim → Witness → Prop) (relationOut : Output → OutputWitness → Prop)
    (extract : Claim → Path (Heard Plain Label (Salted Com Payload)) CoinType Coin → Output →
      OutputWitness → Option Witness) (budget : Budget) player
    (held : (package.committed names drawing messages world start classes relationIn relationOut
      extract).within budget player) :
    (package.ideal names drawing read relationIn relationOut extract).within budget
      (package.toIdeal messages world start player) := by
  intro input entry member
  simp only [Package.ideal, Interaction.stateRestoration, stateRestoration, stateRestorationAt,
    Game.search, List.map_nil] at member
  obtain rfl := List.mem_singleton.mp member
  exact toIdeal_cells package messages world start player _ (held () _ List.mem_cons_self)

omit [∀ label, DecidableEq (Payload label)] in
/-- The built player of the game of the package keeps to the counts of the budget of a player
of the committed game. -/
theorem Package.toExtraction_within
    (package : Package hash Plain Label Position Reply Com Payload Opening)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (drawing : Drawing CoinType Coin) (messages : Nat)
    (read : (label : Label) → Payload label → Position label → Reply label)
    (world : QueryImpl hash (StateT τ ProbComp)) (start : τ) (classes : List (Key × (ι → Bool)))
    (relationIn : Claim → Witness → Prop) (relationOut : Output → OutputWitness → Prop)
    (extract : Claim → Path (Heard Plain Label (Salted Com Payload)) CoinType Coin → Output →
      OutputWitness → Option Witness) (budget : Budget) player
    (held : (package.committed names drawing messages world start classes relationIn relationOut
      extract).within budget player) :
    (package.extraction messages read world start classes).within
      (Package.extractionCounts messages budget) (Package.toExtraction messages player) := by
  intro input entry member
  simp only [Package.extraction, Game.search] at member
  rcases List.mem_cons.mp member with rfl | member
  · refine (toExtraction_declared messages player _ (held () _ List.mem_cons_self)).mono ?_
    simp [Package.extractionCounts]
  · obtain ⟨original, inClasses, rfl⟩ := List.mem_map.mp member
    refine (toExtraction_hash messages player _ original.2 (held () (original.1, _) ?_)).mono ?_
    · simp only [Package.committed, stateRestoration, stateRestorationAt, Game.search, beside,
        List.map_map, Function.comp_def]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨original, inClasses, rfl⟩)
    · simp [Package.extractionCounts]

end Counts

end

end Demonstrandum
