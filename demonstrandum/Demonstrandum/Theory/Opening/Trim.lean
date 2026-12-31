module

public import Demonstrandum.Theory.Opening.SharedSplit

/-!
# Rules extended to a larger primitive, read at the trimmed log

A trim map takes a log of a larger primitive to a log of the primitive. `trimmed` trims the log
of each root seen. A lookup in the trimmed list is the trimmed lookup (`lookup_trimmed`), the
log of a root is the trimmed log where the trim of the empty log is empty (`log_trimmed`), and
noting roots commutes with trimming (`note_trimmed`). So the rules extended by the trim
(`Rules.extend`, in `Opening.Composition`) are broken at the roots seen exactly where the rules
are broken at the trimmed list (`broken_trimmed`): extraction reads only the trimmed log.

A state of the game over a primitive (`OracleTrace`) is the cache of its random oracle, the log and
the roots seen. `restrictTrace` maps a state at the larger primitive to one at the primitive by
a projection of caches, the trim and `trimmed`. Where a lifted program, run lazily at a cache,
runs as the program at the projected cache, the referee of the extended rules is the referee of
the rules at the restricted state (`referee_trimmed`).

`partition` pairs a private state read off the larger cache with the restricted state. In
`advantage_trimmed`, each step of the world of the player over the larger primitive, mapped by
`partition`, is the step of a handler linked to the world over the primitive (the probability
library's `QueryImpl.Stateful.link`), and the projection of the empty cache is empty. Then the
advantage of a player at the game of the extended rules is the advantage at the game of the rules
over the primitive of the player translated by the handler (`translated`, in `Route.Carried`).
The player's whole run is kept, the logs of its declarations included, up to the private state.
-/

namespace Demonstrandum.Opening

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι}
  {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output : Type}

variable {κ : Type} {larger : OracleSpec.{0, 0} κ}
  (trim : QueryLog larger → QueryLog prim)
  [DecidableEq Label] [∀ l, DecidableEq (Com l)]

/-- The roots seen, each with its log trimmed. -/
def trimmed (seen : Seen larger Label Com) : Seen prim Label Com :=
  seen.map fun entry => (entry.1, trim entry.2)

/-- A lookup in the trimmed list is the trimmed lookup. -/
theorem lookup_trimmed (seen : Seen larger Label Com) (x : (l : Label) × Com l) :
    (trimmed trim seen).lookup x = (seen.lookup x).map trim := by
  induction seen with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨root, log⟩ := entry
    by_cases eq : x = root
    · simp [trimmed, List.lookup, eq]
    · simpa [trimmed, List.lookup, beq_eq_false_iff_ne.mpr eq] using ih

/-- Where the trim of the empty log is empty, the log of a root in the trimmed list is its
trimmed log. -/
theorem log_trimmed (empty : trim [] = []) (seen : Seen larger Label Com)
    (x : (l : Label) × Com l) :
    (trimmed trim seen).logOf x = trim (seen.logOf x) := by
  rw [Seen.logOf, lookup_trimmed, Seen.logOf]
  cases seen.lookup x <;> simp [empty]

/-- Noting roots and then trimming is trimming and then noting the roots at the trimmed log. -/
theorem note_trimmed (seen : Seen larger Label Com) (log : QueryLog larger)
    (more : Handles Label Com) :
    trimmed trim (seen.note log more) = (trimmed trim seen).note (trim log) more := by
  induction more generalizing seen with
  | nil => rfl
  | cons x rest ih =>
    rw [Seen.note, ih, Seen.note, lookup_trimmed, Option.isSome_map]
    split <;> simp [trimmed]

variable (P : Rules prim Com Payload Position Reply Evidence) [prim ⊂ₒ larger]

/-- The extended rules are broken at the roots seen exactly where the rules are broken at the
trimmed list. -/
theorem broken_trimmed (empty : trim [] = []) (seen : Seen larger Label Com)
    (items : List (Assertion Com Position Reply Evidence)) :
    (P.extend larger trim).Broken seen items ↔ P.Broken (trimmed trim seen) items := by
  unfold Rules.Broken
  apply or_congr
  · apply exists_congr
    intro l
    cases hold : P.holding l <;> simp [Rules.extend, hold, log_trimmed trim empty]
  · apply exists_congr
    intro l
    cases hold : P.holding l <;> simp [Rules.extend, hold]

variable [DecidableEq ι] [∀ i, SampleableType (prim.Range i)]
  [DecidableEq κ] [∀ i, SampleableType (larger.Range i)]
  (project : larger.QueryCache → prim.QueryCache)
  (tariff : Label → Nat) (count work : Nat)

/-- The state of the game over a primitive: the cache of its random oracle, the log and the
roots seen. -/
abbrev OracleTrace (prim : OracleSpec.{0, 0} ι) (Com : Label → Type) :=
  CommitmentPackage.Trace prim.QueryCache prim Label Com

/-- A state at the larger primitive as one at the primitive: the cache projected, and the log
and the logs of the roots trimmed. -/
def restrictTrace (st : OracleTrace larger Com) : OracleTrace prim Com :=
  (project st.1, trim st.2.1, trimmed trim st.2.2)

/-- Where a lifted program run lazily at a cache runs as the program at the projected cache, the
referee of the extended rules is the referee of the rules at the restricted state. -/
theorem referee_trimmed (empty : trim [] = [])
    (checks : ∀ {α : Type} (prog : OracleComp prim α) (cache : larger.QueryCache),
      Tables.lazily (liftComp prog larger) cache = Tables.lazily prog (project cache))
    (st : OracleTrace larger Com) (items : List (Assertion Com Position Reply Evidence)) :
    (P.extend larger trim).referee tariff count work larger.randomOracle st items =
      P.referee tariff count work prim.randomOracle (restrictTrace trim project st) items := by
  unfold Rules.referee
  split
  · simp only [restrictTrace]
    have h := checks (P.check items) st.1
    unfold Tables.lazily at h
    change _ <$> (simulateQ larger.randomOracle (liftComp (P.check items) larger)).run' st.1 = _
    rw [h]
    refine congrArg (· <$> (simulateQ prim.randomOracle (P.check items)).run' (project st.1)) ?_
    funext report
    apply decide_eq_decide.mpr
    rw [← note_trimmed, broken_trimmed trim P empty]
  · rfl

/-- A state at the larger primitive as a private state read off its cache, beside the restricted
state. -/
def partition {σ : Type} (own : larger.QueryCache → σ) (st : OracleTrace larger Com) :
    σ × OracleTrace prim Com :=
  (own st.1, restrictTrace trim project st)

/-- On a game over a larger primitive, the player's whole run, the logs of its
declarations included, is kept up to a private state. -/
theorem advantage_trimmed {σ : Type}
    (own : larger.QueryCache → σ)
    (handler : QueryImpl (Services larger Com) (StateT σ (OracleComp (Services prim Com))))
    (empty : trim [] = []) (initial : project ∅ = ∅)
    (steps : ∀ q (st : OracleTrace larger Com),
      Prod.map id (partition trim project own) <$>
          (CommitmentPackage.extractionWorld larger.randomOracle q).run st =
        ((QueryImpl.Stateful.link handler
          (CommitmentPackage.extractionWorld prim.randomOracle)) q).run
          (partition trim project own st))
    (checks : ∀ {α : Type} (prog : OracleComp prim α) (cache : larger.QueryCache),
      Tables.lazily (liftComp prog larger) cache = Tables.lazily prog (project cache))
    (classes : List (Key × (ι → Bool))) (all : List (Key × (κ → Bool)))
    (player : Unit → OracleComp (Services larger Com)
      (List (Assertion Com Position Reply Evidence))) :
    ((P.extend larger trim).game tariff count work larger.randomOracle ∅ all).advantage player =
      (P.game tariff count work prim.randomOracle ∅ classes).advantage
        (translated handler (own ∅) player) := by
  let st : OracleTrace larger Com := (∅, [], [])
  have init : partition trim project own st = (own ∅, ∅, [], []) := by
    simp [partition, st, restrictTrace, empty, initial, trimmed]
  have runs := map_run_simulateQ_eq_of_query_map_eq
    (CommitmentPackage.extractionWorld larger.randomOracle)
    (QueryImpl.Stateful.link handler (CommitmentPackage.extractionWorld prim.randomOracle))
    (partition trim project own) steps (player ()) st
  rw [init] at runs
  simp only [Rules.game, translated, run_simulateQ_simulateQ_run', ← runs, bind_map_left]
  have ref := referee_trimmed trim P project tariff count work empty checks
  simp only [ref]
  rfl

end

end Demonstrandum.Opening
