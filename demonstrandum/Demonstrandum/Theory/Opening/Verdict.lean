module

public import Demonstrandum.Theory.Opening.Replay
import Demonstrandum.Theory.Bounds

/-!
# The committed verdict at one transcript: ideal acceptance or a win of the provider's referee

A commitment heard in a transcript is taken to a salted payload by `withPayload`: the
commitment is the salt, and the payload is the one extracted at the log at which the table of
what was seen holds the commitment (`Seen.logOf`). This module bounds the committed verdict at
one transcript by the ideal decision at those payloads and the provider's referee.

Where every label extracts (`P.holding l = .extracts (extract l)`), let a result of the decision be
`Recorded` (in `Opening.Reading`): within the count and the work of the budget, each occurrence at a
commitment of the handles, and run to its output by every answer function that answers each
occurrence's query by its reply. Where the occurrences do not break the rules (`Rules.Broken`, in
`Opening.Games`) at the table noted with the log and with the commitments of the occurrences
(`roots`), the ideal interaction accepts the view and the handles, each with the payload extracted
at the table noted with any list that holds the handles, with the result's output
(`Rules.ideal_accepts_of_not_broken`): each reply is then the read of the payload extracted at its
commitment, so reading the payloads is such an answer function. Each occurrence is judged on its
own, so two occurrences of one query with two replies cannot both agree with one payload.
`acceptance_of_output` forgets the output: acceptance at an output is acceptance of
`NamedInteraction.acceptance`.

At a recorded result, the chance that `Rules.verdict` says yes, which runs the check in the world
and asks that it pass at a claim that is not valid, is at most the chance that the ideal decision at
the extracted payloads accepts at a claim that is not valid, plus the chance that the provider's
referee (`Rules.referee`) wins at the trace and the occurrences (`Rules.verdict_le`). The two runs
share the check: where it passes, either the occurrences break the rules, which the referee counts
as a win, or `Rules.ideal_accepts_of_not_broken` gives ideal acceptance.

SKELETON: real.
-/

namespace Demonstrandum.Opening

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι}
  {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output : Type}


variable [DecidableEq Label] (P : Rules prim Com Payload Position Reply Evidence)
  (format : Format Plain Reply Evidence)
  (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
  [∀ l, DecidableEq (Com l)]
  (extract : ∀ l, Com l → QueryLog prim → Payload l)

/-- A commitment as a salted payload: the commitment is the salt, and the payload is the one
extracted at the log at which `seen` holds the commitment. -/
def withPayload (seen : Seen prim Label Com) (l : Label) (root : Com l) : Salted Com Payload l :=
  (root, extract l root (seen.logOf ⟨l, root⟩))

/-- Where the recorded result does not break the rules, the ideal decision accepts at the
payloads extracted at the handles. No first-answer convention occurs in this implication. -/
theorem Rules.ideal_accepts_of_not_broken
    (extracts : ∀ l, P.holding l = .extracts (extract l))
    {tariff : Label → Nat} {count work : Nat}
    (claim : Claim) (view : View) (handles : Handles Label Com)
    (result : Result Com Position Reply Evidence Output)
    (correct : Recorded handles tariff count work ((names.over Com).decision claim
      (view, handles)).run result)
    (log : QueryLog prim) (previous : Seen prim Label Com) (offered : Handles Label Com)
    (contains : ∀ entry ∈ handles, entry ∈ offered)
    (faithful : ¬ P.Broken (previous.note log (roots result.2)) result.2) :
    (names.ideal Com P.read).accepts claim
      (view, Handles.mapHandle (withPayload extract (previous.note log offered)) handles)
      result.1 := by
  unfold NamedInteraction.ideal AskingInteraction.answered
  dsimp only
  rw [decision_map, simulate_redirect]
  apply correct.2.2.2
  rintro ⟨l, root, pos, reply, proof⟩ here
  change reply = P.read l (extract l root ((previous.note log offered).logOf ⟨l, root⟩)) pos
  have there := contains _ (correct.2.2.1 _ here)
  have inside : (⟨l, root⟩ : (i : Label) × Com i) ∈ roots result.2 :=
    List.mem_map.mpr ⟨_, here, rfl⟩
  rw [Seen.logOf_note_of_mem log previous there inside]
  exact of_not_not fun different =>
    faithful (.inl ⟨l, root, pos, reply, proof, here, extract l, extracts l, different⟩)

omit [∀ l, DecidableEq (Com l)] in
/-- Ideal acceptance at an output is acceptance of `NamedInteraction.acceptance`, whose output
is forgotten. -/
theorem acceptance_of_output
    (read : ∀ l, Payload l → Position l → Reply l)
    (claim : Claim) (tr : View × Handles Label (Salted Com Payload)) (value : Output)
    (accept : (names.ideal Com read).accepts claim tr value) :
    (names.acceptance.ideal Com read).accepts claim tr () := by
  simp only [NamedInteraction.ideal, AskingInteraction.answered, NamedInteraction.over,
    NamedInteraction.acceptance, decideWith_map, OptionT.run_map, simulateQ_map, Id.run_map] at *
  rw [accept]
  rfl

open Classical in
/-- At a `Recorded` result, `Rules.verdict` says yes no more often than the ideal decision at the
extracted payloads accepts a claim that is not valid, plus the chance that `Rules.referee` wins
at the trace and the occurrences. -/
theorem Rules.verdict_le (extracts : ∀ l, P.holding l = .extracts (extract l))
    (tariff : Label → Nat) (count work : Nat)
    (world : QueryImpl prim (StateT τ ProbComp)) (valid : Claim → Prop)
    (trace : CommitmentPackage.Trace τ prim Label Com) (claim : Claim)
    (view : View) (handles : Handles Label Com)
    (result : Result Com Position Reply Evidence Output)
    (correct : Recorded handles tariff count work ((names.over Com).decision claim
      (view, handles)).run result)
    (offered : Handles Label Com) (contains : ∀ entry ∈ handles, entry ∈ offered) :
    Pr{let outcome ← (P.verdict world valid trace.1 claim
      ([] : Path (Heard Plain Label Com) CoinType Coin) ((view, handles), result) ()).run'
        trace.1}[outcome = true] ≤
      Pr{let outcome ← (pure (decide ((names.acceptance.ideal Com P.read).accepts claim
        (view, Handles.mapHandle (withPayload extract (trace.2.2.note trace.2.1 offered)) handles)
        () ∧ ¬valid claim)) : ProbComp Bool)}[outcome = true] +
      Pr{let outcome ← P.referee tariff count work world trace result.2}[outcome = true] := by
  simp only [Rules.verdict, Rules.referee, correct.1, correct.2.1, and_self, ↓reduceIte,
    StateT.run'_eq, StateT.run_map, map_pure, bind_pure_comp, Functor.map_map]
  refine prEvent_map_le_pure_add_map _ _ _ _ fun found _ holds => ?_
  simp only [decide_eq_true_eq] at holds ⊢
  rcases found with ⟨(_ | kept), next⟩
  · by_cases broken : P.Broken (trace.2.2.note trace.2.1 (roots result.2)) result.2
    · exact Or.inr broken
    · exact Or.inl ⟨acceptance_of_output names P.read claim _ _
        (P.ideal_accepts_of_not_broken names extract extracts claim view handles result correct
          trace.2.1 trace.2.2
          offered contains broken), holds.2⟩
  · exact (Bool.false_ne_true holds.1).elim

end

end Demonstrandum.Opening
