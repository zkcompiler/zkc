module

meta import QuodProofs.Application
import QuodProofsTests.Application.Rounds
import QuodProofsTests.Application.Fields
import QuodProofsTests.Application.Refusals
import QuodProofsTests.Application.Response
import QuodSchemes.EqualRatio.Completeness.Rule
import QuodSchemes.EqualRatio.Soundness.Rule

/-!
One unordered catalog covers actual scheme goals, interactions with two calls, loops
in both directions and an existentially quantified bound. No entry names a target.
-/

namespace QuodProofsTests.Application

open Lean Meta QuodProofs Demonstrandum QuodSchemes.RepeatedRound.Protocol
open QuodSchemes.RepeatedRound Demonstrandum.Source Quod.Datum OracleSpec OracleComp

private meta def catalog := #[
  ``Nonempty.intro, ``RoundByRound.seq, ``RoundByRound.iterate,
  ``Complete.iterate, ``Complete.speak_iterate, ``Complete.speak_seq, ``roundSound, ``roundComplete,
  ``Exists.intro, ``Export.seq, ``Export.iterate, ``roundEvidence,
  ``Export.seq_error_le, ``Interaction.iterateError_le, ``le_refl,
  ``And.intro, ``Laws.response, ``QuodSchemes.EqualRatio.Completeness.of_honest_response,
  ``QuodSchemes.EqualRatio.Soundness.of_unique_challenge]

private meta def inputs :=
  #[``Laws.Associate, ``QuodSchemes.EqualRatio.UniqueChallenge, ``Laws.Distribute]

-- The second size is independent. A proof for the first child cannot pay for both.
private def wrongBound : Prop :=
  ∀ {I : Interpretation vocabulary} [∀ type, SampleableType (CoinOf I type)],
    SameBytes I → ∀ (answers : QueryImpl (Asks I) Id) (a b : Nat),
      ∃ e : Export ((roundInteraction answers a).seq (roundOutput answers a)
        (roundInteraction answers b)) holdsTrue holdsTrue,
        ∀ claim path, e.error claim path ≤
          1 / (challengeSize a : ENNReal) + 1 / (challengeSize a : ENNReal)

-- Deliberately allow no messages. The empty set has every predicate even when the
-- round actually says a value. Keeping the record's type alone would miss this edit.
private def silent {I : Interpretation vocabulary} (top : Nat) :
    Val I.carrier → Fin (challengeSize top) →
      Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) → Option (Val I.carrier) :=
  fun _ _ _ => none

run_meta do
  let complete := #[``QuodSchemes.EqualRatio.Completeness.of_honest_response, ``Laws.response]
  let fieldLaws := #[``Laws.Associate, ``Laws.Distribute]
  for (goal, facts, route) in [
      (``Rounds.two, #[], #[``Nonempty.intro, ``RoundByRound.seq, ``roundSound, ``roundSound]),
      (``Rounds.many, #[], #[``Nonempty.intro, ``RoundByRound.iterate, ``roundSound]),
      (``Rounds.honest, #[], #[``Exists.intro, ``Complete.iterate, ``roundComplete,
        ``Complete.speak_iterate]),
      (``Rounds.composite, #[], #[``Exists.intro, ``Export.seq, ``roundEvidence, ``Export.iterate,
        ``roundEvidence, ``Export.seq_error_le, ``le_refl, ``Interaction.iterateError_le, ``le_refl]),
      (``QuodProofs.EqualRatio.soundness, #[``QuodSchemes.EqualRatio.UniqueChallenge],
        #[``QuodSchemes.EqualRatio.Soundness.of_unique_challenge]),
      (``QuodProofs.EqualRatio.completeness, fieldLaws, complete),
      (``Fields.both, fieldLaws, #[``And.intro] ++ complete ++ complete)] do
    let target ← proposition goal
    let plan ← derive target inputs catalog
    unless plan.inputs == facts && plan.rules == route do
      throwError "unexpected inputs or rule applications at {goal}"
    let reversed ← derive target inputs catalog.reverse
    unless plan.value == reversed.value do throwError "order changed the proof"
    for used in route.toList.eraseDups do
      refuses "unsupported" (derive target inputs (catalog.erase used))
  refuses "unsupported" (derive (← proposition ``wrongBound) inputs catalog)
  let honest ← proposition ``Rounds.honest
  let changed := honest.replace fun e =>
    if e.isConstOf ``roundSpeak then some (mkConst ``silent) else none
  check changed
  refuses "unsupported" (derive changed inputs catalog)

end QuodProofsTests.Application
