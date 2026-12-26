module

import Demonstrandum.Semantics.Branch
import Demonstrandum.Semantics.Signature
import Demonstrandum.Semantics.Steps
import DemonstrandumTests.Support.Sources

/-!
The end of a decision after its last check (`Demonstrandum.afterCheck`), at the decision that
projection gives of the challenge, whose verifier is told that the second bit which it heard is the
coin which it drew. The decision takes the transcript apart, calls the check, and goes on as after a
check, whatever program it has for the check (`decision_calls`). So by the law it accepts where the
two are the same, and rejects elsewhere (`challenge_decides`).
-/

namespace DemonstrandumTests.Semantics.Branch

open Demonstrandum Quod.Datum DemonstrandumTests.Sources

/-- The decision of the challenge, as projection gives it. -/
def decision : Resolved := (challengeLinked.program? vocabulary .decide).get (by decide +kernel)

/-- **The decision goes on as after a check**: projection writes this branch for a `guard`. -/
theorem decision_calls : ∃ code : Def,
    decision = .mk code 0 [] [] [(.mk equal 0 [] [] [] [], [])] [] ∧
      ∀ (check : Resolved) (first second coin : Val interpretation.carrier), ∃ inHand,
        meaning interpretation (.mk code 0 [] [] [(check, [])] []) []
            [.tuple [], .tuple [first, second, coin]] =
          meaning interpretation check [] [second, coin] >>= fun outcome =>
            afterCheck interpretation inHand [] [] outcome
              [coin, second, first, .tuple [first, second, coin], .tuple []] := by
  rw [show decision = _ by cbv]
  exact ⟨_, rfl, fun _ _ _ _ => ⟨_, rfl⟩⟩

/-- The decision accepts where the second bit is the coin, and rejects elsewhere. -/
theorem challenge_decides (first second coin : Bool) :
    meaning interpretation decision []
        [.tuple [], .tuple [.bool first, .bool second, .bool coin]] =
      if second = coin then pure (.tuple []) else exit .reject := by
  obtain ⟨code, same, calls⟩ := decision_calls
  obtain ⟨inHand, called⟩ := calls (.mk equal 0 [] [] [] []) (.bool first) (.bool second)
    (.bool coin)
  have compared : meaning interpretation (.mk equal 0 [] [] [] []) [] [.bool second, .bool coin] =
      pure (.bool (decide (second = coin))) := by cases second <;> cases coin <;> rfl
  rw [same, called, compared, pure_bind, afterCheck_boolean]
  exact if_congr decide_eq_true_iff rfl rfl

-- The control: the law is of a Boolean. Where the check gave another value the run faults, which is
-- neither of the two ends.
example (inHand : Environment interpretation) (values : List (Val interpretation.carrier)) :
    afterCheck interpretation inHand [] [] (.tuple []) values = exit .fault := by
  unfold afterCheck
  rw [evalStatements_cons, evalStatement_branch]
  exact exit_bind _ _

end DemonstrandumTests.Semantics.Branch
