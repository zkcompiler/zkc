module

import Demonstrandum.Semantics.Signature
import Demonstrandum.Semantics.Steps
public import Demonstrandum.Semantics.Spec.Eval
public import Quod.Description.Code

/-!
# A branch on a value that is not known

The meaning of code is computed where its values are known. A branch on a Boolean that code
computed from what an operation answered is not: the interpreter's case split on it stands
open, and no computation closes it. This law takes the split out: the branch is the arm of
the Boolean, whatever the Boolean is. A proof about such code computes the meaning up to the
branch, uses the law, and goes on by the two cases.

The decision of a protocol that ends with a `guard` and has no output ends with such a branch
(`afterCheck`). It accepts where the check holds, and rejects elsewhere (`afterCheck_boolean`).
-/

namespace Demonstrandum

open Quod.Datum

public section

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

/-- A branch on a Boolean value takes the arm of the value: the first arm at false, the
second at true. -/
theorem evalStatement_branch_boolean
    (environment : Environment I) (naturals : List Nat) (type : Ty) (subject : Nat)
    (arms : List Body) (indices : List Nat) (values : List (Val I.carrier)) (chosen : Bool)
    (found : values[subject]? = some (.bool chosen)) :
    evalStatement I environment naturals (.branch type .boolean subject arms) indices values =
      evalArm I environment naturals arms (if chosen then 1 else 0) indices values := by
  rw [evalStatement_branch, found]
  cases chosen <;> rfl

/-- **What a decision does after its last check**, at a protocol that has no output: the branch that
projection writes for a `guard`, on the value that the check gave, and then the empty tuple, the
decision's result. The values are those that the decision has computed before the check. -/
@[expose] def afterCheck (environment : Environment I) (naturals indices : List Nat)
    (outcome : Val I.carrier) (values : List (Val I.carrier)) : Process I (Val I.carrier) :=
  evalStatements I environment naturals [
    .branch Core.unit .boolean 0
      [ending .reject Core.unit, .mk [.compute Core.unit (.tuple [])] 0],
    .compute Core.unit (.tuple [])] 0 indices (outcome :: values)

/-- **It accepts where the check holds, and rejects elsewhere**, whatever the decision has in hand
and has computed. -/
theorem afterCheck_boolean (environment : Environment I) (naturals indices : List Nat)
    (holds : Bool) (values : List (Val I.carrier)) :
    afterCheck I environment naturals indices (.bool holds) values =
      if holds then pure (.tuple []) else exit .reject := by
  unfold afterCheck
  rw [evalStatements_cons, evalStatement_branch_boolean I _ _ _ _ _ _ _ holds rfl]
  cases holds
  · change (evalArm I environment naturals _ 0 indices _ >>= _) = exit .reject
    rw [evalArm_zero, ending, evalBody_mk, evalStatements_cons, evalStatement_exit, exit_bind,
      exit_bind]
    rfl
  · rfl

end

end Demonstrandum
