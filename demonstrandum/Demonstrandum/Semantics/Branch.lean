module

import Demonstrandum.Semantics.Steps
public import Demonstrandum.Semantics.Spec.Eval

/-!
# A branch on a value that is not known

The meaning of code is computed where its values are known. A branch on a Boolean that code
computed from what an operation answered is not: the interpreter's case split on it stands
open, and no computation closes it. This law takes the split out: the branch is the arm of
the Boolean, whatever the Boolean is. A proof about such code computes the meaning up to the
branch, uses the law, and goes on by the two cases.
-/

namespace Demonstrandum

open Quod.Datum

public section

/-- A branch on a Boolean value takes the arm of the value: the first arm at false, the
second at true. -/
theorem evalStatement_branch_boolean {vocabulary : Vocabulary} (I : Interpretation vocabulary)
    (environment : Environment I) (naturals : List Nat) (type : Ty) (subject : Nat)
    (arms : List Body) (indices : List Nat) (values : List (Val I.carrier)) (chosen : Bool)
    (found : values[subject]? = some (.bool chosen)) :
    evalStatement I environment naturals (.branch type .boolean subject arms) indices values =
      evalArm I environment naturals arms (if chosen then 1 else 0) indices values := by
  rw [evalStatement_branch, found]
  cases chosen <;> rfl

end

end Demonstrandum
