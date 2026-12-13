module

import Demonstrandum.Statement.GoalStatement
import Demonstrandum.Semantics.Types.Instantiate

/-! The error of a goal has a value or it has none. It has none where a part of it would be a
default: a divisor that is zero, a subtraction below zero, a natural that the scheme does not
have, an advantage of a reduction that the goal does not have. The statement of a goal asks
for the value, so a goal whose error has none is false. -/

namespace DemonstrandumTests.Statement.Errors

open Demonstrandum Quod.Datum

/-- No query of any class is allowed. -/
def none : Budget := fun _ => 0

def coins : Key := key% "coins"

/-- One over the scheme's first natural. -/
def inverse : Error := .ratio (.literal 1) (.parameter 0)

example : errorAt [8] none [] inverse = some ((1 : ENNReal) / 8) := by
  simp [errorAt, ratioTerms, inverse, NatExpr.eval?]

-- A divisor that is zero: the total evaluation of the ratio was zero, a bound that claims
-- more than was written.
example : errorAt [0] none [] inverse = Option.none := by
  simp [errorAt, ratioTerms, inverse, NatExpr.eval?]

-- A natural that the scheme does not have.
example : errorAt [] none [] inverse = Option.none := by
  simp [errorAt, ratioTerms, inverse, NatExpr.eval?]

-- A subtraction below zero in a denominator: total evaluation gives one over zero.
example : errorAt [3] none [] (.ratio (.literal 1) (.sub (.parameter 0) (.literal 5))) =
    Option.none := by
  simp [errorAt, ratioTerms, NatExpr.eval?]

-- The advantage of a reduction that the goal does not have, also inside a sum.
example : errorAt [] none [] (.advantage 0) = Option.none := by simp [errorAt]
example : errorAt [] none [] (.add (.count coins) (.advantage 0)) = Option.none := by
  simp [errorAt]
example (advantage : ENNReal) :
    errorAt [] none [advantage] (.add (.count coins) (.advantage 0)) =
      some (0 + advantage) := by
  simp [errorAt, none]

-- Strict evaluation is the total one where it has a value, here at a variable.
example (size : Nat) (positive : (NatExpr.div (.literal 1) (.parameter 0)).eval? [size] [] ≠ Option.none) :
    ∃ value, (NatExpr.div (.literal 1) (.parameter 0)).eval? [size] [] = some value ∧
      (NatExpr.div (.literal 1) (.parameter 0)).eval [size] [] = value := by
  obtain ⟨value, strict⟩ := Option.ne_none_iff_exists'.mp positive
  exact ⟨value, strict, NatExpr.eval_of_eval? _ _ _ value strict⟩

end DemonstrandumTests.Statement.Errors
