module

import Demonstrandum.Semantics.Types.Size

/-! The laws of sizes, each at a size that is not a number. -/

namespace DemonstrandumTests.Semantics.Types.Size

open Quod.Datum

/-- The widths of the folds of a proximity test, from the last round to the first. -/
def schedule : List Nat := [3, 0, 2, 1]

/-- The sum of the widths of the first rounds. -/
def widths (rounds : Size) : Size := Size.sum (Size.select schedule (.index 0)) rounds

-- The data that a sum over one more position is has the value of the sum and the entry.
example (rounds : Nat) :
    (widths ((Size.index 0).add (.literal 1))).eval [] [rounds] =
      (widths (.index 0)).eval [] [rounds] + schedule.getD rounds 0 := by
  have unfolded :
      widths ((Size.index 0).add (.literal 1)) =
        (widths (.index 0)).add (Size.select schedule (.index 0)) := by
    decide +kernel
  rw [unfolded, Size.eval_add, Size.eval_select, Size.eval_index]
  rfl

/-- What replaces the natural parameters at a use: the first is two to the use's second. -/
def atUse : Nat → Size
  | 0 => Size.two (.parameter 1)
  | position + 1 => .parameter (position + 1)

-- A size at a use, under one binder of its own, is the size at the value of what replaces.
example (variables depth round : Nat) :
    ((Size.two ((Size.parameter 0).add (.index 0))).replace atUse .index 1).eval
        [variables, depth] [round] =
      2 ^ (2 ^ depth + round) := by
  have replaced := Size.eval_replace atUse .index [variables, depth] [] [2 ^ depth, depth] []
    (fun position => by
      cases position with
      | zero => rw [atUse, Size.eval_two, Size.eval_parameter]; rfl
      | succ position => rw [atUse, Size.eval_parameter]; rfl)
    (fun position => by rw [Size.eval_index])
    [round] (Size.two ((Size.parameter 0).add (.index 0)))
  rw [List.append_nil] at replaced
  refine replaced.trans ?_
  rw [Size.eval_two, Size.eval_add, Size.eval_parameter, Size.eval_index]
  rfl

-- A size lifted past a binder, read where the binder's natural is inserted.
example (round inserted outer : Nat) :
    ((Size.two ((Size.index 0).add (.index 1))).lift 1 1).eval [] [round, inserted, outer] =
      2 ^ (round + outer) := by
  have lifted := Size.eval_lift [] 1 1 [round] [inserted] [outer] rfl rfl
    (Size.two ((Size.index 0).add (.index 1)))
  rw [show [round] ++ [inserted] ++ [outer] = [round, inserted, outer] from rfl] at lifted
  rw [lifted, Size.eval_two, Size.eval_add, Size.eval_index, Size.eval_index]
  rfl

-- A bound that is positive by its form is positive at every value.
example (depth : Nat) : 1 ≤ (Size.two (.parameter 0)).eval [depth] [] :=
  Size.one_le_of_positive [depth] [] (by decide +kernel)

-- A parameter alone is not positive by its form, and is zero at zero.
example : (Size.parameter 0).positive = false ∧ (Size.parameter 0).eval [0] [] = 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

end DemonstrandumTests.Semantics.Types.Size
