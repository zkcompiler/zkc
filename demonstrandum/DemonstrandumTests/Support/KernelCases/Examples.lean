module

import DemonstrandumTests.Support.KernelCases

/-!
What `kernel_cases` and `kernel_decides` prove, at small computations, and what they refuse.
-/

namespace DemonstrandumTests.KernelCases

/-! ## Where one value decides how both sides go on -/

/-- What a function that is not known gives, or that it gives nothing. -/
example (next : Nat → Option Nat) :
    (next 2 >>= fun value => some (value + 1)) =
      match next (1 + 1) with
      | some value => some (value + 1)
      | none => none := by
  kernel_cases

/-- A test is met twice, and what is known of it after the first time is used at the second. -/
example (test : Nat → Bool) (one other : Nat) :
    (if test 0 then (one, if test 0 then other else one) else (other, one)) =
      (bif test 0 then one else other, bif test 0 then other else one) := by
  kernel_cases

/-- Two functions are compared at a variable. -/
example : (fun value : Bool => !(!value)) = id := by
  kernel_cases

/-- What a proof about the value gives. -/
example (test : Bool) (value : test = true → Nat) :
    (if holds : test = true then value holds else 0) =
      match test, value with
      | true, value => value rfl
      | false, _ => 0 := by
  kernel_cases

/-- Two sides that differ in one of the cases are refused. -/
example : True := by
  fail_if_success
    have (test : Bool) : (if test then 1 else 2) = 1 := by kernel_cases
  fail_if_success
    have (next : Nat → Option Nat) : next 2 = next 3 := by kernel_cases
  trivial

/-! ## What is decided whatever the variables are -/

example (first second : Nat) : [first, second].length ∈ [1, 2] := by
  kernel_decides

/-- What depends on a variable is refused, true or not. -/
example : True := by
  fail_if_success
    have (value : Nat) : value ≤ value + value := by kernel_decides
  trivial

end DemonstrandumTests.KernelCases
