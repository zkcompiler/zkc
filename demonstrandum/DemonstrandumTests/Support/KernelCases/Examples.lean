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

/-! ## Calls of functions that do the same -/

section Calls

open Demonstrandum Quod.Datum

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}
  {process : List Nat → Unit → Process I (Val I.carrier)}
  {one other : List Nat → List (Val I.carrier) → Process I (Val I.carrier)}

/-- One function gives the value that a process gives, and another one gives it in a tuple. They are
called at the same two numbers, one after the other. -/
example (alike : Alike 1 (fun _ => []) process one (fun _ value => value)
      other (fun _ value => Val.tuple [value])) (number : Nat) :
    (do
      let first ← one [number + 1] []
      let second ← one [number] []
      return Val.tuple [Val.tuple [first], Val.tuple [second]]) =
    (do
      let first ← other [1 + number] []
      let second ← other [number] []
      return Val.tuple [first, second]) := by
  kernel_cases

/-- Refused are two calls at different numbers, a use of what one of the functions gives as what the
other one gives, and a call of a function of which nothing is given. -/
example : True := by
  fail_if_success
    have (alike : Alike 1 (fun _ => []) process one (fun _ value => value)
        other (fun _ value => Val.tuple [value])) (number : Nat) :
        (do return Val.tuple [← one [number + 1] []]) = other [number] [] := by kernel_cases
  fail_if_success
    have (alike : Alike 1 (fun _ => []) process one (fun _ value => value)
        other (fun _ value => Val.tuple [value])) (number : Nat) :
        one [number] [] = other [number] [] := by kernel_cases
  fail_if_success
    have (number : Nat) : (do return Val.tuple [← one [number] []]) = other [number] [] := by
      kernel_cases
  trivial

end Calls

/-! ## What is decided whatever the variables are -/

example (first second : Nat) : [first, second].length ∈ [1, 2] := by
  kernel_decides

/-- What depends on a variable is refused, true or not. -/
example : True := by
  fail_if_success
    have (value : Nat) : value ≤ value + value := by kernel_decides
  trivial

end DemonstrandumTests.KernelCases
