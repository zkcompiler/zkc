module

import Mathlib.Algebra.Field.Rat
import QuodSchemes.SumCheck.Author.Completeness
import QuodSchemes.SumCheck.Author.Soundness

/-!
# What the author of sum-check says of its functions

The author's modules say what a function of the text computes, and what stays true from one round to
the next. Here some of it is at numbers, and what is kept between two rounds, or two layers, does
not hold of a claim with another value. So nothing is proved there of a relation that holds of
everything.
-/

namespace QuodSchemesTests.SumCheck.Author

open Demonstrandum.Unsized Finset Polynomial QuodSchemes.SumCheck.Author QuodSchemes.SumCheckRules
open QuodLibrary.Arithmetic (nth)

variable {F : Type} [Field F]

/-! ## The message of a round -/

/-- With one column and one pair of rows the message is the low entry and the slope. -/
example (low high : F) :
    summed 1 1 (fun _ half _ => if half = 0 then low else high) 0 = low ∧
      summed 1 1 (fun _ half _ => if half = 0 then low else high) 1 = high - low := by
  simp [summed, times, stateAt, repeated]

/-- With no column it is the number of pairs: each product is one. -/
example (m : Nat) (pairs : Nat → Nat → Nat → F) :
    ofCoefficients 1 (summed 0 m pairs) = C (m : F) := by
  rw [summed_eq]
  simp

/-- Rows that are not the table's give another polynomial than the one of the round. -/
example (point : Nat → F) :
    ofCoefficients 2 (summed 1 (2 ^ (1 - 0 - 1)) fun _ _ _ => (0 : F)) ≠
      polynomialAt (range 1) (fun _ _ => (1 : F)) point 1 0 := by
  rw [summed_eq, polynomialAt, roundPolynomial]
  simp [folded]

/-! ## The layers of a tree -/

/-- What the text computes of eight inputs are the layers under them, each the products of two
values of the one before. -/
example : ∀ i ∈ range 3, ∀ j ∈ range (2 ^ (i + 1)),
    layers 3 (fun k => (3 * k + 2 : ℚ)) i j = layer (fun k => (3 * k + 2 : ℚ)) 3 (i + 1) j := by
  decide +kernel

/-! ## Claims that are false -/

/-- A claim with one more than the sum is not kept between the rounds. -/
example (d n : Nat) (table : Nat → Nat → F) {round : Nat} (point : Fin round → F) :
    ¬ Kept d n table round (point, sumAt (range d) table (nth point) n round + 1, ()) :=
  fun valid => one_ne_zero (add_eq_left.mp (show _ = _ from valid))

/-- One with one more than the value of a layer is not kept between the layers. -/
example (inputs : Nat → F) (n : Nat) {i : Nat} (place : Fin i → F) :
    ¬ OnLayer inputs n i (place, Cube.evaluate (layer inputs n i) (nth place) i + 1, ()) :=
  fun valid => one_ne_zero (add_eq_left.mp (show _ = _ from valid))

end QuodSchemesTests.SumCheck.Author
