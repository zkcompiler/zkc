module

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import QuodSchemes.SumCheck.Author.Completeness
import QuodSchemes.SumCheck.Author.Ordinary
import QuodSchemes.SumCheck.Author.Soundness

/-!
# What the author of sum-check says of its functions

The author's modules say what a function of the text computes, and what stays true from one round to
the next. Here some of it is at numbers, and so are the relations of a circuit in a reader's words.
What is kept between two rounds, or two layers, does not hold of a claim with another value. So
nothing is proved there of a relation that holds of everything.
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

/-! ## A circuit -/

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- A layer of two gates, over the residues of seven. Each reads the values at the places zero and
one: the first adds them, and the second multiplies them. -/
def circuit : Fin 1 → Fin (2 ^ 1) → ZMod 7 × (Fin 1 → ZMod 7) × (Fin 1 → ZMod 7) × Unit :=
  fun _ gate => (if gate = 0 then 0 else 1, fun _ => 0, fun _ => 1, ())

/-- Two values. -/
def two (first second : ZMod 7) : Fin (2 ^ 1) → ZMod 7 := fun place =>
  if place = 0 then first else second

/-- Of three and four the gates compute zero and five. A claim with these outputs is related, and
one with another is not. -/
example : Circuit.Related 1 1 (circuit, two 3 4, two 0 5, ()) () ∧
    ¬ Circuit.Related 1 1 (circuit, two 3 4, two 0 4, ()) () := by
  unfold Circuit.Related
  decide +kernel

/-- The extension of these outputs has the value three at the place two. A claim with this value is
related, and one with another is not. -/
example : CircuitAt.Related 1 1 (circuit, two 3 4, fun _ => 2, 3, ()) () ∧
    ¬ CircuitAt.Related 1 1 (circuit, two 3 4, fun _ => 2, 4, ()) () := by
  unfold CircuitAt.Related
  decide +kernel

/-- The kind and the places of a gate may be any elements. At the places three and six the extension
of one and four has the values three and five, and with the kind two a gate computes
`(1 - 2) * (3 + 5) + 2 * (3 * 5)`, which is one. -/
example : gateValues 1 (fun _ => (2, fun _ => 3, fun _ => 6, ())) (two 1 4) 0 = 1 := by
  decide +kernel

/-- No ordinary gate has the kind two, and none has the place three. -/
example (gate : OrdinaryGate 1) : (gate.claimed (F := ZMod 7)).1 ≠ 2 ∧
    (gate.claimed (F := ZMod 7)).2.1 ≠ fun _ => 3 := by
  obtain ⟨multiplies, left, right⟩ := gate
  revert multiplies left right
  decide +kernel

/-- The gates of the circuit are ordinary, since its kinds and places are zeros and ones. -/
example : ∃ gates : Fin 1 → Fin (2 ^ 1) → OrdinaryGate 1,
    (fun layer gate => (gates layer gate).claimed) = circuit :=
  exists_ordinary (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The two gates by the positions that they read. -/
def gates : Fin 1 → Fin (2 ^ 1) → OrdinaryGate 1 := fun _ gate => ⟨gate ≠ 0, 0, 1⟩

example : (fun layer gate => (gates layer gate).claimed) = circuit := by decide +kernel

/-- A claim on them is related with their outputs, and not with others. -/
example :
    Circuit.Related 1 1 (fun layer gate => (gates layer gate).claimed, two 3 4, two 0 5, ()) () ∧
      ¬ Circuit.Related 1 1
        (fun layer gate => (gates layer gate).claimed, two 3 4, two 0 4, ()) () := by
  simp only [Circuit.related_ordinary]
  decide +kernel

/-- At the corner of the second position it is related with the second output, and not with the
first one. -/
example :
    CircuitAt.Related 1 1
        (fun layer gate => (gates layer gate).claimed, two 3 4, corner 1, 5, ()) () ∧
      ¬ CircuitAt.Related 1 1
        (fun layer gate => (gates layer gate).claimed, two 3 4, corner 1, 0, ()) () := by
  simp only [CircuitAt.related_ordinary]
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

/-- One with one more than the weighted sum does not hold of the values of a layer of gates. -/
example (values : Nat → F) (w : Nat) (shares : Fin (2 ^ w) → F) :
    ¬ Circuits.Holds values w (shares, weighed (2 ^ w) (nth shares) values + 1, ()) :=
  fun valid => one_ne_zero (add_eq_left.mp (show _ = _ from valid))

/-- With other outputs than those of the circuit nothing is kept before the first coin. -/
example [DecidableEq F] (w n : Nat) (claim : Circuits.CircuitClaim F w n) (first : Fin 0 → F)
    (other : ¬ Circuit.Related w n claim ()) : ¬ Circuits.KeptAt w n claim 0 first :=
  fun kept => other
    ((Circuits.computes_iff w n claim ()).mp ((Circuits.keptAt_zero w n claim first).mp kept))

/-- Where a circuit has no layer the prover passes at the value of the inputs, which is five for
three and four at the place two, and not at six. -/
example : OutputAt.Passes 1 0 (fun layer => layer.elim0, two 3 4, fun _ => 2, 5, ()) () ∧
    ¬ OutputAt.Passes 1 0 (fun layer => layer.elim0, two 3 4, fun _ => 2, 6, ()) () :=
  ⟨outputAt_passes 1 0 _ (by decide +kernel), fun ⟨_, starts, _, ended⟩ =>
    absurd (ended _ _ starts) (by decide +kernel)⟩

end QuodSchemesTests.SumCheck.Author
