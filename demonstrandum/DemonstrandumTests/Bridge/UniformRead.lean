module

import Demonstrandum.Bridge.Transport
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# A read of a fixed number of uniform bytes

The read of a natural below three hundred takes two bytes. At a slot of two bytes each value has
the chance of one value of nine bits, and at a slot of one byte no value is read: the width is
what the chance at a slot asks. Two such reads in turn take the bytes of both and give each pair
with the product of the chances.

Two reads that are no such read, one for each condition: a read that leaves no byte whatever it
was given takes no fixed number of bytes, and a read of no byte that always gives `true` gives
the two Booleans with different chances.
-/

namespace DemonstrandumTests.Bridge.UniformRead

open Demonstrandum Quod.Datum OracleSpec OracleComp

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

/-- At a slot of two bytes, each value below three hundred has the chance of one value of nine
bits. -/
example (value : Fin 300) :
    Pr{let slot ← $ᵗ (Fin 2 → Fin 256)}[
      (readBelow 300 (slotAsBytes slot)).map (·.1) = some value] = ((512 : Nat) : ENNReal)⁻¹ :=
  (readBelow_uniform I 300 (by decide)).slot_chance 2 value

/-- Control of the width: at a slot of one byte, no value below three hundred is read. -/
example (value : Fin 300) :
    Pr{let slot ← $ᵗ (Fin 1 → Fin 256)}[
      (readBelow 300 (slotAsBytes slot)).map (·.1) = some value] = 0 :=
  (readBelow_uniform I 300 (by decide)).slot_chance 1 value

/-- Two reads in turn, at a slot of the bytes of both: each pair has the product of the
chances. -/
example (pair : Fin 300 × Fin 2) :
    Pr{let slot ← $ᵗ (Fin 3 → Fin 256)}[
      (((readBelow 300 (slotAsBytes slot)).bind fun head =>
        (readBelow 2 head.2).map fun tail => ((head.1, tail.1), tail.2)).map (·.1)) =
          some pair] = ((512 : Nat) : ENNReal)⁻¹ * ((2 : Nat) : ENNReal)⁻¹ :=
  ((readBelow_uniform I 300 (by decide)).pair (readBelow_uniform I 2 (by decide))).slot_chance 3
    pair

/-- Control of the fixed number of bytes: a read that leaves no byte, whatever it was given, is
no such read at any number of bytes. -/
example : ¬ ∃ count chance,
    UniformRead (fun _ => some ((), []) : Reading Unit) count chance := by
  rintro ⟨count, chance, decode, _, length, _⟩
  have none := length [] () [] rfl
  have one := length [0] () [] rfl
  simp only [List.length_nil, List.length_cons] at none one
  omega

/-- Control of the one chance: a read of no byte that always gives `true` gives `true` always
and `false` never, so it is no such read at any chance. -/
example : ¬ ∃ count chance, UniformRead (pure true : Reading Bool) count chance := by
  rintro ⟨count, chance, decode, reads, _, chances⟩
  have decoded : ∀ slot, decode slot = some true := by
    intro slot
    have read := reads slot []
    cases found : decode slot with
    | none =>
      rw [found] at read
      cases read
    | some value =>
      rw [found] at read
      exact congrArg some (congrArg Prod.fst (Option.some.inj read)).symm
  have always := chances true
  have never := chances false
  simp only [decoded] at always never
  simp at always never
  exact one_ne_zero (always.trans never.symm)

end DemonstrandumTests.Bridge.UniformRead
