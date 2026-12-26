module

import QuodLibrary.Arithmetic.Unit
import QuodLibraryTests.Support.Primes

/-!
# The arithmetic of a field at a use

A use gives a modulus and the bytes of an element. The unit takes them where there is a residue and
the bytes hold every residue, and it takes a number that is no prime. What it declares is the same
at each. Its functions are the sum and the product modulo the number, and a residue is written in
the bytes that the use gives.
-/

namespace QuodLibraryTests.Arithmetic.Unit

open Demonstrandum Quod.Datum QuodLibrary.Arithmetic

/-- A use of the unit at arguments. -/
def use (arguments : List Nat) : UnitUse := ⟨key% "arithmetic", record.name, arguments, []⟩

/-- Whether the unit has a meaning at arguments. -/
def taken (arguments : List Nat) : Bool := (unit.meaning (use arguments) 1).isSome

-- One byte holds the residues of 256 and not those of 257.
example : taken [7, 1] = true ∧ taken [256, 1] = true ∧ taken [257, 1] = false ∧
    taken [257, 2] = true := by decide +kernel
-- No residue is there modulo zero, and no byte holds the one residue modulo one.
example : taken [0, 1] = false ∧ taken [1, 0] = true ∧ taken [2, 0] = false := by decide +kernel
-- The modulus alone, and one number more.
example : taken [7] = false ∧ taken [7, 1, 1] = false ∧ taken [] = false := by decide +kernel

/-- What the record declares at arguments. -/
def declared (arguments : List Nat) : Option UnitData :=
  record.declares key% "arithmetic" arguments 1

-- The record declares where the unit has a meaning, and the same at each modulus.
example : declared [7, 1] = some declarations ∧ declared [11, 4] = some declarations ∧
    declared [0, 1] = none ∧ declared [257, 1] = none ∧ declared [7] = none := by decide +kernel

/-! ## Modulo a number that is no prime -/

/-- The unit at the integers modulo six, in two bytes. -/
def sixes : PlacedUnit := placed (ZMod 6) (residuesIn 6 2 (by decide))

example : unit.meaning (use [6, 2]) 1 = some sixes := rfl

theorem alone : PlacedUnit.Together [sixes] := .of_found (by decide +kernel)

/-- The unit alone, as a library. -/
abbrev I : Interpretation (PlacedUnit.vocabulary [sixes]) :=
  (PlacedUnit.library alone).interpretation

/-- A residue as a value. -/
def residue (value : ZMod 6) : Val I.carrier := .primitive key% "field" value

example : I.apply key% "field.add" ⟨[], []⟩ [residue 4, residue 5] = .ok (residue 3) := rfl
example : I.apply key% "field.mul" ⟨[], []⟩ [residue 4, residue 5] = .ok (residue 2) := rfl

-- Four is written in two bytes, the low one first. Six is no residue.
example : (I.formats.write 0 key% "field" (4 : ZMod 6)).data.toList = [4, 0] := by decide +kernel
example : (I.formats.read 0 key% "field" ⟨#[5, 0, 9]⟩).map (·.2.data.toList) = some [9] ∧
    (I.formats.read 0 key% "field" ⟨#[6, 0, 9]⟩).isNone = true := by decide +kernel

end QuodLibraryTests.Arithmetic.Unit
