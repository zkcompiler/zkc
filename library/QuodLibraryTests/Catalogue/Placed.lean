module

import QuodLibrary.Catalogue.Placed

/-!
# What a use places at the catalogue

The transport of the line, the arithmetic at each of its versions and the group, each at numbers
that its unit takes, and two of them together. Each premise of the theorems has its control: at a
use of another unit, at another list of numbers, and at numbers that the unit does not take, the
catalogue does not place what the theorem says.
-/

namespace QuodLibraryTests.Catalogue.Placed

open Demonstrandum Quod.Datum QuodLibrary

/-- A use of a unit of the catalogue at numbers. -/
def use (unit : UnitName) (arguments : List Nat) : UnitUse := ⟨key% "unit", unit, arguments, []⟩

/-- Whether the catalogue places something at a use, at blocks of three coins. -/
def placed (unit : UnitName) (arguments : List Nat) : Bool :=
  (catalogue.place 3 (use unit arguments)).isSome

/-! ## The transport of the line -/

example : catalogue.place 3 (use Transport.record.name [32]) =
    some (Transport.placed 32 3 key% "unit") :=
  place_line rfl rfl (by decide)

-- At a slot of no byte, at no number and at two.
example : [[0], [], [32, 32]].map (placed Transport.record.name) = List.replicate 3 false := by
  decide +kernel

/-! ## The arithmetic -/

instance : NeZero 251 := ⟨by decide⟩

example : catalogue.place 3 (use Arithmetic.record.name [251, 1]) =
    some (Arithmetic.placed (ZMod 251) (Arithmetic.residuesIn 251 1 (by decide))) :=
  place_arithmetic rfl rfl (by decide)

-- At a modulus that is zero, at bytes that do not hold the residues, and at one number.
example : [[0, 1], [257, 1], [251]].map (placed Arithmetic.record.name) =
    List.replicate 3 false := by decide +kernel

/-! ## The second version of the arithmetic -/

example : catalogue.place 3 (use Arithmetic.Version2.record.name [251, 1]) =
    some (Arithmetic.Version2.placed (ZMod 251) (Arithmetic.residuesIn 251 1 (by decide))) :=
  place_arithmetic_version2 rfl rfl (by decide)

example : [[0, 1], [257, 1], [251]].map (placed Arithmetic.Version2.record.name) =
    List.replicate 3 false := by decide +kernel

/-- What a use of a unit at the residues modulo 251 supplies, by the name that it declares. -/
def suppliedAt (unit : UnitName) : Option UnitName :=
  (catalogue.place 3 (use unit [251, 1])).map (·.declarations.name)

-- Each version is placed under its own number, and a number that no version has places nothing.
example : [1, 2, 3].map (suppliedAt ⟨key% "arithmetic", ·⟩) =
    [some Arithmetic.record.name, some Arithmetic.Version2.record.name, none] := by decide +kernel

/-! ## The group -/

instance : NeZero 23 := ⟨by decide⟩

instance : NeZero 11 := ⟨by decide⟩

/-- The use of the group of the squares modulo 23. -/
def squares : UnitUse := use PrimeGroup.record.name [23, 11, 1, 1]

theorem squares_placed : catalogue.place 3 squares =
    some (PrimeGroup.placed 23 11 1 1 (by decide) (by decide)) :=
  place_group rfl rfl (by decide)

-- At a modulus below two, at an order that is zero, at bytes that do not hold an element or a
-- scalar, and at three numbers.
example : [[1, 11, 1, 1], [23, 0, 1, 1], [257, 11, 1, 1], [23, 257, 1, 1], [23, 11, 1]].map
    (placed PrimeGroup.record.name) = List.replicate 5 false := by decide +kernel

/-! ## The unit that a use names -/

-- The numbers of each are not those of another unit.
example : placed Transport.record.name [251, 1] = false ∧
    placed Arithmetic.record.name [23, 11, 1, 1] = false ∧
    placed PrimeGroup.record.name [32] = false := by decide +kernel
-- The catalogue places nothing at another version of the line, or at a name that it does not have.
example : placed ⟨Transport.record.name.key, Transport.record.name.version + 1⟩ [32] = false ∧
    placed ⟨key% "unknown", 1⟩ [32] = false := by decide +kernel

/-! ## Two uses together -/

example : [use Transport.record.name [32], squares].mapM (catalogue.place 3) =
    some [Transport.placed 32 3 key% "unit",
      PrimeGroup.placed 23 11 1 1 (by decide) (by decide)] :=
  List.mapM_eq_some_iff_forall₂.mpr
    (.cons (place_line rfl rfl (by decide)) (.cons squares_placed .nil))

-- Where one of them places nothing, the two place nothing.
example : ([use Transport.record.name [0], squares].mapM (catalogue.place 3)).isSome = false := by
  decide +kernel

end QuodLibraryTests.Catalogue.Placed
