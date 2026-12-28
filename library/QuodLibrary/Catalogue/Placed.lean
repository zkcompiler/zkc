module

public import QuodLibrary.Catalogue

/-!
# What a use places at the catalogue of the library

A use of a deployment names a unit and gives it arguments. Where the unit takes them, the catalogue
of the library places what the unit supplies there: the transport of the line at a slot
(`place_line`), the arithmetic of the residues of a modulus in each of its versions
(`place_arithmetic`, `place_arithmetic_version2`), and a group of residues with its scalars
(`place_group`). What the uses of a deployment place together is what each of them places
(`List.mapM_eq_some_iff_forall₂`).
-/

namespace QuodLibrary

open Demonstrandum Quod.Datum

public section

variable {capacity : Nat} {use : UnitUse}

/-- A use of the transport of the line at a slot of some bytes places it. -/
theorem place_line {width : Nat} (named : use.unit = Transport.record.name)
    (given : use.arguments = [width]) (positive : width ≠ 0) :
    catalogue.place capacity use = some (Transport.placed width capacity use.key) := by
  rw [Catalogue.place, named, show catalogue.find? (·.record.name = Transport.record.name) =
    some Transport.unit from rfl]
  exact Transport.meaning_of_width given positive

/-- A use of the arithmetic at a modulus and a number of bytes that it takes places the arithmetic
of the residues. -/
theorem place_arithmetic {modulus bytes : Nat} [NeZero modulus]
    (named : use.unit = Arithmetic.record.name) (given : use.arguments = [modulus, bytes])
    (takes : Arithmetic.Takes modulus bytes) :
    catalogue.place capacity use = some (Arithmetic.placed (ZMod modulus)
      (Arithmetic.residuesIn modulus bytes takes.2)) := by
  rw [Catalogue.place, named, show catalogue.find? (·.record.name = Arithmetic.record.name) =
    some Arithmetic.unit from rfl]
  change Arithmetic.meaning use capacity = _
  unfold Arithmetic.meaning
  rw [given]
  exact dite_eq_left takes

/-- A use of the second version of the arithmetic at a modulus and a number of bytes that it takes
places that version over the residues. -/
theorem place_arithmetic_version2 {modulus bytes : Nat} [NeZero modulus]
    (named : use.unit = Arithmetic.Version2.record.name) (given : use.arguments = [modulus, bytes])
    (takes : Arithmetic.Takes modulus bytes) :
    catalogue.place capacity use = some (Arithmetic.Version2.placed (ZMod modulus)
      (Arithmetic.residuesIn modulus bytes takes.2)) := by
  rw [Catalogue.place, named,
    show catalogue.find? (·.record.name = Arithmetic.Version2.record.name) =
      some Arithmetic.Version2.unit from rfl]
  change Arithmetic.Version2.meaning use capacity = _
  unfold Arithmetic.Version2.meaning
  rw [given]
  exact dite_eq_left takes

/-- A use of the group at four numbers that it takes places the group and its scalars. -/
theorem place_group {modulus order bytes scalarBytes : Nat} [NeZero modulus] [NeZero order]
    (named : use.unit = PrimeGroup.record.name)
    (given : use.arguments = [modulus, order, bytes, scalarBytes])
    (takes : PrimeGroup.Takes modulus order bytes scalarBytes) :
    catalogue.place capacity use =
      some (PrimeGroup.placed modulus order bytes scalarBytes takes.2.1 takes.2.2.2) := by
  rw [Catalogue.place, named, show catalogue.find? (·.record.name = PrimeGroup.record.name) =
    some PrimeGroup.unit from rfl]
  exact PrimeGroup.meaning_of_takes (capacity := capacity) given takes

end

end QuodLibrary
