module

public import Mathlib.Data.ZMod.Basic
public import QuodLibrary.Catalogue.Placed

/-!
# A unit of the catalogue at numbers

A deployment uses a unit of the catalogue at numbers, and the unit places its types and functions
there. `UnitAt` is a unit that counts no class of queries at numbers: what it asks of them, what it
places, the type of Lean that a published statement takes each of its primitive types for
(`UnitAt.carrier`), and how many values one of them has (`UnitAt.coin`), of which a bound for a coin
of that type is a share. So what is said of a record over one such unit is said once for all.

The arithmetic of the residues of a modulus is one (`Arithmetic.unitAt`), and a group of residues
with its scalars is another (`PrimeGroup.unitAt`).
-/

namespace QuodLibrary

open Demonstrandum Quod.Datum

@[expose] public section

/-- **A unit of the catalogue at numbers**, which counts no class of queries. -/
structure UnitAt where
  /-- The name of the unit. -/
  name : UnitName
  /-- The numbers that a use gives. -/
  arguments : List Nat
  /-- What the unit asks of the numbers. -/
  Takes : Prop
  [decided : Decidable Takes]
  /-- What it places there. -/
  placed : Takes → PlacedUnit
  places : ∀ (takes : Takes) {capacity : Nat} {use : UnitUse}, use.unit = name →
    use.arguments = arguments → catalogue.place capacity use = some (placed takes)
  silent : (catalogue.find? (·.record.name = name)).all (·.record.classes.isEmpty) = true
  /-- The types of a statement over the unit, by key. -/
  carrier : Carriers
  /-- They are the types that the unit places. -/
  carried : ∀ takes, SuppliedType.carriers (placed takes).types = carrier
  /-- The type whose values are counted. A bound for one coin of it is a share of them. -/
  coin : Key
  /-- The number of its values. -/
  values : Nat
  counted : Nat.card (carrier coin) = values
  positive : values ≠ 0

attribute [instance] UnitAt.decided

/-- The arithmetic of the residues of a modulus, each in some bytes. -/
noncomputable def Arithmetic.unitAt (modulus bytes : Nat) [NeZero modulus] : UnitAt where
  name := record.name
  arguments := [modulus, bytes]
  Takes := Takes modulus bytes
  placed takes := placed (ZMod modulus) (inverses modulus) (residuesIn modulus bytes takes.2)
  places takes _ _ named given := place_arithmetic named given takes
  silent := rfl
  carrier := carrier (ZMod modulus)
  carried _ := rfl
  coin := key% "field"
  values := modulus
  counted := Nat.card_zmod modulus
  positive := NeZero.ne modulus

/-- The residues of a modulus whose power by an order is one, with the residues of the order as
their scalars, each in some bytes. -/
noncomputable def PrimeGroup.unitAt (modulus order bytes scalarBytes : Nat) [NeZero modulus]
    [NeZero order] : UnitAt where
  name := record.name
  arguments := [modulus, order, bytes, scalarBytes]
  Takes := Takes modulus order bytes scalarBytes
  placed takes := placed modulus order bytes scalarBytes takes.2.1 takes.2.2.2
  places takes _ _ named given := place_group named given takes
  silent := rfl
  carrier := carrier modulus order
  carried _ := by
    funext key
    change (if key = key% "field" then ZMod order else if key = key% "group" then
      Element modulus order else Unit) = if key = key% "group" then Element modulus order
        else if key = key% "field" then ZMod order else Unit
    by_cases scalar : key = key% "field"
    · subst scalar
      rfl
    · rw [ite_eq_right scalar, ite_eq_right scalar]
  coin := key% "field"
  values := order
  counted := Nat.card_zmod order
  positive := NeZero.ne order

end

end QuodLibrary
