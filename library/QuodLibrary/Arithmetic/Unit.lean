module

public import Demonstrandum.Statement.Catalogue
public import QuodLibrary.Arithmetic.Spec.Residues
import QuodLibrary.Arithmetic.Format

/-!
# The arithmetic of a field in the catalogue

The meaning of the arithmetic unit at a use of its record (`QuodLibrary.Arithmetic.record`). There
the field is the integers modulo the number that the use gives, ranked at their residues and written
in the bytes that the use gives.

**The modulus is not asked to be a prime.** The unit gives a sum, a product and an equality, which
the integers modulo any number have, and no function that a field alone has. Whether the modulus is
a prime is a fact about a number that is written in the deployment: a theorem that needs a field
proves it of the modulus that it names, or takes it as a premise.

The unit is given at any carriers that hold the integers at the key of the field (`unitAt`), so it
stands beside units that supply other types. Alone, its type gives the carriers, the equality, the
ranks and the formats of the unit's specification (`carriers_supplied` and the laws after it).

**The operators of the record are those of the type** (`operator_law`): at every two values the
function under `+` gives their sum and the function under `*` their product, by the operations of
the type. The operators are in no bytes, so no digest of the language, of a program, of an instance
or of a release tells this record from one with another function under one of them, and this law
refuses it.
-/

namespace QuodLibrary.Arithmetic

open Quod.Datum Demonstrandum

@[expose] public section

/-- A presented type at the key of the unit's field, as the unit supplies it. -/
def supplied (F : Type) [Nonempty F] [DecidableEq F] (presented : Presented F) : SuppliedType where
  key := key% "field"
  carrier := F
  inhabited := inferInstance
  equal := inferInstance
  write _ value := ⟨(presented.write value).toArray⟩
  read _ bytes := (presented.read bytes.data.toList).map fun (value, after) =>
    (value, ⟨after.toArray⟩)
  readsBack _ value after := by simp [ByteArray.data_append, presented.read_write]
  canonical _ bytes value after reads := by
    obtain ⟨⟨found, left⟩, front, same⟩ := Option.map_eq_some_iff.mp reads
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    apply ByteArray.ext
    simpa [← Array.toList_inj, ByteArray.data_append] using presented.write_of_read front
  ranked := some presented.ranked

/-! ## The unit alone -/

section Alone

variable (F : Type) [Field F] [DecidableEq F] (presented : Presented F)

theorem carriers_supplied : SuppliedType.carriers [supplied F presented] = carrier F := rfl

theorem equals_supplied : SuppliedType.equals [supplied F presented] = equal F := rfl

theorem ranks_supplied : SuppliedType.ranks [supplied F presented] = ranks F presented := by
  funext key
  by_cases here : key = key% "field"
  · subst here
    rfl
  · refine (dite_eq_right here).trans ?_
    refine Eq.trans ?_ (dite_eq_right here).symm
    rfl

theorem formats_supplied : SuppliedType.formats [supplied F presented] = formats F presented := by
  refine congrArg (Formats.mk (SuppliedType.formats [supplied F presented]).write) ?_
  funext profile key bytes
  by_cases here : key = key% "field"
  · subst here
    exact Option.map_map ..
  · refine (dite_eq_right here).trans ?_
    refine Eq.trans ?_ (dite_eq_right here).symm
    rfl

end Alone

/-! ## The unit in a deployment -/

/-- The unit at carriers that hold a type with a sum and a product at the key of the field. -/
def unitAt {F : Type} [Add F] [Mul F] {carrier : Carriers} (held : F = carrier key% "field") :
    UnitSpec carrier where
  declarations := declarations
  functions :=
    (.total fun _ (left, right, ()) => cast held (cast held.symm left + cast held.symm right),
      .total fun _ (left, right, ()) => cast held (cast held.symm left * cast held.symm right), ())

/-- What the unit supplies over a presented type with a sum and a product. -/
def placed (F : Type) [Nonempty F] [DecidableEq F] [Add F] [Mul F] (presented : Presented F) :
    PlacedUnit where
  declarations := declarations
  types := [supplied F presented]
  spec _ held := unitAt (F := F) (held _ List.mem_cons_self)
  services _ := some []

/-! ## The operators -/

section Operators

variable (F : Type) [Nonempty F] [DecidableEq F] [Add F] [Mul F] (presented : Presented F)

/-- The unit alone gives a library. -/
theorem alone : PlacedUnit.Together [placed F presented] where
  distinct := List.nodup_singleton _
  checked := rfl
  whole := rfl

/-- Whether operators are the sum and the product of the type: the list has `+` and `*`, in this
order and nothing else, and at every two values the function under each gives what the operation of
the type gives. -/
def OperatorLaw (operators : List (UnitOperator × Key)) : Prop :=
  let I := (PlacedUnit.library (alone F presented)).interpretation
  let value (element : F) : Val I.carrier := .primitive key% "field" element
  ∀ left right : F,
    (operators.map fun (operator, function) =>
      (operator, I.apply function ⟨[], []⟩ [value left, value right])) =
    [(.plus, .ok (value (left + right))), (.times, .ok (value (left * right)))]

/-- **The operators of the record are the sum and the product of the type.** The meaning of the unit
at a use is this unit over the integers modulo a number (`meaning`). -/
theorem operator_law : OperatorLaw F presented record.operators := fun _ _ => rfl

end Operators

/-- **The meaning of the unit** at a use: over the integers modulo the number that the use gives,
each in the bytes that it gives. -/
def meaning (use : UnitUse) (_ : Nat) : Option PlacedUnit :=
  match use.arguments with
  | [modulus, bytes] =>
    if takes : Takes modulus bytes then
      haveI : NeZero modulus := ⟨Nat.pos_iff_ne_zero.mp takes.1⟩
      some (placed (ZMod modulus) (residuesIn modulus bytes takes.2))
    else none
  | _ => none

/-- What the arithmetic supplies at a use is the integers modulo the number that the use gives. -/
theorem placed_of_meaning {capacity : Nat} {use : UnitUse} {supplied : PlacedUnit}
    (means : meaning use capacity = some supplied) :
    ∃ (modulus bytes : Nat) (takes : Takes modulus bytes) (_ : NeZero modulus),
      use.arguments = [modulus, bytes] ∧
        supplied = placed (ZMod modulus) (residuesIn modulus bytes takes.2) := by
  unfold meaning at means
  split at means
  · next modulus bytes given =>
    split at means <;> cases means
    exact ⟨modulus, bytes, ‹_›, _, given, rfl⟩
  · cases means

/-- The unit with its meaning. It has no service, and is no commitment and no transport. -/
def unit : CatalogueUnit where
  record := record
  meaning := meaning
  lawful use capacity supplied means := by
    obtain ⟨modulus, bytes, takes, _, given, rfl⟩ := placed_of_meaning means
    exact {
      declared := by
        simp only [record, given]
        exact ite_eq_left takes
      counted := by rintro _ _ _ ⟨⟩; rfl
      provided := by rintro _ _ _ - _ ⟨⟩
      apart := by rintro _ _ _ ⟨⟩ _ ⟨⟩ }

end

end QuodLibrary.Arithmetic
