module

public import QuodLibrary.Arithmetic.Unit
public import QuodLibrary.Arithmetic.Version2.Datum

/-!
# The second version of the arithmetic in the catalogue

The meaning of the unit at a use of its record (`QuodLibrary.Arithmetic.Version2.record`). There the
field is that of the first version at the same two numbers (`QuodLibrary.Arithmetic.supplied`): the
integers modulo the first, ranked at their residues and written in the bytes that the second says.

**The modulus is not asked to be a prime.** The unit gives a sum, a difference, a product, an
equality and the element that a natural is, which the integers modulo any number have. It has no
inverse. A theorem that needs a field proves that the modulus which it names is a prime, or takes it
as a premise.

**The operators of the record are those of the ring** (`operator_law`): at every two values the
function under `+` gives their sum, the function under `-` the first less the second, and the
function under `*` their product, by the operations of the type. The operators are in no bytes, so
no digest of the language, of a program, of an instance or of a release tells this record from one
with another function under one of them, and this law refuses it.

**The function `field.of` gives the element that a natural is in the ring** (`of_law`), which modulo
a number is its remainder.
-/

namespace QuodLibrary.Arithmetic.Version2

open Quod.Datum Demonstrandum

@[expose] public section

/-- The meanings of the unit's functions at carriers that hold a ring at the key of the field. -/
def functionsAt {F : Type} [Ring F] {carrier : Carriers} (held : F = carrier key% "field") :
    FunctionMeanings carrier declarations.owned.functions :=
  (.total fun _ (natural, ()) => cast held ((show Nat from natural) : F),
    .total fun _ (left, right, ()) => cast held (cast held.symm left + cast held.symm right),
    .total fun _ (left, right, ()) => cast held (cast held.symm left * cast held.symm right),
    .total fun _ (left, right, ()) => cast held (cast held.symm left - cast held.symm right), ())

/-- What the unit supplies over a presented ring. -/
def placed (F : Type) [Ring F] [DecidableEq F] (presented : Presented F) : PlacedUnit where
  declarations := declarations
  types := [supplied F presented]
  functions _ held := functionsAt (F := F) (held _ List.mem_cons_self)
  services _ := some []

/-! ## The functions by the names that a text has for them -/

section Laws

variable (F : Type) [Ring F] [DecidableEq F] (presented : Presented F)

/-- The unit alone gives a library. -/
theorem alone : PlacedUnit.Together [] [placed F presented] where
  distinct := List.nodup_singleton _
  checked := rfl
  whole := rfl

/-- Whether operators are the sum, the difference and the product of the ring: the list has `+`, `-`
and `*`, in this order and nothing else, and at every two values the function under each gives what
the operation of the ring gives. -/
def OperatorLaw (operators : List (UnitOperator × Key)) : Prop :=
  let I := (PlacedUnit.library (alone F presented)).interpretation
  let value (element : F) : Val I.carrier := .primitive key% "field" element
  ∀ left right : F,
    (operators.map fun (operator, function) =>
      (operator, I.apply function ⟨[], []⟩ [value left, value right])) =
    [(.plus, .ok (value (left + right))), (.minus, .ok (value (left - right))),
      (.times, .ok (value (left * right)))]

/-- **The operators of the record are the sum, the difference and the product of the ring.** The
meaning of the unit at a use is this unit over the integers modulo a number (`meaning`). -/
theorem operator_law : OperatorLaw F presented record.operators := fun _ _ => rfl

/-- **The element of a natural** is the one that the natural is in the ring: `field.of` gives zero
at zero, and at each next natural one more. -/
theorem of_law (natural : Nat) :
    (PlacedUnit.library (alone F presented)).interpretation.apply key% "field.of" ⟨[], []⟩
      [.nat natural] = .ok (.primitive key% "field" (natural : F)) := rfl

end Laws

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

/-- What the unit supplies at a use is the integers modulo the number that the use gives. -/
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
    refine .of_functions ?_ rfl rfl (fun _ => rfl) rfl rfl
    simp only [record, given]
    exact ite_eq_left takes

end

end QuodLibrary.Arithmetic.Version2
