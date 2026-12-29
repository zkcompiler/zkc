module

public import Demonstrandum.Statement.Catalogue
public import QuodLibrary.Arithmetic.Unit
public import QuodLibrary.PrimeGroup.Datum
public import QuodLibrary.PrimeGroup.Spec
import QuodLibrary.PrimeGroup.Format

/-!
# A group of residues in the catalogue

The meaning of the unit at a use of its record (`QuodLibrary.PrimeGroup.record`). There the group is
the residues modulo the first number that the use gives whose power by the second is one
(`QuodLibrary.PrimeGroup.Element`), written in the third number of bytes. The scalars are the
integers modulo the second number, as the arithmetic of a field supplies them
(`QuodLibrary.Arithmetic.supplied`): ranked at their residues and written in the fourth number of
bytes.

No coin is drawn of the group, since the unit gives it no ranks. That key and the key of the scalars
are one whatever the key of the use, so a deployment with two uses of the unit, or with one beside a
use of the arithmetic of a field, means nothing.

**The operators of the record are those of the two types** (`operator_law`), by the operations of
the types. The operators are in no bytes, so no digest of the language, of a program, of an instance
or of a release tells this record from one with another function under one of them, and this law
refuses it.
-/

namespace QuodLibrary.PrimeGroup

open Quod.Datum Demonstrandum

@[expose] public section

/-- The group at the key of the unit's type, as the unit supplies it. -/
def supplied (modulus order width : Nat) [NeZero modulus] (fits : modulus ≤ 256 ^ width) :
    SuppliedType :=
  haveI : Nonempty (Element modulus order) := ⟨0⟩
  .ofFormat key% "group" (Element modulus order) (Element.write width) (Element.read width)
    (by exact Element.read_write fits) (by exact fun _ _ _ => Element.write_of_read) none

/-- The types of a statement over the unit, by key: the elements of the group, its scalars, and
nothing at another key. -/
def carrier (modulus order : Nat) : Carriers := fun key =>
  if key = key% "group" then Element modulus order
  else if key = key% "field" then ZMod order else Unit

/-- The meanings of the unit's functions at carriers that hold scalars with a sum and a product, and
elements with a sum and their multiples by a scalar. -/
def functionsAt {F G : Type} [Add F] [Mul F] [Add G] [SMul F G] {carrier : Carriers}
    (scalars : F = carrier key% "field") (elements : G = carrier key% "group") :
    FunctionMeanings carrier declarations.owned.functions :=
  (.total fun _ (left, right, ()) =>
      cast scalars (cast scalars.symm left + cast scalars.symm right),
    .total fun _ (left, right, ()) =>
      cast scalars (cast scalars.symm left * cast scalars.symm right),
    .total fun _ (left, right, ()) =>
      cast elements (cast elements.symm left + cast elements.symm right),
    .total fun _ (scalar, element, ()) =>
      cast elements (cast scalars.symm scalar • cast elements.symm element : G), ())

section Placed

variable (modulus order bytes scalarBytes : Nat) [NeZero modulus] [NeZero order]
  (fits : modulus ≤ 256 ^ bytes) (scalarFits : order ≤ 256 ^ scalarBytes)

/-- What the unit supplies at two numbers that are not zero, and at bytes that hold the residues of
both. -/
def placed : PlacedUnit where
  declarations := declarations
  types := [Arithmetic.supplied (ZMod order) (Arithmetic.residuesIn order scalarBytes scalarFits),
    supplied modulus order bytes fits]
  functions _ held := functionsAt (F := ZMod order) (G := Element modulus order)
    (held _ List.mem_cons_self) (held _ (List.mem_cons_of_mem _ List.mem_cons_self))
  services _ := some []

/-- The unit alone gives a library. -/
theorem alone :
    PlacedUnit.Together [] [placed modulus order bytes scalarBytes fits scalarFits] where
  distinct := by
    change ([key% "field", key% "group"] : List Key).Nodup
    decide
  checked := rfl
  whole := rfl

/-! ## The operators -/

/-- Whether operators are those of the two types. The list has the sum and the product of two
scalars, the sum of two elements and the multiple of an element by a scalar, in this order and
nothing else, and the function under each gives at all operands of these types what the operation
gives. -/
def OperatorLaw (operators : List (UnitOperator × Key)) : Prop :=
  let I := (PlacedUnit.library
    (alone modulus order bytes scalarBytes fits scalarFits)).interpretation
  let scalar (value : ZMod order) : Val I.carrier := .primitive key% "field" value
  let element (value : Element modulus order) : Val I.carrier := .primitive key% "group" value
  ∀ (x y : ZMod order) (g h : Element modulus order),
    List.Forall₂ (fun (operator, function) (written, operands, result) =>
        operator = written ∧ I.apply function ⟨[], []⟩ operands = .ok result) operators
      [(.plus, [scalar x, scalar y], scalar (x + y)),
        (.times, [scalar x, scalar y], scalar (x * y)),
        (.plus, [element g, element h], element (g + h)),
        (.times, [scalar x, element g], element (x • g))]

/-- **The operators of the record are those of the two types.** The meaning of the unit at a use is
this unit at the four numbers of the use (`meaning`). -/
theorem operator_law :
    OperatorLaw modulus order bytes scalarBytes fits scalarFits record.operators :=
  fun _ _ _ _ => .cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil)))

end Placed

/-- **The meaning of the unit** at a use: the group and its scalars at the four numbers that the use
gives. -/
def meaning (use : UnitUse) (_ : Nat) : Option PlacedUnit :=
  match use.arguments with
  | [modulus, order, bytes, scalarBytes] =>
    if takes : Takes modulus order bytes scalarBytes then
      haveI : NeZero modulus := ⟨Nat.ne_zero_of_lt takes.1⟩
      haveI : NeZero order := ⟨Nat.ne_zero_of_lt takes.2.2.1⟩
      some (placed modulus order bytes scalarBytes takes.2.1 takes.2.2.2)
    else none
  | _ => none

/-- What the unit supplies at a use is the group and its scalars at the numbers of the use. -/
theorem placed_of_meaning {capacity : Nat} {use : UnitUse} {supplied : PlacedUnit}
    (means : meaning use capacity = some supplied) :
    ∃ (modulus order bytes scalarBytes : Nat) (takes : Takes modulus order bytes scalarBytes)
      (_ : NeZero modulus) (_ : NeZero order),
      use.arguments = [modulus, order, bytes, scalarBytes] ∧
        supplied = placed modulus order bytes scalarBytes takes.2.1 takes.2.2.2 := by
  unfold meaning at means
  split at means
  · next modulus order bytes scalarBytes given =>
    split at means <;> cases means
    exact ⟨modulus, order, bytes, scalarBytes, ‹_›, _, _, given, rfl⟩
  · cases means

/-- A use of four numbers that the unit takes means the group and its scalars at them. -/
theorem meaning_of_takes {capacity : Nat} {use : UnitUse} {modulus order bytes scalarBytes : Nat}
    [NeZero modulus] [NeZero order] (given : use.arguments = [modulus, order, bytes, scalarBytes])
    (takes : Takes modulus order bytes scalarBytes) :
    meaning use capacity = some (placed modulus order bytes scalarBytes takes.2.1 takes.2.2.2) := by
  unfold meaning
  rw [given]
  exact dite_eq_left takes

/-- The unit with its meaning. It has no service, and is no commitment and no transport. -/
def unit : CatalogueUnit where
  record := record
  meaning := meaning
  lawful use capacity supplied means := by
    obtain ⟨modulus, order, bytes, scalarBytes, takes, _, _, given, rfl⟩ := placed_of_meaning means
    refine .of_functions ?_ rfl rfl (fun _ => rfl) rfl rfl
    simp only [record, given]
    exact ite_eq_left takes

end

end QuodLibrary.PrimeGroup
