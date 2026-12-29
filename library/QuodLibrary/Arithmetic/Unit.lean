module

public import Demonstrandum.Statement.Catalogue
public import QuodLibrary.Arithmetic.Spec.Inverses
public import QuodLibrary.Arithmetic.Spec.Residues
import QuodLibrary.Arithmetic.Format

/-!
# The arithmetic of a field in the catalogue

The meaning of the arithmetic unit at a use of its record (`QuodLibrary.Arithmetic.record`). There
the field is the integers modulo the number that the use gives, ranked at their residues and written
in the bytes that the use gives.

**The modulus is not asked to be a prime.** The integers modulo any number are a ring, which has a
sum, a difference, a product, an equality, the element that a natural is, and the inverses of the
elements that have one. Whether the modulus is a prime, so that each element but zero has an
inverse, is a fact about a number that is written in the deployment: a theorem that needs a field
proves it of the modulus that it names, or takes it as a premise.

The functions are those of the unit's specification (`functionsAt`), at any carriers that hold the
integers at the key of the field, so the unit stands beside units that supply other types. That key
is one whatever the key of the use, so a deployment with two uses of the unit means nothing. Alone,
its type gives the carriers, the equality, the ranks and the formats of the unit's specification
(`carriers_supplied` and the laws after it).

**The operators of the record are those of the ring** (`operator_law`): at every two values the
function under `+` gives their sum, the function under `-` the first less the second, and the
function under `*` their product, by the operations of the type. The operators are in no bytes, so
no digest of the language, of a program, of an instance or of a release tells this record from one
with another function under one of them, and this law refuses it.

**The other two functions are those of the ring too.** `field.of` gives the element that a natural
is (`of_law`). Modulo a number the rank of that element, which its bytes say, is the remainder of
the natural (`remainder_law`). `field.inv` gives the inverse of an element that has one, and zero of
an element that has none (`inv_law`). In a field that is the inverse of the field (`inv_law_field`).
-/

namespace QuodLibrary.Arithmetic

open Quod.Datum Demonstrandum

@[expose] public section

/-- A presented type at the key of the unit's field, as the unit supplies it. -/
def supplied (F : Type) [Nonempty F] [DecidableEq F] (presented : Presented F) : SuppliedType :=
  .ofLists key% "field" F presented.write presented.read (by exact presented.read_write)
    (by exact fun _ _ _ => presented.write_of_read) (some presented.ranked)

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

/-- What the unit supplies over a presented ring, with the inverses of the ring. -/
def placed (F : Type) [Ring F] [DecidableEq F] (inverses : Inverses F) (presented : Presented F) :
    PlacedUnit where
  declarations := declarations
  types := [supplied F presented]
  functions _ held := functionsAt inverses (held _ List.mem_cons_self)
  services _ := some []

/-! ## The functions by the names that a text has for them -/

section Laws

variable (F : Type) [Ring F] [DecidableEq F] (inverses : Inverses F) (presented : Presented F)

/-- The unit alone gives a library. -/
theorem alone : PlacedUnit.Together [] [placed F inverses presented] where
  distinct := List.nodup_singleton _
  checked := rfl
  whole := rfl

/-- What the unit alone means. -/
abbrev interpretation : Interpretation (PlacedUnit.vocabulary [] [placed F inverses presented]) :=
  (PlacedUnit.library (alone F inverses presented)).interpretation

/-- An element of the ring as a value there. -/
abbrev element (value : F) : Val (interpretation F inverses presented).carrier :=
  .primitive key% "field" value

/-- Whether operators are the sum, the difference and the product of the ring: the list has `+`, `-`
and `*`, in this order and nothing else, and at every two values the function under each gives what
the operation of the ring gives. -/
def OperatorLaw (operators : List (UnitOperator × Key)) : Prop :=
  let value := element F inverses presented
  ∀ left right : F,
    (operators.map fun (operator, function) => (operator,
      (interpretation F inverses presented).apply function ⟨[], []⟩ [value left, value right])) =
    [(.plus, .ok (value (left + right))), (.minus, .ok (value (left - right))),
      (.times, .ok (value (left * right)))]

/-- **The operators of the record are the sum, the difference and the product of the ring.** The
meaning of the unit at a use is this unit over the integers modulo a number (`meaning`). -/
theorem operator_law : OperatorLaw F inverses presented record.operators := fun _ _ => rfl

/-- **The element of a natural** is the one that the natural is in the ring: `field.of` gives zero
at zero, and at each next natural one more. -/
theorem of_law (natural : Nat) :
    (interpretation F inverses presented).apply key% "field.of" ⟨[], []⟩ [.nat natural] =
      .ok (element F inverses presented natural) := rfl

/-- Whether the ranks of the integers modulo a number are their remainders: the element that a
natural is has the remainder of the natural as its rank. -/
def RemainderLaw (modulus : Nat) (ranked : Ranked (ZMod modulus)) : Prop :=
  ∀ natural : Nat, (ranked.rank natural).val = natural % modulus

omit [DecidableEq F] in
/-- **Modulo a number `field.of` gives the remainder**: the element that it gives (`of_law`) has the
remainder as its rank, and an element is written as its rank. -/
theorem remainder_law (modulus : Nat) [NeZero modulus] :
    RemainderLaw modulus (residues modulus) := fun natural => by
  obtain ⟨last, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne modulus)
  exact ZMod.val_natCast (last + 1) natural

/-- **The inverse of an element** is its inverse in the ring where it has one, and zero where it has
none, which is what `Ring.inverse` says. -/
theorem inv_law (value : F) :
    (interpretation F inverses presented).apply key% "field.inv" ⟨[], []⟩
        [element F inverses presented value] =
      .ok (element F inverses presented (Ring.inverse value)) :=
  congrArg (fun found => Except.ok (element F inverses presented found)) (inverses.inverse_eq value)

end Laws

/-- **In a field `field.inv` gives the inverse of the field**, where that of zero is zero. So it is
modulo a prime. -/
theorem inv_law_field (F : Type) [Field F] [DecidableEq F] (inverses : Inverses F)
    (presented : Presented F) (value : F) :
    (interpretation F inverses presented).apply key% "field.inv" ⟨[], []⟩
        [element F inverses presented value] = .ok (element F inverses presented value⁻¹) :=
  (inv_law F inverses presented value).trans (by rw [Ring.inverse_eq_inv])

/-- **The meaning of the unit** at a use: over the integers modulo the number that the use gives,
each in the bytes that it gives. -/
def meaning (use : UnitUse) (_ : Nat) : Option PlacedUnit :=
  match use.arguments with
  | [modulus, bytes] =>
    if takes : Takes modulus bytes then
      haveI : NeZero modulus := ⟨Nat.pos_iff_ne_zero.mp takes.1⟩
      some (placed (ZMod modulus) (inverses modulus) (residuesIn modulus bytes takes.2))
    else none
  | _ => none

/-- What the arithmetic supplies at a use is the integers modulo the number that the use gives. -/
theorem placed_of_meaning {capacity : Nat} {use : UnitUse} {supplied : PlacedUnit}
    (means : meaning use capacity = some supplied) :
    ∃ (modulus bytes : Nat) (takes : Takes modulus bytes) (_ : NeZero modulus),
      use.arguments = [modulus, bytes] ∧
        supplied =
          placed (ZMod modulus) (inverses modulus) (residuesIn modulus bytes takes.2) := by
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

end QuodLibrary.Arithmetic
