module

import Demonstrandum.Statement.Ownership
import QuodLibrary.Arithmetic.Unit
import QuodLibrary.Group.Datum
import QuodLibrary.PrimeGroup.Datum
import QuodLibrary.Transport.Datum
import QuodLibraryTests.Support.Primes

/-!
# The arithmetic of a field at a use

A use gives a modulus and the bytes of an element. The unit takes them where there is a residue and
the bytes hold every residue, and it takes a number that is no prime. What it declares is the same
at each. Its functions are the sum, the difference and the product modulo the number, the inverse of
a residue, which is zero where there is none, and the remainder of a natural. Its operators stand
for the first three as the law of the operators says, and a residue is written in the bytes that the
use gives. The unit stands beside a transport and beside the unit `group`, and beside no other unit
with a type of scalars.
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

/-- The integers modulo six, each in two bytes. -/
abbrev written : Presented (ZMod 6) := residuesIn 6 2 (by decide)

example : unit.meaning (use [6, 2]) 1 = some (placed (ZMod 6) (inverses 6) written) := rfl

/-- What the unit alone means there. -/
abbrev I := interpretation (ZMod 6) (inverses 6) written

/-- A residue as a value. -/
abbrev residue (value : ZMod 6) : Val I.carrier := element (ZMod 6) (inverses 6) written value

example : I.apply key% "field.add" ⟨[], []⟩ [residue 4, residue 5] = .ok (residue 3) := rfl
example : I.apply key% "field.mul" ⟨[], []⟩ [residue 4, residue 5] = .ok (residue 2) := rfl
-- The second is taken from the first, also where it is above it.
example : I.apply key% "field.sub" ⟨[], []⟩ [residue 5, residue 1] = .ok (residue 4) ∧
    I.apply key% "field.sub" ⟨[], []⟩ [residue 1, residue 5] = .ok (residue 2) := ⟨rfl, rfl⟩
-- A natural below six is the residue that it is, and any other its remainder.
example : [0, 5, 6, 13, 6 ^ 30 + 4].map (I.apply key% "field.of" ⟨[], []⟩ [.nat ·]) =
    [residue 0, residue 5, residue 0, residue 1, residue 4].map .ok := rfl

/-- `of_law` read at the sum of two naturals, which is the sum of their elements. -/
example (first second : Nat) : I.apply key% "field.of" ⟨[], []⟩ [.nat (first + second)] =
    .ok (residue ((first : ZMod 6) + second)) :=
  (of_law (ZMod 6) (inverses 6) written _).trans
    (congrArg (fun value => Except.ok (residue value)) (Nat.cast_add first second))

/-- `remainder_law` read at the presentation of the unit: a natural is written as its remainder. -/
example (natural : Nat) :
    written.write (natural : ZMod 6) = naturalBytes 2 (natural % 6) :=
  congrArg (naturalBytes 2) (remainder_law 6 natural)

/-- The integers modulo six, each at five less its residue. -/
def reversed : Ranked (ZMod 6) where
  size := (residues 6).size
  value rank := (residues 6).value rank.rev
  rank value := ((residues 6).rank value).rev
  value_rank value :=
    (congrArg (residues 6).value (Fin.rev_rev _)).trans ((residues 6).value_rank value)
  rank_value rank := (congrArg Fin.rev ((residues 6).rank_value rank.rev)).trans (Fin.rev_rev rank)

/-- With these ranks the element of zero is written as five. -/
theorem reversed_refused : ¬ RemainderLaw 6 reversed := fun law =>
  absurd (law 0) (by decide +kernel)

-- Four is written in two bytes, the low one first. Six is no residue.
example : (I.formats.write 0 key% "field" (4 : ZMod 6)).data.toList = [4, 0] := by decide +kernel
example : (I.formats.read 0 key% "field" ⟨#[5, 0, 9]⟩).map (·.2.data.toList) = some [9] ∧
    (I.formats.read 0 key% "field" ⟨#[6, 0, 9]⟩).isNone = true := by decide +kernel

/-! ## The inverse -/

-- Modulo six, one and five have an inverse, each its own. The others have none.
example : [0, 1, 2, 3, 4, 5].map (inverses 6).inverse = [0, 1, 0, 0, 0, 5] := by decide +kernel
-- Modulo eleven each element but zero has one.
example : (List.range 11).map (fun value => (inverses 11).inverse value) =
    [0, 1, 6, 4, 3, 9, 2, 8, 7, 5, 10] := by decide +kernel

/-- `inv_law` read at an element that has an inverse: its product with that is one. -/
example (value : ZMod 6) (has : IsUnit value) : ∃ inverse : ZMod 6,
    I.apply key% "field.inv" ⟨[], []⟩ [residue value] = .ok (residue inverse) ∧
      value * inverse = 1 :=
  ⟨_, inv_law (ZMod 6) (inverses 6) written value, Ring.mul_inverse_cancel value has⟩

/-- And at one that has none. -/
example : I.apply key% "field.inv" ⟨[], []⟩ [residue 3] = .ok (residue 0) :=
  (inv_law (ZMod 6) (inverses 6) written 3).trans
    (congrArg (fun value => Except.ok (residue value)) (Ring.inverse_non_unit _ (by decide)))

/-- **The product of an element and what `field.inv` gives is one exactly where the element has an
inverse.** So a text asks this by `x * field::inv(x) == field::of(1)`. -/
example (value : ZMod 6) : value * (inverses 6).inverse value = 1 ↔ IsUnit value := by
  rw [(inverses 6).inverse_eq]
  refine ⟨fun one => ?_, Ring.mul_inverse_cancel value⟩
  by_contra none
  rw [Ring.inverse_non_unit _ none, mul_zero] at one
  exact absurd one (by decide)

/-- **Modulo a prime it is the inverse of the field**, by `inv_law_field`: at a prime of 255
bits. -/
example [Fact (Nat.Prime Primes.p25519)] (value : ZMod Primes.p25519) :
    let presented := QuodLibraryTests.Primes.largeField
    (interpretation _ (inverses Primes.p25519) presented).apply key% "field.inv" ⟨[], []⟩
        [element _ (inverses Primes.p25519) presented value] =
      .ok (element _ (inverses Primes.p25519) presented value⁻¹) :=
  inv_law_field (ZMod Primes.p25519) (inverses Primes.p25519) _ value

/-- **The inverse that Mathlib writes for a residue is another function modulo six**: at two it
gives one, and two has no inverse. So with it a unit would not have the law. -/
theorem other_inverse : (2 : ZMod 6)⁻¹ = 1 ∧ ∀ inverses : Inverses (ZMod 6),
    inverses.inverse ≠ fun value => value⁻¹ := by
  refine ⟨by decide +kernel, fun inverses same => ?_⟩
  have two := (inverses.inverse_eq 2).symm.trans (congrFun same 2)
  rw [Ring.inverse_non_unit _ (by decide)] at two
  exact absurd two (by decide +kernel)

/-! ## The operators -/

/-- Whether the law holds of the three operators of a text with these functions under them. -/
abbrev Holds (sum difference product : Key) : Prop :=
  OperatorLaw (ZMod 6) (inverses 6) written [(.plus, sum), (.minus, difference), (.times, product)]

theorem holds : Holds key% "field.add" key% "field.sub" key% "field.mul" :=
  operator_law (ZMod 6) (inverses 6) written

/-- The law read at two values: what a text writes `4 - 5` is their difference. -/
example : I.apply key% "field.sub" ⟨[], []⟩ [residue 4, residue 5] = .ok (residue (4 - 5)) :=
  congrArg Prod.snd (List.cons.inj (List.cons.inj (holds 4 5)).2).1

/-- With the sum under `-` and the difference under `+` a text would compute `4 - 5` where it says
`4 + 5`. -/
theorem exchanged_refused : ¬ Holds key% "field.sub" key% "field.add" key% "field.mul" := by
  intro law
  have first := congrArg Prod.snd (List.cons.inj (law 4 5)).1
  have same : (4 - 5 : ZMod 6) = 4 + 5 := eq_of_heq (Val.primitive.inj (Except.ok.inj first)).2
  exact absurd same (by decide)

/-- With the sum and the product exchanged it would compute `4 * 5` there. -/
theorem product_refused : ¬ Holds key% "field.mul" key% "field.sub" key% "field.add" := by
  intro law
  have first := congrArg Prod.snd (List.cons.inj (law 4 5)).1
  have same : (4 * 5 : ZMod 6) = 4 + 5 := eq_of_heq (Val.primitive.inj (Except.ok.inj first)).2
  exact absurd same (by decide)

/-- With the sum under both `+` and `-` the law fails at `-`. -/
theorem sum_refused : ¬ Holds key% "field.add" key% "field.add" key% "field.mul" := by
  intro law
  have second := congrArg Prod.snd (List.cons.inj (List.cons.inj (law 4 5)).2).1
  have same : (4 + 5 : ZMod 6) = 4 - 5 := eq_of_heq (Val.primitive.inj (Except.ok.inj second)).2
  exact absurd same (by decide)

/-- Operators without the difference are refused too. -/
example : ¬ OperatorLaw (ZMod 6) (inverses 6) written
    [(.plus, key% "field.add"), (.times, key% "field.mul")] :=
  fun law => absurd (congrArg List.length (law 0 0)) (by decide)

/-! ## Beside other units -/

-- With a transport no name is there twice. A group with its scalars and a second use of this unit
-- declare the field once more.
example : UnitData.together [] [QuodLibrary.Transport.declarations 8 1, declarations] = true ∧
    UnitData.together [] [declarations, QuodLibrary.PrimeGroup.declarations] = false ∧
    UnitData.together [] [declarations, declarations] = false := by decide +kernel

/-- **The unit `group` stands beside this one.** Their declarations give one vocabulary, and a
statement is assembled over the two, since no function is of both. -/
example : let units := [declarations, QuodLibrary.Group.declarations]
    UnitData.together [] units = true ∧
      Ownership.valid (UnitData.vocabulary [] units) units = true := by decide +kernel

/-- It would not if it owned the difference of two scalars too, under the key that this unit has
for it. -/
example : let owned := { QuodLibrary.Group.owned with
      functions := function key% "field.sub" [field, field] field ::
        QuodLibrary.Group.owned.functions }
    let units := [declarations, { QuodLibrary.Group.declarations with
      fragment := { owned with types := vocabulary.types ++ owned.types }, owned }]
    UnitData.together [] units = false ∧
      Ownership.valid (UnitData.vocabulary [] units) units = false := by decide +kernel

end QuodLibraryTests.Arithmetic.Unit
