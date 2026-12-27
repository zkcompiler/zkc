module

import DemonstrandumTests.Support.KernelRfl
import QuodLibrary.PrimeGroup.Module
import QuodLibrary.PrimeGroup.Unit
import QuodLibrary.Transport.Datum

/-!
# The group at a use

A use gives the modulus, the order and the bytes of an element and of a scalar. The unit takes them
where both types have a value and the bytes hold every residue, and it asks nothing else of the four
numbers. Its functions are the operations of the two types, and its operators stand for them as the
law of the operators says. A scalar is drawn and an element is not. The unit stands in a deployment
beside a transport, and not beside another unit with a type of scalars.
-/

namespace QuodLibraryTests.PrimeGroup.Unit

open Demonstrandum Quod.Datum QuodLibrary.PrimeGroup

/-- A use of the unit at arguments. -/
def use (arguments : List Nat) : UnitUse := ⟨key% "group", record.name, arguments, []⟩

/-- Whether the unit has a meaning at arguments. -/
def taken (arguments : List Nat) : Bool := (unit.meaning (use arguments) 1).isSome

/-! ## What it takes -/

example : taken [23, 11, 1, 1] = true ∧ taken [256, 256, 1, 1] = true ∧
    taken [2, 1, 1, 0] = true := by decide +kernel
-- A modulus below two, an order of zero, and a modulus or an order that its bytes do not hold.
example : [[0, 11, 1, 1], [1, 11, 1, 1], [23, 0, 1, 1], [257, 11, 1, 1], [23, 257, 1, 1],
    [23, 11, 0, 1], [23, 11, 1, 0]].map taken = List.replicate 7 false := by decide +kernel
-- That the order is a prime or divides the modulus less one is not asked, nor that the modulus is
-- a prime.
example : [[23, 4, 1, 1], [23, 3, 1, 1], [8, 2, 1, 1]].map taken = [true, true, true] := by
  decide +kernel
-- One number fewer and one more.
example : [[], [23, 11, 1], [23, 11, 1, 1, 1]].map taken = [false, false, false] := by
  decide +kernel

/-- What the record declares at arguments. -/
def declared (arguments : List Nat) : Option UnitData :=
  record.declares key% "group" arguments 1

-- The record declares where the unit has a meaning, and the same at each use.
example : declared [23, 11, 1, 1] = some declarations ∧ declared [8, 2, 4, 1] = some declarations ∧
    declared [1, 11, 1, 1] = none ∧ declared [23, 11, 1] = none := by decide +kernel

/-! ## What it means -/

/-- The unit at the squares modulo 23. -/
def squares : PlacedUnit := placed 23 11 1 1 (by decide) (by decide)

example : unit.meaning (use [23, 11, 1, 1]) 1 = some squares := rfl

/-- The unit alone, as a library. -/
abbrev I : Interpretation (PlacedUnit.vocabulary [] [squares]) :=
  (PlacedUnit.library (alone _ _ _ _ _ _)).interpretation

/-- A scalar as a value. -/
def scalar (value : ZMod 11) : Val I.carrier := .primitive key% "field" value

/-- The element of a square as a value. -/
def element (residue : Nat)
    (inside : residue < 23 ∧ residue ^ 11 % 23 = 1 % 23 := by decide) : Val I.carrier :=
  .primitive key% "group" (⟨residue, inside.1, inside.2⟩ : Element 23 11)

-- `7 + 9 = 5` and `7 * 9 = 8` modulo 11, `2 * 3 = 6` and `2 ^ 5 = 9` modulo 23.
example : I.apply key% "field.add" ⟨[], []⟩ [scalar 7, scalar 9] = .ok (scalar 5) := by kernel_rfl
example : I.apply key% "field.mul" ⟨[], []⟩ [scalar 7, scalar 9] = .ok (scalar 8) := by kernel_rfl
example : I.apply key% "group.add" ⟨[], []⟩ [element 2, element 3] = .ok (element 6) := by
  kernel_rfl
example : I.apply key% "group.scale" ⟨[], []⟩ [scalar 5, element 2] = .ok (element 9) := by
  kernel_rfl

/-! ## The operators -/

/-- Whether the law holds of the four operators of a text with these functions under them. -/
abbrev Holds (sum product add scale : Key) : Prop :=
  OperatorLaw 23 11 1 1 (by decide) (by decide)
    [(.plus, sum), (.times, product), (.plus, add), (.times, scale)]

/-- **The law, read at the multiple**: what a text writes `5 * g` is the multiple of `g` by five. -/
example (g : Element 23 11) :
    I.apply key% "group.scale" ⟨[], []⟩ [scalar 5, .primitive key% "group" g] =
      .ok (.primitive key% "group" ((5 : ZMod 11) • g)) := by
  have law : Holds key% "field.add" key% "field.mul" key% "group.add" key% "group.scale" :=
    operator_law 23 11 1 1 (by decide) (by decide)
  obtain _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨multiple, _⟩⟩⟩⟩ := law 5 0 g g
  exact multiple.2

/-- With the two functions of the scalars exchanged a text would compute `7 * 9` where it says
`7 + 9`. -/
theorem scalars_refused :
    ¬ Holds key% "field.mul" key% "field.add" key% "group.add" key% "group.scale" := by
  intro law
  obtain _ | ⟨sum, _⟩ := law 7 9 0 0
  have same : (7 * 9 : ZMod 11) = 7 + 9 := eq_of_heq (Val.primitive.inj (Except.ok.inj sum.2)).2
  exact absurd same (by decide)

/-- With the two functions of the group exchanged, the sum of two elements is none of its
operands. -/
theorem elements_refused :
    ¬ Holds key% "field.add" key% "field.mul" key% "group.scale" key% "group.add" := by
  intro law
  obtain _ | ⟨_, _ | ⟨_, _ | ⟨sum, _⟩⟩⟩ := law 0 0 0 0
  cases sum.2

/-- A list without the multiple is refused, and one with it alone. -/
example : ¬ OperatorLaw 23 11 1 1 (by decide) (by decide) (operators.take 3) := fun law =>
  absurd (law 0 0 0 0).length_eq (by decide)

example : ¬ OperatorLaw 23 11 1 1 (by decide) (by decide) (operators.drop 3) := fun law =>
  absurd (law 0 0 0 0).length_eq (by decide)

/-! ## The formats and the coin -/

-- A scalar is written in the fourth number of bytes and read below the order.
example : (I.formats.write 0 key% "field" (4 : ZMod 11)).data.toList = [4] ∧
    (I.formats.read 0 key% "field" ⟨#[10, 9]⟩).map (·.2.data.toList) = some [9] ∧
    (I.formats.read 0 key% "field" ⟨#[11, 9]⟩).isNone = true := by decide +kernel
-- An element is its residue in the third, and five is no element.
example : (I.formats.write 0 key% "group" (⟨9, by decide, by decide⟩ : Element 23 11)).data.toList =
      [9] ∧
    (I.formats.read 0 key% "group" ⟨#[9, 7]⟩).map (·.2.data.toList) = some [7] ∧
    (I.formats.read 0 key% "group" ⟨#[5, 7]⟩).isNone = true := by decide +kernel

-- A scalar is drawn from one byte and not from none. No number of bytes gives a coin of the group.
example : coinReduces I.ranks.sizes 1 (.primitive key% "field") = true ∧
    coinReduces I.ranks.sizes 0 (.primitive key% "field") = false ∧
    coinReduces I.ranks.sizes 64 (.primitive key% "group") = false := by decide +kernel

/-! ## Beside other units -/

-- With a transport no name is there twice. The arithmetic of a field, and a second use of this
-- unit, declare the scalars once more.
example : UnitData.together [] [QuodLibrary.Transport.declarations 8 1, declarations] = true ∧
    UnitData.together [] [declarations, QuodLibrary.Arithmetic.declarations] = false ∧
    UnitData.together [] [declarations, declarations] = false := by decide +kernel

end QuodLibraryTests.PrimeGroup.Unit
