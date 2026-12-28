module

import Demonstrandum.Statement.Ownership
import QuodLibrary.Arithmetic.Version2.Unit
import QuodLibrary.Group.Datum
import QuodLibrary.PrimeGroup.Datum
import QuodLibrary.Transport.Datum

/-!
# The second version of the arithmetic at a use

It takes the two numbers that the first version takes, and its type is the same there. Its functions
are the sum, the difference and the product modulo the number, and the remainder of a natural. Its
operators stand for the first three as the law of the operators says. It stands in a deployment
beside a transport, and not beside the first version or another unit with a type of scalars. Nor
does it stand beside the unit `group`, which has the difference of two scalars too.
-/

namespace QuodLibraryTests.Arithmetic.Version2.Unit

open Demonstrandum Quod.Datum QuodLibrary.Arithmetic.Version2
open QuodLibrary.Arithmetic (residuesIn)

/-- A use of a unit at arguments. -/
def use (unit : UnitName) (arguments : List Nat) : UnitUse :=
  ⟨key% "arithmetic", unit, arguments, []⟩

/-- Whether the unit has a meaning at arguments. -/
def taken (arguments : List Nat) : Bool := (unit.meaning (use record.name arguments) 1).isSome

/-- Two numbers of which the bytes of the second hold each residue of the first, and others. -/
def tried : List (List Nat) :=
  [[7, 1], [256, 1], [257, 2], [1, 0], [257, 1], [0, 1], [2, 0], [7], [7, 1, 1], []]

example : tried.map taken = List.replicate 4 true ++ List.replicate 6 false := by decide +kernel
-- The first version takes the same.
example : tried.map taken = tried.map fun arguments =>
    (QuodLibrary.Arithmetic.unit.meaning
      (use QuodLibrary.Arithmetic.record.name arguments) 1).isSome := by decide +kernel
-- The record declares where the unit has a meaning, and the same at each use.
example : (tried.map fun arguments => record.declares key% "arithmetic" arguments 1) =
    List.replicate 4 (some declarations) ++ List.replicate 6 none := by decide +kernel

/-! ## Modulo a number that is no prime -/

/-- The unit at the integers modulo six, in two bytes. -/
def sixes : PlacedUnit := placed (ZMod 6) (residuesIn 6 2 (by decide))

example : unit.meaning (use record.name [6, 2]) 1 = some sixes := rfl
-- The type, with its equality, its ranks and its format, is that of the first version.
example : sixes.types =
    (QuodLibrary.Arithmetic.placed (ZMod 6) (residuesIn 6 2 (by decide))).types := rfl

/-- The unit alone, as a library. -/
abbrev I : Interpretation (PlacedUnit.vocabulary [] [sixes]) :=
  (PlacedUnit.library (alone _ _)).interpretation

/-- A residue as a value. -/
def residue (value : ZMod 6) : Val I.carrier := .primitive key% "field" value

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
  (of_law (ZMod 6) (residuesIn 6 2 (by decide)) _).trans
    (congrArg (fun value => Except.ok (residue value)) (Nat.cast_add first second))

/-! ## The operators -/

/-- Whether the law holds of the three operators of a text with these functions under them. -/
abbrev Holds (sum difference product : Key) : Prop :=
  OperatorLaw (ZMod 6) (residuesIn 6 2 (by decide))
    [(.plus, sum), (.minus, difference), (.times, product)]

theorem holds : Holds key% "field.add" key% "field.sub" key% "field.mul" :=
  operator_law (ZMod 6) (residuesIn 6 2 (by decide))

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

/-- With the sum under both the law fails at `-`. -/
theorem sum_refused : ¬ Holds key% "field.add" key% "field.add" key% "field.mul" := by
  intro law
  have second := congrArg Prod.snd (List.cons.inj (List.cons.inj (law 4 5)).2).1
  have same : (4 + 5 : ZMod 6) = 4 - 5 := eq_of_heq (Val.primitive.inj (Except.ok.inj second)).2
  exact absurd same (by decide)

/-- The operators of the first version, which has no difference, are refused too. -/
example : ¬ OperatorLaw (ZMod 6) (residuesIn 6 2 (by decide)) QuodLibrary.Arithmetic.operators :=
  fun law => absurd (congrArg List.length (law 0 0)) (by decide)

/-! ## Beside other units -/

-- With a transport no name is there twice. The first version, a group with its scalars, and a
-- second use of this one declare the field once more.
example : UnitData.together [] [QuodLibrary.Transport.declarations 8 1, declarations] = true ∧
    UnitData.together [] [QuodLibrary.Arithmetic.declarations, declarations] = false ∧
    UnitData.together [] [declarations, QuodLibrary.PrimeGroup.declarations] = false ∧
    UnitData.together [] [declarations, declarations] = false := by decide +kernel

/-- **This version and the unit `group` have the difference of two elements under one key.** So they
do not stand together in a deployment, and no vocabulary is one that the two units own, as the
assembly of a statement over both would ask. -/
example : UnitData.together [] [declarations, QuodLibrary.Group.declarations] = false ∧
    ∀ whole, Ownership.valid whole [declarations, QuodLibrary.Group.declarations] = false := by
  refine ⟨by decide +kernel, fun whole => Bool.eq_false_iff.mpr fun valid => ?_⟩
  simp only [Ownership.valid, Ownership.exactly, Bool.and_eq_true, decide_eq_true_eq] at valid
  exact absurd valid.1.2.1.1 (by decide +kernel)

/-- With the first version, which has no difference, the unit `group` stands in both. -/
example : let units := [QuodLibrary.Arithmetic.declarations, QuodLibrary.Group.declarations]
    UnitData.together [] units = true ∧
      Ownership.valid (UnitData.vocabulary [] units) units = true := by decide +kernel

end QuodLibraryTests.Arithmetic.Version2.Unit
