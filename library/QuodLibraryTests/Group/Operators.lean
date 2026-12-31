module

import DemonstrandumTests.Support.KernelRfl
import Mathlib.Algebra.Field.ZMod
import QuodLibrary.Group.Spec

/-!
# The operators of the group, and the arithmetic beside it

`operator_law` at one module, and its controls: the law does not hold with the functions under the
two operators exchanged. The two take values of different types, so each is an error at the operands
of the other operator. Nor does it hold with a function of two scalars under `+`. The five functions
of the arithmetic, which are beside the group what they are alone, are those of the field.

The kernel computes whether two elements of the group are equal, and whether two scalars are, here
at the field of five elements as a group over itself.
-/

namespace QuodLibraryTests.Group.Operators

open Demonstrandum Quod.Datum QuodLibrary.Group

variable (F : Type) [Field F] [DecidableEq F] (G : Type) [AddCommGroup G] [Module F G]
  [DecidableEq G] [SampleableType F] (generator : G)

/-- The function under `*` gives the multiple of an element, read off the law. -/
example (x : F) (g : G) :
    (library F G generator).interpretation.apply key% "group.scale" ⟨[], []⟩
        [.primitive key% "field" x, .primitive key% "group" g] =
      .ok (.primitive key% "group" (x • g)) := by
  have law := operator_law F G generator x g 0
  exact congrArg Prod.snd (List.cons.inj (List.cons.inj law).2).1

/-- **The functions of the arithmetic beside the group are those of the field**, at every natural
and every two scalars. -/
example (natural : Nat) (x y : F) :
    let I := (library F G generator).interpretation
    let scalar (value : F) : Val I.carrier := .primitive key% "field" value
    I.apply key% "field.of" ⟨[], []⟩ [.nat natural] = .ok (scalar natural) ∧
    I.apply key% "field.add" ⟨[], []⟩ [scalar x, scalar y] = .ok (scalar (x + y)) ∧
    I.apply key% "field.inv" ⟨[], []⟩ [scalar x] = .ok (scalar x⁻¹) ∧
    I.apply key% "field.mul" ⟨[], []⟩ [scalar x, scalar y] = .ok (scalar (x * y)) ∧
    I.apply key% "field.sub" ⟨[], []⟩ [scalar x, scalar y] = .ok (scalar (x - y)) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The operators with these functions under `+` and `*`. -/
def operating (plus times : Key) : List (UnitOperator × Key) := [(.plus, plus), (.times, times)]

example : operating key% "group.add" key% "group.scale" = operators := rfl

/-- With the two functions exchanged, a text would write the multiple of an element `x + g`. -/
theorem exchanged_refused :
    ¬ OperatorLaw F G generator (operating key% "group.scale" key% "group.add") := by
  intro law
  cases congrArg Prod.snd (List.cons.inj (law 0 0 0)).1

/-- The sum of two scalars, which is a function of the arithmetic, is no sum of elements. -/
theorem scalars_refused :
    ¬ OperatorLaw F G generator (operating key% "field.add" key% "group.scale") := by
  intro law
  cases congrArg Prod.snd (List.cons.inj (law 0 0 0)).1

/-! ## The equality of elements -/

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- **Three and eight are one element of the group, and three and four are two.** -/
example : @decide _ (equal (ZMod 5) (ZMod 5) key% "group" (3 : ZMod 5) (8 : ZMod 5)) = true := by
  kernel_rfl
example : @decide _ (equal (ZMod 5) (ZMod 5) key% "group" (3 : ZMod 5) (4 : ZMod 5)) = false := by
  kernel_rfl

/-- So it is of the scalars, which are the values of another primitive type. -/
example : @decide _ (equal (ZMod 5) (ZMod 5) key% "field" (3 : ZMod 5) (8 : ZMod 5)) = true := by
  kernel_rfl
example : @decide _ (equal (ZMod 5) (ZMod 5) key% "field" (3 : ZMod 5) (4 : ZMod 5)) = false := by
  kernel_rfl

end QuodLibraryTests.Group.Operators
