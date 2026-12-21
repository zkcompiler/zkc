module

import QuodSchemes.EqualRatio.Spec
import QuodLibrary.Group.Spec
import DemonstrandumTests.Support.KernelRfl
import Mathlib.Algebra.Field.ZMod

/-!
The core's equality at a primitive type. At the scheme's library over the field of five
elements, two field elements are equal exactly where they are one element of the field, and the
answer is computed: the library's equality of the field's carrier is the arithmetic unit's, and
the kernel evaluates the call through it. The same holds inside a tuple and inside a sequence,
and for the group unit's equality of its two carriers.

The controls: two different elements are not equal, two numerals that are one element of the
field are equal, and a value of another type is no argument of the call.
-/

namespace QuodSchemesTests.EqualRatio.Equality

open Demonstrandum Quod.Datum QuodSchemes.EqualRatio

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The type of a field element. -/
def element : GroundTy := .primitive key% "field"

/-- A field element as a value of code. -/
def written (value : ZMod 5) : Val (QuodLibrary.Arithmetic.carrier (ZMod 5)) :=
  .primitive key% "field" value

-- One element is equal to itself, and the numerals two and seven are one element.
example : (interpretation (ZMod 5)).apply Core.dataEq.key ⟨[], [fun _ => element]⟩
    [written 2, written 2] = .ok (.bool true) := by kernel_rfl
example : (interpretation (ZMod 5)).apply Core.dataEq.key ⟨[], [fun _ => element]⟩
    [written 2, written 7] = .ok (.bool true) := by kernel_rfl

-- The control: two and three are two elements.
example : (interpretation (ZMod 5)).apply Core.dataEq.key ⟨[], [fun _ => element]⟩
    [written 2, written 3] = .ok (.bool false) := by kernel_rfl

-- A pair of a field element and a Boolean: equal where both parts are, and not where the
-- element differs.
example : (interpretation (ZMod 5)).apply Core.dataEq.key
    ⟨[], [fun _ => .tuple [element, .bool]]⟩
    [.tuple [written 4, .bool true], .tuple [written 4, .bool true]] = .ok (.bool true) := by
  kernel_rfl
example : (interpretation (ZMod 5)).apply Core.dataEq.key
    ⟨[], [fun _ => .tuple [element, .bool]]⟩
    [.tuple [written 4, .bool true], .tuple [written 1, .bool true]] = .ok (.bool false) := by
  kernel_rfl

-- Two sequences of three field elements that differ in the last item alone.
example : (interpretation (ZMod 5)).apply Core.dataEq.key
    ⟨[], [fun _ => .sequence 3 fun _ => element]⟩
    [.sequence #[written 1, written 2, written 3], .sequence #[written 1, written 2, written 3]] =
      .ok (.bool true) := by kernel_rfl
example : (interpretation (ZMod 5)).apply Core.dataEq.key
    ⟨[], [fun _ => .sequence 3 fun _ => element]⟩
    [.sequence #[written 1, written 2, written 3], .sequence #[written 1, written 2, written 4]] =
      .ok (.bool false) := by kernel_rfl

-- A value that is no field element is no argument of the call.
example : (interpretation (ZMod 5)).apply Core.dataEq.key ⟨[], [fun _ => element]⟩
    [written 2, .bool true] = .error .fault := by kernel_rfl

-- The group unit's equality, at the field as a group over itself: the group's carrier and the
-- field's carrier each by its own decision, computed through the two keys.
example : @decide _ (QuodLibrary.Group.equal (ZMod 5) (ZMod 5) key% "group"
    (3 : ZMod 5) (8 : ZMod 5)) = true := by kernel_rfl
example : @decide _ (QuodLibrary.Group.equal (ZMod 5) (ZMod 5) key% "group"
    (3 : ZMod 5) (4 : ZMod 5)) = false := by kernel_rfl
example : @decide _ (QuodLibrary.Group.equal (ZMod 5) (ZMod 5) key% "field"
    (3 : ZMod 5) (4 : ZMod 5)) = false := by kernel_rfl

end QuodSchemesTests.EqualRatio.Equality
