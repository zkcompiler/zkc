module

import QuodLibrary.Group.Spec

/-!
# The operators of the group

`operator_law` at one module, and the control: with the functions under `-` and `+` exchanged, a
text would write the sum of two elements `g - h`, and the law does not hold.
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
  have law := operator_law F G generator x 0 g 0
  exact congrArg Prod.snd (List.cons.inj (List.cons.inj (List.cons.inj law).2).2).1

/-- The operators of the unit with the functions under `-` and `+` exchanged. -/
def exchanged : List (UnitOperator × Key) :=
  [(.minus, key% "group.add"), (.plus, key% "field.sub"), (.times, key% "group.scale")]

theorem exchanged_refused : ¬ OperatorLaw F G generator exchanged := by
  intro law
  have first := congrArg Prod.snd (List.cons.inj (law 0 0 0 0)).1
  cases first

end QuodLibraryTests.Group.Operators
