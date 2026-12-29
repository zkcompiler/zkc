module

import QuodLibrary.Group.Spec

/-!
# The operators of the group

`operator_law` at one module, and its controls: the law does not hold with the functions under the
two operators exchanged. The two take values of different types, so each is an error at the operands
of the other operator. Nor does it hold with a function of two scalars under `+`.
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

end QuodLibraryTests.Group.Operators
