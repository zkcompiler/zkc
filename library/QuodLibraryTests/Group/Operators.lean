module

import QuodLibrary.Group.Spec

/-!
# The operators of the group

`operator_law` at one module, and the control: the law holds of no list in which the functions under
two of the three operators are exchanged. No two of these functions take values of the same types,
so one of an exchanged pair is an error at the operands of the other operator.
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

/-- The operators with these functions under `-`, `+` and `*`. -/
def operating (minus plus times : Key) : List (UnitOperator × Key) :=
  [(.minus, minus), (.plus, plus), (.times, times)]

example : operating key% "field.sub" key% "group.add" key% "group.scale" = operators := rfl

/-- With the functions under `-` and `+` exchanged, a text would write the sum of two elements
`g - h`. -/
theorem difference_sum_refused : ¬ OperatorLaw F G generator
    (operating key% "group.add" key% "field.sub" key% "group.scale") := by
  intro law
  cases congrArg Prod.snd (List.cons.inj (law 0 0 0 0)).1

theorem difference_multiple_refused : ¬ OperatorLaw F G generator
    (operating key% "group.scale" key% "group.add" key% "field.sub") := by
  intro law
  cases congrArg Prod.snd (List.cons.inj (law 0 0 0 0)).1

theorem sum_multiple_refused : ¬ OperatorLaw F G generator
    (operating key% "field.sub" key% "group.scale" key% "group.add") := by
  intro law
  cases congrArg Prod.snd (List.cons.inj (List.cons.inj (law 0 0 0 0)).2).1

end QuodLibraryTests.Group.Operators
