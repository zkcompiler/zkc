module

import Demonstrandum.Semantics.Instantiate

/-! The law of instantiation at an instance, and the cases outside its conditions. -/

namespace DemonstrandumTests.Semantics.Instantiate

open Demonstrandum Quod.Datum

/-- A table of the declaration's first natural many items, each below its second. -/
def table : Ty := .sequence (.bounded (.parameter 1)) (.parameter 0)

-- Used in round `i` of a loop at the length `n / 2 ^ i`: the instance, at the place of use, is
-- the declaration's type at the values of the arguments there.
example (n q i : Nat) :
    (Ty.instantiate [.div (.parameter 0) (.pow (.literal 2) (.index 0)), .parameter 1] []
        table).eval [n, q] [] [i] = table.eval [n / 2 ^ i, q] [] [] := rfl

-- The same, as an instance of the law.
example (n q i : Nat) :
    (Ty.instantiate [.div (.parameter 0) (.pow (.literal 2) (.index 0)), .parameter 1] []
        table).eval [n, q] [] [i] =
      table.eval ([NatExpr.div (.parameter 0) (.pow (.literal 2) (.index 0)), .parameter 1].map
        (·.eval [n, q] [i])) ([].map (Ty.family [n, q] [] [i])) [] :=
  eval_instantiate table _ [] [] rfl rfl [n, q] [] [i]

-- With a family: the declaration's type is its family at its natural; the family given at
-- the use mentions the round of the use, and the instance is the family there.
example (n i : Nat) :
    (Ty.instantiate [.parameter 0]
        [.sequence .bool (.div (.index 0) (.pow (.literal 2) (.index 1)))]
        (.parameter 0 [.parameter 0])).eval [n] [] [i] =
      .sequence (n / 2 ^ i) (fun _ => .bool) := rfl

example (n i : Nat) :
    (Ty.parameter 0 [.parameter 0]).eval ([NatExpr.parameter 0].map (·.eval [n] [i]))
        ([Ty.sequence .bool (.div (.index 0) (.pow (.literal 2) (.index 1)))].map
          (Ty.family [n] [] [i])) [] =
      .sequence (n / 2 ^ i) (fun _ => .bool) := rfl

-- Outside the law: a type that mentions a public natural of its own place, such as the state
-- of a loop at a round. Its round is taken for a public natural of the place of use.
example :
    (Ty.instantiate [.index 0] [] (.bounded (.add (.parameter 0) (.index 0)))).eval [] [] [3, 10] ≠
      (Ty.bounded (.add (.parameter 0) (.index 0))).eval [10] [] [3] :=
  fun same => absurd (GroundTy.bounded.inj same) (by decide)

-- A type at an index: a table whose item is bounded by its position and the type's innermost
-- public natural, taken at an index that mentions the place's public natural and a natural.
-- Under the table's binder the type's natural is the second, and it is the index's value.
example (n i : Nat) :
    (Ty.atIndex (.add (.index 0) (.parameter 0))
        (.sequence (.bounded (.add (.index 0) (.index 1))) (.index 0))).eval [n] [] [i] =
      (Ty.sequence (.bounded (.add (.index 0) (.index 1))) (.index 0)).eval [n] [] [i + n, i] :=
  Ty.eval_atIndex _ _ [n] [] [i]

-- A state at the next round, read at round `i` under an outer public natural, is the state at
-- round `i + 1`.
example (n i j : Nat) :
    (Ty.bounded (.add (.parameter 0) (.index 0))).atNext.eval [n] [] [i, j] =
      (Ty.bounded (.add (.parameter 0) (.index 0))).eval [n] [] [i + 1, j] :=
  Ty.eval_atNext _ [n] [] i [j]

/-- A signature type that names its family at an argument: the item's natural many items, each
the family at its position. -/
def named : Ty := .sequence (.parameter 0 [.index 0]) (.parameter 0)

/-- A family of an instance with one natural of its own: the naturals below that natural and
the family's argument. -/
def family : Ty := .bounded (.add (.parameter 0) (.index 0))

-- The item's type read at an instance of one natural `m`, given `m` and then the item's natural
-- `n`, is the item's type at `n` with the family at `m`, whatever families the place has.
example (m n : Nat) :
    (named.atInstance 1 [family]).eval [m, n] [fun _ => .bool] [] =
      named.eval ([m, n].drop 1) ([family].map (Ty.family ([m, n].take 1) [] [])) [] :=
  Ty.eval_atInstance named 1 [family] [1] 1 0 rfl rfl rfl [m, n] [fun _ => .bool] []

-- The same, at the instance's naturals followed by the item's.
example (m n : Nat) :
    (named.atInstance [m].length [family]).eval ([m] ++ [n]) [] [] =
      named.eval [n] ([family].map (Ty.family [m] [] [])) [] :=
  Ty.eval_atInstance_append named [m] [n] [family] [1] 1 0 rfl rfl rfl [] []

-- A filler with two naturals, used at the leading natural `2 * m` in a place of one natural
-- `m`: given the place's natural and the filler's remaining one, it is the filler's type at
-- `2 * m` and that one.
example (m q : Nat) :
    (Ty.atLeading [m].length [.mul (.literal 2) (.parameter 0)]
        (.sequence (.bounded (.parameter 1)) (.parameter 0))).eval ([m] ++ [q]) [] [] =
      (Ty.sequence (.bounded (.parameter 1)) (.parameter 0)).eval
        ([NatExpr.mul (.literal 2) (.parameter 0)].map (·.eval [m] []) ++ [q]) [] [] :=
  Ty.eval_atLeading _ [m] [q] _ rfl [] []

/-- A family of arity one, read at its one argument. -/
def atOne : List Nat → GroundTy := fun arguments => .bounded (arguments.headD 0)

/-- A family that agrees with `atOne` at one argument and not at others. -/
def atOneOnly : List Nat → GroundTy
  | [value] => .bounded value
  | _ => .bool

-- Two lists of families that differ beyond the arities of a type, and at argument lists of
-- another length than the arity, give it one ground type.
example (n i : Nat) :
    named.eval [n] [atOne, fun _ => .nat] [i] = named.eval [n] [atOneOnly] [i] :=
  Ty.eval_congr_families 1 [1] 0 [n] _ _ [i]
    (fun position arity present arguments length => by
      cases position with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at present
        subst present
        match arguments, length with
        | [_], _ => rfl
      | succ _ => simp at present)
    named rfl

-- A type with no public natural of its own does not depend on the public naturals where it is
-- read.
example (n i j : Nat) : named.eval [n] [atOne] [i, j] = named.eval [n] [atOne] [] :=
  Ty.eval_append_indices 1 [1] [n] [atOne] [] [i, j] named rfl

end DemonstrandumTests.Semantics.Instantiate
