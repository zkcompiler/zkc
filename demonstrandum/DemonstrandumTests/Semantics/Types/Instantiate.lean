module

import Demonstrandum.Semantics.Types.Instantiate
import Demonstrandum.Semantics.Types.Size

/-! The law of instantiation at an instance, and the cases outside its conditions. -/

namespace DemonstrandumTests.Semantics.Types.Instantiate

open Demonstrandum Quod.Datum

/-- A table of the declaration's first natural many items, each below its second. -/
def table : Ty := .sequence (.bounded (.parameter 1)) (.parameter 0)

/-- The length of a table that is used in a round of a loop: two to the first natural and the
rounds after the round. -/
def roundLength : Size := Size.two ((Size.parameter 0).add (.index 1))

-- Used in a round of a loop with `r` rounds after it, at the length `2 ^ (n + r)`: the
-- instance, at the place of use, is the declaration's type at the values of the arguments
-- there.
example (n q i r : Nat) :
    (Ty.instantiate [roundLength, .parameter 1] [] table).eval [n, q] [] [i, r] =
      table.eval [2 ^ (n + r), q] [] [] := by
  rw [eval_instantiate table _ [] [] rfl rfl [n, q] [] [i, r], List.map_nil]
  simp only [List.map_cons, List.map_nil, roundLength, Size.eval_two, Size.eval_add,
    Size.eval_parameter, Size.eval_index]
  rfl

-- The same, as an instance of the law.
example (n q i r : Nat) :
    (Ty.instantiate [roundLength, .parameter 1] [] table).eval [n, q] [] [i, r] =
      table.eval ([roundLength, .parameter 1].map (·.eval [n, q] [i, r]))
        ([].map (Ty.family [n, q] [] [i, r])) [] :=
  eval_instantiate table _ [] [] rfl rfl [n, q] [] [i, r]

/-- A family of arity one that mentions the round of the place where it is given: its argument
times two to the round many Booleans. -/
def scaled : Ty := .sequence .bool ((Size.index 0).mul (Size.two (.index 1)))

-- With a family: the declaration's type is its family at its natural; the family given at
-- the use mentions the round of the use, and the instance is the family there.
example (n i : Nat) :
    (Ty.instantiate [.parameter 0] [scaled] (.parameter 0 [.parameter 0])).eval [n] [] [i] =
      .sequence (n * 2 ^ i) (fun _ => .bool) := by
  rw [eval_instantiate (.parameter 0 [.parameter 0]) _ [scaled] [1] rfl rfl [n] [] [i]]
  show GroundTy.sequence (((Size.index 0).mul (Size.two (.index 1))).eval [n]
    [(Size.parameter 0).eval [(Size.parameter 0).eval [n] [i]] [], i]) (fun _ => .bool) = _
  rw [Size.eval_mul, Size.eval_two, Size.eval_index, Size.eval_index, Size.eval_parameter,
    Size.eval_parameter]
  rfl

example (n i : Nat) :
    (Ty.parameter 0 [.parameter 0]).eval ([Size.parameter 0].map (·.eval [n] [i]))
        ([scaled].map (Ty.family [n] [] [i])) [] =
      .sequence (n * 2 ^ i) (fun _ => .bool) := by
  show GroundTy.sequence (((Size.index 0).mul (Size.two (.index 1))).eval [n]
    [(Size.parameter 0).eval [(Size.parameter 0).eval [n] [i]] [], i]) (fun _ => .bool) = _
  rw [Size.eval_mul, Size.eval_two, Size.eval_index, Size.eval_index, Size.eval_parameter,
    Size.eval_parameter]
  rfl

-- Outside the law: a type that mentions a public natural of its own place, such as the state
-- of a loop at a round. Its round is taken for a public natural of the place of use.
example :
    (Ty.instantiate [.index 0] [] (.bounded (.add (.parameter 0) (.index 0)))).eval [] [] [3, 10] ≠
      (Ty.bounded (.add (.parameter 0) (.index 0))).eval [10] [] [3] :=
  fun same => absurd (GroundTy.bounded.inj same) (by decide)

/-- The state of a loop: a table of two to the rounds left items, each below its position and
the rounds done. Under the table's binder the rounds done are the third public natural and the
rounds left the fourth. -/
def state : Ty := .sequence (.bounded ((Size.index 0).add (.index 2))) (Size.two (.index 1))

-- The state at a round, taken at sizes that mention the place's public natural and a natural:
-- the state read with their values as its rounds done and its rounds left.
example (n i : Nat) :
    (state.atRound (.index 0) ((Size.index 0).add (.parameter 0))).eval [n] [] [i] =
      state.eval [n] [] [i, i + n, i] := by
  rw [Ty.eval_atRound, Size.eval_add, Size.eval_index, Size.eval_parameter]
  rfl

-- A state at the next round, read at round `i` with `j` rounds after it, is the state at
-- round `i + 1`.
example (n i j : Nat) :
    (Ty.bounded (.add (.parameter 0) (.index 0))).atNext.eval [n] [] [i, j] =
      (Ty.bounded (.add (.parameter 0) (.index 0))).eval [n] [] [i + 1, j] :=
  Ty.eval_atNext _ [n] [] i [j]

-- The state that a round is given, read at round `i` with `j` rounds after it, is the state
-- with `i` rounds done and `j + 1` left.
example (n i j : Nat) :
    state.atCarried.eval [n] [] [i, j] = state.eval [n] [] [i, j + 1] :=
  Ty.eval_atCarried _ [n] [] i j []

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

-- For every type of an item and every families of an instance, with nothing asked of their scopes,
-- it is the item's type with the families at both naturals.
example (type : Ty) (m n : Nat) (families : List Ty) :
    (type.atInstance 1 families).eval [m, n] [] [] =
      type.eval [n] (families.map (Ty.family [m, n] [] [])) [] :=
  Ty.eval_atInstance_unscoped type 1 families [m, n]
-- The control: with the families at the instance's own natural alone, as the law with scopes has
-- them, it fails at a family that names the natural after it.
example : ((Ty.parameter 0 []).atInstance 1 [.bounded (.parameter 1)]).eval [4, 2] [] [] ≠
    (Ty.parameter 0 []).eval [2] ([.bounded (.parameter 1)].map (Ty.family [4] [] [])) [] := by
  decide +kernel

-- A filler with two naturals, used at the leading natural `2 * m` in a place of one natural
-- `m`: given the place's natural and the filler's remaining one, it is the filler's type at
-- `2 * m` and that one.
example (m q : Nat) :
    (Ty.atLeading [m].length [.mul (.literal 2) (.parameter 0)]
        (.sequence (.bounded (.parameter 1)) (.parameter 0))).eval ([m] ++ [q]) [] [] =
      (Ty.sequence (.bounded (.parameter 1)) (.parameter 0)).eval
        ([Size.mul (.literal 2) (.parameter 0)].map (·.eval [m] []) ++ [q]) [] [] :=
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

end DemonstrandumTests.Semantics.Types.Instantiate
