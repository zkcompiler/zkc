module

public import QuodLibrary.Arithmetic.Datum

/-!
# A group of prime order over the arithmetic unit's field

The group is a type of the unit, written additively, with the field of the arithmetic unit as
its scalars: addition, multiplication by a scalar and a fixed generator. Two elements of the
group are compared by the core's equality of data at the group (`Core.dataEq`). The unit also
has the subtraction and the inverse of a scalar, which the extraction of a logarithm from two
answers at one commitment needs. The group is no coin type: code draws a scalar and multiplies the
generator by it.

**The unit stands beside the first version of the arithmetic unit**, which has neither the
subtraction nor the inverse. It does not stand beside the second
(`QuodLibrary.Arithmetic.Version2`), which has the subtraction under the same key: in the assembly
of a statement a function is of one unit (`Demonstrandum.Ownership.valid`).
-/

namespace QuodLibrary.Group

open Quod.Datum
open QuodLibrary.Arithmetic (field)

@[expose] public section

/-- The group. -/
def group : Ty := .primitive key% "group"

def function (key : Key) (parameters : List Ty) (result : Ty) : FunctionDecl :=
  ⟨key, ⟨0, []⟩, parameters, result, false, false⟩

/-- What the unit declares, in the order of the keys. -/
def owned : Vocabulary where
  types := [⟨key% "group", false⟩]
  functions := [function key% "field.inv" [field] field,
    function key% "field.sub" [field, field] field,
    function key% "group.add" [group, group] group,
    function key% "group.scale" [field, group] group,
    function key% "group.generator" [] group]
  operations := []
  kinds := []

def declarations : UnitData :=
  ⟨⟨key% "group", 1⟩, { owned with types := Arithmetic.vocabulary.types ++ owned.types }, owned⟩

/-- **What the operators of a text stand for** between two values: the difference of two scalars,
the sum of two elements of the group, and the multiple of an element by the scalar on its left. The
unit is in no catalogue and has no record there. A record of it takes this list. -/
def operators : List (UnitOperator × Key) :=
  [(.minus, key% "field.sub"), (.plus, key% "group.add"), (.times, key% "group.scale")]

/-- The key of the problem of the discrete logarithm in the group. -/
def discreteLogarithm : Key := key% "discrete.logarithm"

end

end QuodLibrary.Group
