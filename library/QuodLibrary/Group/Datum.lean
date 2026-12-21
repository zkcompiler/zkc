module

public import QuodLibrary.Arithmetic.Datum

/-!
# A group of prime order over the arithmetic unit's field

The group is a type of the unit, written additively, with the field of the arithmetic unit as
its scalars: addition, multiplication by a scalar and a fixed generator. Two elements of the
group are compared by the core's equality of data at the group (`Core.dataEq`). The unit also
has the subtraction and the inverse of a scalar, which the arithmetic unit does not have and the
extraction of a logarithm from two answers at one commitment needs. The group is no coin type:
code draws a scalar and multiplies the generator by it.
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

/-- The key of the problem of the discrete logarithm in the group. -/
def discreteLogarithm : Key := key% "discrete.logarithm"

end

end QuodLibrary.Group
