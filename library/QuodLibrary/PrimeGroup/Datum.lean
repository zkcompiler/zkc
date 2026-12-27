module

public import Quod.Datum.Selection
public import Quod.Datum.Unit

/-!
# A group of residues with its scalars

The unit declares two types: the scalars, which are a coin type, and a group, which is none. Code
draws a scalar and multiplies an element by it. The scalars have a sum and a product, the group a
sum and the multiple of an element by a scalar, and a text writes these with `+` and `*`
(`operators`). Two values of one type are compared by the core's equality of data (`Core.dataEq`).

A use of the unit in a deployment gives four numbers, the modulus, the order, the bytes of an
element and the bytes of a scalar (`record`). The group is the residues modulo the first whose power
by the order is one, and the scalars are the integers modulo the order.

**The unit has no generator, and no difference or inverse of a scalar.** An element that a scheme
starts from is in its claim, where reading it asks that it is of the group.

The scalars are a type of this unit, under the key that the arithmetic of a field has for its own. A
deployment that uses both declares one key twice and does not close
(`Quod.Datum.UnitData.together`), and neither does one with two uses of this unit.
-/

namespace QuodLibrary.PrimeGroup

open Quod.Datum

@[expose] public section

/-- The scalars. -/
def field : Ty := .primitive key% "field"

/-- The group. -/
def group : Ty := .primitive key% "group"

def function (key : Key) (parameters : List Ty) (result : Ty) : FunctionDecl :=
  ⟨key, ⟨0, []⟩, parameters, result, false, false⟩

/-- What the unit declares, in the order of the keys. -/
def vocabulary : Vocabulary where
  types := [⟨key% "field", true⟩, ⟨key% "group", false⟩]
  functions := [function key% "field.add" [field, field] field,
    function key% "field.mul" [field, field] field,
    function key% "group.add" [group, group] group,
    function key% "group.scale" [field, group] group]
  operations := []
  kinds := []

def declarations : UnitData :=
  ⟨⟨key% "prime_group", 1⟩, vocabulary, vocabulary⟩

/-- **What the operators of a text stand for**: the sum of two scalars and that of two elements, the
product of two scalars, and the multiple of an element by the scalar on its left. -/
def operators : List (UnitOperator × Key) :=
  [(.plus, key% "field.add"), (.times, key% "field.mul"), (.plus, key% "group.add"),
    (.times, key% "group.scale")]

/-- Whether the unit takes a modulus, an order, the bytes of an element and those of a scalar: the
modulus is above one, the order above zero, and every residue and every scalar is written in the
bytes given. That the modulus or the order is a prime, or that the order divides the modulus less
one, is not asked. -/
abbrev Takes (modulus order bytes scalarBytes : Nat) : Prop :=
  1 < modulus ∧ modulus ≤ 256 ^ bytes ∧ 0 < order ∧ order ≤ 256 ^ scalarBytes

/-- **The record of the unit.** What the unit declares is the same at each use. -/
def record : UnitRecord where
  name := declarations.name
  part := .protocol
  opens := []
  settings := [key% "modulus", key% "order", key% "bytes", key% "scalar_bytes"]
  operators := operators
  classes := []
  declares := fun _ arguments _ =>
    match arguments with
    | [modulus, order, bytes, scalarBytes] =>
      if Takes modulus order bytes scalarBytes then some declarations else none
    | _ => none
  meaning := 0x30c52294611adb73eecf25c2410d7d6e14ac71ecd6479714e30e92d93a82004a

end

end QuodLibrary.PrimeGroup
