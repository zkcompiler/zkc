module

public import Quod.Datum.Selection
public import Quod.Datum.Unit

/-!
# The field operations of the arithmetic unit

The field is a coin type, with addition and multiplication, which a text writes `+` and `*`
(`operators`). Two field elements are compared by the core's equality of data at the field
(`Core.dataEq`), and two Booleans are joined by the core's conjunction (`Core.boolAnd`).

A use of the unit in a deployment gives two numbers, the modulus of the field and the bytes of an
element (`record`): the field is the integers modulo the one, each written as its residue in the
other. The unit does not take a modulus of zero, nor bytes that do not hold every residue.

**A deployment has one use of the unit at most.** The unit declares the same keys at every use, so
two uses declare no vocabulary together, and closing refuses them
(`Quod.Datum.DeploymentChoices.close`). The second version of the unit declares the field under the
same key (`QuodLibrary.Arithmetic.Version2`). So a scheme over two fields, such as the scalars of a
curve and its base field, has no deployment with this unit at either version.
-/

namespace QuodLibrary.Arithmetic

open Quod.Datum

@[expose] public section

def field : Ty := .primitive key% "field"

def function (key : Key) (parameters : List Ty) (result : Ty) : FunctionDecl :=
  ⟨key, ⟨0, []⟩, parameters, result, false, false⟩

def vocabulary : Vocabulary where
  types := [⟨key% "field", true⟩]
  functions := [function key% "field.add" [field, field] field,
    function key% "field.mul" [field, field] field]
  operations := []
  kinds := []

def declarations : UnitData :=
  ⟨⟨key% "arithmetic", 1⟩, vocabulary, vocabulary⟩

/-- **What the operators of a text stand for** between two values of the field: the sum and the
product. -/
def operators : List (UnitOperator × Key) :=
  [(.plus, key% "field.add"), (.times, key% "field.mul")]

/-- Whether the unit takes a modulus and the bytes of an element: there is a residue, and every
residue is written in that many bytes. -/
abbrev Takes (modulus bytes : Nat) : Prop := 0 < modulus ∧ modulus ≤ 256 ^ bytes

/-- **The record of the unit.** A use gives the modulus of the field and the bytes of an element.
What the unit declares is the same at each. -/
def record : UnitRecord where
  name := declarations.name
  part := .protocol
  opens := []
  settings := [key% "modulus", key% "bytes"]
  operators := operators
  classes := []
  declares := fun _ arguments _ =>
    match arguments with
    | [modulus, bytes] => if Takes modulus bytes then some declarations else none
    | _ => none
  meaning := 0x1a8f7e7728861c3d314af4a07322e877926e10ac8d704a06bfb2bbea6ef7e91f

end

end QuodLibrary.Arithmetic
