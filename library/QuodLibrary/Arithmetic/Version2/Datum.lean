module

public import QuodLibrary.Arithmetic.Datum

/-!
# The second version of the arithmetic unit

The field with its sum and its product, under the keys that they have in the first version
(`QuodLibrary.Arithmetic.vocabulary`), and two functions more: the difference of two elements, which
a text writes `-`, and the element that a natural is, which a text writes `field::of(n)`.

A use gives the two numbers that a use of the first version gives, and the unit takes the same ones
(`QuodLibrary.Arithmetic.Takes`).

**A deployment has a use of one of the two versions at most.** Both declare the field under one key,
so two uses declare no vocabulary together, and closing refuses them
(`Quod.Datum.DeploymentChoices.close`).

**This version does not stand beside the unit `group` at version 1**
(`QuodLibrary.Group.declarations`), and the first version does. That unit has the difference of two
scalars, under the same key and at the same types. A text may use both units, and `-` is one
function there. In a deployment and in the assembly of a statement a function is of one unit
(`Quod.Datum.UnitData.together`, `Demonstrandum.Ownership.valid`), so neither has the two.
-/

namespace QuodLibrary.Arithmetic.Version2

open Quod.Datum

@[expose] public section

/-- What the unit declares, in the order of the keys. -/
def vocabulary : Vocabulary where
  types := [⟨key% "field", true⟩]
  functions := [function key% "field.of" [.nat] field,
    function key% "field.add" [field, field] field,
    function key% "field.mul" [field, field] field,
    function key% "field.sub" [field, field] field]
  operations := []
  kinds := []

def declarations : UnitData :=
  ⟨⟨key% "arithmetic", 2⟩, vocabulary, vocabulary⟩

/-- **What the operators of a text stand for** between two values of the field: the sum, the
difference and the product. -/
def operators : List (UnitOperator × Key) :=
  [(.plus, key% "field.add"), (.minus, key% "field.sub"), (.times, key% "field.mul")]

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
  meaning := 0x0b068a45448c9efe7ff46f4ad4f8670f8aa90713555ddb2cf63e33c827fd274e

end

end QuodLibrary.Arithmetic.Version2
