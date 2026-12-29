module

public import Quod.Datum.Selection
public import Quod.Datum.Unit

/-!
# The field operations of the arithmetic unit

The field is a coin type, with addition, subtraction and multiplication, which a text writes `+`,
`-` and `*` (`operators`). Two functions have no operator: `field.inv` gives the inverse of an
element, and zero where the element has none, and `field.of` gives the element that a natural is. A
text calls them `field::inv(x)` and `field::of(n)`. Two field elements are compared by the core's
equality of data at the field (`Core.dataEq`), and two Booleans are joined by the core's conjunction
(`Core.boolAnd`).

A use of the unit in a deployment gives two numbers, the modulus of the field and the bytes of an
element (`record`): the field is the integers modulo the one, each written as its residue in the
other. The unit does not take a modulus of zero, nor bytes that do not hold every residue.

**A deployment has one use of the unit at most.** The unit declares the same keys at every use, so
two uses declare no vocabulary together, and closing refuses them
(`Quod.Datum.DeploymentChoices.close`). A scheme over two fields, such as the scalars of a curve and
its base field, has no deployment with this version of the unit.
-/

namespace QuodLibrary.Arithmetic

open Quod.Datum

@[expose] public section

def field : Ty := .primitive key% "field"

def function (key : Key) (parameters : List Ty) (result : Ty) : FunctionDecl :=
  ⟨key, ⟨0, []⟩, parameters, result, false, false⟩

/-- What the unit declares, in the order of the keys. -/
def vocabulary : Vocabulary where
  types := [⟨key% "field", true⟩]
  functions := [function key% "field.of" [.nat] field,
    function key% "field.add" [field, field] field,
    function key% "field.inv" [field] field,
    function key% "field.mul" [field, field] field,
    function key% "field.sub" [field, field] field]
  operations := []
  kinds := []

def declarations : UnitData :=
  ⟨⟨key% "arithmetic", 1⟩, vocabulary, vocabulary⟩

/-- **What the operators of a text stand for** between two values of the field: the sum, the
difference and the product. -/
def operators : List (UnitOperator × Key) :=
  [(.plus, key% "field.add"), (.minus, key% "field.sub"), (.times, key% "field.mul")]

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
  meaning := 0xd097c45e5b3eb3637fe558c5e740bdaeaebd37aa9617506e8155cfc44f31b891

end

end QuodLibrary.Arithmetic
