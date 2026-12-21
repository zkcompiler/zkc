module

public import Quod.Datum.Selection

/-!
# The field operations of the arithmetic unit

The field is a coin type, with addition and multiplication. Two field elements are compared by
the core's equality of data at the field (`Core.dataEq`), and two Booleans are joined by the
core's conjunction (`Core.boolAnd`).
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

end

end QuodLibrary.Arithmetic
