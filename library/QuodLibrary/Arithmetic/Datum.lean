module

public import Quod.Datum.Selection

/-!
# The field operations of the arithmetic unit

The field is a coin type. Boolean conjunction is supplied here alongside
field equality, addition and multiplication.
-/

namespace QuodLibrary.Arithmetic

open Quod.Datum

@[expose] public section

def field : Ty := .primitive key% "field"

def function (key : Key) (parameters : List Ty) (result : Ty) : FunctionDecl :=
  ⟨key, ⟨0, []⟩, parameters, result, false, false⟩

def vocabulary : Vocabulary where
  types := [⟨key% "field", true⟩]
  functions := [function key% "bool.and" [.bool, .bool] .bool,
    function key% "field.eq" [field, field] .bool,
    function key% "field.add" [field, field] field, function key% "field.mul" [field, field] field]
  operations := []
  kinds := []

def declarations : UnitData :=
  ⟨⟨key% "arithmetic", 1⟩, vocabulary, vocabulary⟩

end

end QuodLibrary.Arithmetic
