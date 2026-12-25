module

public import Quod.Frontend.File
public import QuodLibrary.Arithmetic.Datum
public import QuodLibrary.Group.Datum
public import QuodTests.Support.DescriptionEquality
public import QuodTests.Support.SourceText

/-!
The operators of the units that the texts of the schemes use, and what the tests of those texts
share.
-/

@[expose] public section

namespace QuodSchemesTests

open Quod.Datum Quod.Frontend QuodTests.Frontend

/-- The field, with its sum and its product. -/
def arithmetic : TextUnit where
  declarations := QuodLibrary.Arithmetic.declarations
  operators := [(.plus, key% "field.add"), (.times, key% "field.mul")]

/-- The group, written additively, with a multiple of an element by a value of the field. -/
def group : TextUnit where
  declarations := QuodLibrary.Group.declarations
  operators := [(.minus, key% "field.sub"), (.plus, key% "group.add"),
    (.times, key% "group.scale")]

/-- Whether an accepted text gives these descriptions, one for each of its protocols. -/
def gives (units : List TextUnit) (written : List Description) (text : List Nat) : Option Bool :=
  valueOf (·.protocols.map (·.code) == written) (elaborateWith units text)

/-- Code whose header holds no vocabulary: everything that it says but what is declared around
it. -/
def bare (code : Def) : Def := { code with vocabulary := ⟨[], [], [], []⟩ }

end QuodSchemesTests

end
