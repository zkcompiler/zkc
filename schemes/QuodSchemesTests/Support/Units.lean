module

public import Quod.Frontend.File
public import QuodLibrary.Arithmetic.Datum
public import QuodLibrary.Group.Datum
public import QuodTests.Support.DescriptionEquality
public import QuodTests.Support.SourceText

/-!
The operators of the units that the texts of the schemes use, the records of the units that their
deployments use, and what the tests of those texts share.
-/

@[expose] public section

deriving instance DecidableEq for Quod.Datum.Error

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

/-- What a text reads of the record of a unit: its name, its part, what it leaves open, its settings
and its classes. It reads neither what the unit declares at a use nor the digest of its meaning. -/
def record (name : UnitName) (part : UnitPart) (opens : List Opened)
    (settings classes : List Key) : UnitRecord where
  name := name
  part := part
  opens := opens
  settings := settings
  classes := classes
  declares := fun _ _ _ => none
  meaning := 0

/-- The transport of a line. -/
def transport : UnitRecord :=
  record ⟨key% "transport", 1⟩ .transport [.bytes] [key% "slot"] [key% "queries"]

/-- Whether an accepted text gives these descriptions, one for each of its protocols. -/
def gives (units : List TextUnit) (written : List Description) (text : List Nat) : Option Bool :=
  valueOf (·.protocols.map (·.code) == written) (elaborateWith units text)

end QuodSchemesTests

end
