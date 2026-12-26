module

public import Quod.Description.Least
public import Quod.Frontend.File
public import QuodLibrary.Arithmetic.Datum
public import QuodLibrary.Group.Datum
public import QuodTests.Support.DescriptionEquality
public import QuodTests.Support.SourceText

/-!
The operators of the units that the texts of the schemes use, records of units that are not in the
library's list, and what the tests of those texts share.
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

/-- **The units whose operators a text of a scheme uses.** The data of a scheme is written from its
text beside these, and the test of this data reads the text beside them. -/
def textUnits : List TextUnit := [arithmetic, group]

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

/-- Whether an accepted text gives these descriptions, one for each of its protocols, each side with
its least vocabulary. -/
def gives (units : List TextUnit) (written : List Description) (text : List Nat) : Option Bool :=
  valueOf (·.protocols.map (·.code.least) == written.map (·.least)) (elaborateWith units text)

end QuodSchemesTests

end
