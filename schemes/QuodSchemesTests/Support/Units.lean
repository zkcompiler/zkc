module

public import Quod.Datum.Equality
public import Quod.Description.Least
public import Quod.Frontend.File
public import QuodLibrary.Arithmetic.Datum
public import QuodLibrary.Group.Datum
public import QuodTests.Support.DescriptionEquality
public import QuodTests.Support.SourceText

/-!
The units beside which the data of the schemes is written from their texts, records of units that
are not in the library's list, and what the tests of texts share.
-/

@[expose] public section

namespace QuodSchemesTests

open Quod.Datum Quod.Frontend QuodTests.Frontend

/-- **The units beside which the data of a scheme is written from its text**, with the records of
the library. The test of this data reads the text beside the same. -/
def textUnits : List UnitData :=
  [QuodLibrary.Arithmetic.declarations, QuodLibrary.Group.declarations]

/-- What a text reads of the record of a unit without operators: its name, its part, what it leaves
open, its settings and its classes. It reads neither what the unit declares at a use nor the digest
of its meaning. -/
def record (name : UnitName) (part : UnitPart) (opens : List Opened)
    (settings classes : List Key) : UnitRecord where
  name := name
  part := part
  opens := opens
  settings := settings
  classes := classes
  declares := fun _ _ _ => none
  meaning := 0

/-- A record of the group, with the operators that the library says. The library has no record of
it. -/
def group : UnitRecord :=
  { record QuodLibrary.Group.declarations.name .protocol [] [] [] with
    operators := QuodLibrary.Group.operators }

/-- Whether an accepted text gives these descriptions, one for each of its protocols, each side with
its least vocabulary. -/
def gives (units : List UnitData) (written : List Description) (text : List Nat)
    (records : List UnitRecord := []) : Option Bool :=
  valueOf (·.protocols.map (·.code.least) == written.map (·.least))
    (elaborateWith units text records)

end QuodSchemesTests

end
