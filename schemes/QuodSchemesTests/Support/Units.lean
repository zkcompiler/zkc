module

public import Quod.Datum.Equality
public import Quod.Description.Least
public import Quod.Frontend.File
public import QuodLibrary.Catalogue.Datum
public import QuodLibrary.Group.Datum
public import QuodLibrary.Hash.Datum
public import QuodLibrary.MessageHash.Datum
public import QuodTests.Support.DescriptionEquality
public import QuodTests.Support.SourceText
import QuodTests.Support.KernelRfl

/-!
The units and the records beside which the texts of the schemes are read, records of units that are
not in the library's list, and what the tests of texts share.
-/

@[expose] public section

namespace QuodSchemesTests

open Quod.Datum Quod.Frontend QuodTests.Frontend

/-- **The units beside which the text of a scheme is read**, with the records of `textRecords`.
`just data` and `just path` read it beside the two lists, and so do the tests of its data. -/
def textUnits : List UnitData :=
  [QuodLibrary.Arithmetic.declarations, QuodLibrary.Group.declarations,
    QuodLibrary.Hash.declarations, QuodLibrary.MessageHash.declarations]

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

/-- **The records beside which the text of a scheme is read**: those of the library, and that of the
group, without which a text that uses the group would have none of its operators. -/
def textRecords : List UnitRecord := QuodLibrary.records ++ [group]

/-- Whether each operator that a record says stands for a function that the unit of its name owns,
of two values and with no static argument. The reader asks this of a unit that a text uses. -/
def operated (units : List UnitData) (record : UnitRecord) : Bool :=
  record.operators.isEmpty || (units.find? (·.name = record.name)).any fun unit =>
    record.operators.all fun (operator, function) => (meaning? unit operator function).isSome

/-- **So it is with every record beside which a text is read**, whether a text uses the unit or
not. -/
example : textRecords.all (operated textUnits) = true := by kernel_rfl

/-- It is not so with an operator for a function that the unit does not own, or for one of a single
value, nor with a record of operators whose unit is not listed. -/
example : [key% "nowhere", key% "field.inv", key% "group.add"].map (fun function =>
    operated textUnits { group with operators := [(.plus, function)] }) =
      [false, false, true] ∧ operated [] group = false := by
  constructor <;> kernel_rfl

/-- Nor is it so with a function of two values that takes static arguments, as that of the transport
which reads a slot of a seed at two naturals. -/
example :
    let transport := QuodLibrary.Transport.declarations 64 1
    (transport.owned.functions.find? (·.key = key% "seed.slot")).map
        (fun slot => (slot.statics, slot.parameters.length)) = some (⟨2, []⟩, 2) ∧
      operated [transport] { group with
        name := transport.name, operators := [(.plus, key% "seed.slot")] } = false := by
  constructor <;> kernel_rfl

/-- Whether an accepted text gives these descriptions, one for each of its protocols, each side with
its least vocabulary. -/
def gives (units : List UnitData) (written : List Description) (text : List Nat) : Option Bool :=
  valueOf (·.protocols.map (·.code.least) == written.map (·.least)) (elaborateWith units text)

end QuodSchemesTests

end
