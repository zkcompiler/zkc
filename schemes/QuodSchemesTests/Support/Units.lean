module

public import Quod.Frontend.File
public import QuodLibrary.Catalogue.Datum
public import QuodLibrary.Group.Datum
public import QuodLibrary.Hash.Datum
public import QuodLibrary.MessageHash.Datum
public import QuodLibrary.PrimeGroup.Datum
public import QuodTests.Support.DescriptionEquality
public import QuodTests.Support.SourceText
import QuodTests.Support.KernelRfl

/-!
The units and the records beside which the texts of the schemes are read, among them the records of
two units that are not in the library's list. The tests of the texts compare definitions and
descriptions, by the equality that is imported here.
-/

@[expose] public section

namespace QuodSchemesTests

open Quod.Datum Quod.Frontend QuodTests.Frontend

/-- **The units beside which the text of a scheme is read**, with the records of `textRecords`.
`just data` and `just path` read it beside the two lists, and so do the tests of its data. -/
def textUnits : List UnitData :=
  [QuodLibrary.Arithmetic.declarations, QuodLibrary.Group.declarations,
    QuodLibrary.PrimeGroup.declarations, QuodLibrary.Hash.declarations,
    QuodLibrary.MessageHash.declarations]

/-- A record of the group, with the operators that the library says. The library has no record of
it. A text reads neither what a unit declares at a use nor the digest of its meaning, and this
record says neither. -/
def group : UnitRecord where
  name := QuodLibrary.Group.declarations.name
  part := .protocol
  opens := []
  settings := []
  operators := QuodLibrary.Group.operators
  classes := []
  declares := fun _ _ _ => none
  meaning := 0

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

/-- **Each function that a unit of the library owns has a value at all arguments**, whatever a use
gives the unit: none is declared to have a domain. -/
example (record : UnitRecord) (listed : record ∈ QuodLibrary.records) (key : Key)
    (arguments : List Nat) (capacity : Nat) (unit : UnitData)
    (declared : record.declares key arguments capacity = some unit) :
    (unit.owned.functions.all (!·.guarded)) = true := by
  simp only [QuodLibrary.records, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [QuodLibrary.Transport.record, QuodLibrary.Arithmetic.record,
      QuodLibrary.PrimeGroup.record, QuodLibrary.HashTree.record, QuodLibrary.Flat.record,
      QuodLibrary.Clear.record, Option.map_eq_some_iff] at declared
  all_goals first
    | obtain ⟨_, -, rfl⟩ := declared; rfl
    | repeat' split at declared
      all_goals first | (cases declared; rfl) | cases declared

/-- So it is with the units beside which a text is read, of which three are in no catalogue. -/
example : (textUnits.all fun unit => unit.owned.functions.all (!·.guarded)) = true := by kernel_rfl

/-- The settings and the classes of queries of each record have different names, so a deployment of
a text can use each unit. -/
example : (textRecords.all fun record => decide (record.settings ++ record.classes).Nodup) =
    true := by kernel_rfl

/-- It is not so with an operator for a function that the unit does not own, or for one of a single
value, nor with a record of operators whose unit is not listed. -/
example :
    let others := [key% "nowhere", key% "group.add", key% "field.inv", key% "field.of"]
    (key% "field.sub" :: others).map (fun function => operated textUnits
        { QuodLibrary.Arithmetic.record with operators := [(.plus, function)] }) =
      true :: List.replicate 4 false ∧ operated [] group = false := by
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

end QuodSchemesTests

end
