module

public import Demonstrandum.Statement.Catalogue
public import Quod.Datum.Instance
public import QuodTests.Support.Deployment

/-!
Units that declare nothing, for the test of the command that compares the number in a unit's record
with the digest of its meaning (`DemonstrandumTests.Statement.Catalogue`).

- `meaning` and `other` are two declarations; the record has the digest of the first.
- `near` and `far` differ in one numeral alone, by `2 ^ 64`; `line` and `zone` differ in one key
  alone, before its last eight bytes. The record of each has the digest of the first of its pair,
  and no name of a declaration tells the two apart. `high` has the meaning of `near`, and a number
  that is greater than its digest by `2 ^ 64`.
- `overUnseen` is stated over a declaration whose body no other module sees, `overTests` over one of
  the tests of the compiler, which are no library of units, and `overLevel` over a universe level
  that a catalogue does not determine.
- `empty` has no unit. No other module sees the units of `partly` after the first, the unit of
  `closed`, or the number in the record of `unnumbered`.

`ofLanguage` names the number of the language, for the test of the command that reports it.
-/

namespace DemonstrandumTests.Support.Catalogue

open Demonstrandum Quod.Datum

@[expose] public section

/-- What the unit declares: nothing. -/
def nothing : UnitData := ⟨⟨key% "nothing", 1⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩

/-- What the unit supplies. -/
def supplied : PlacedUnit where
  declarations := nothing
  spec _ _ := { declarations := nothing, functions := () }
  services := fun _ => some []

/-- The record of a unit that declares nothing, with a digest of its meaning. -/
def recordOf (meaning : DigestNumber) : UnitRecord :=
  ⟨nothing.name, .protocol, [], [], [], [], fun _ _ _ => some nothing, meaning⟩

/-- What the unit supplies is what is asked beside its record, at every use and capacity. -/
theorem lawful (meaning : DigestNumber) (use : UnitUse) (capacity : Nat) :
    supplied.Lawful (recordOf meaning) use capacity :=
  .of_functions rfl rfl rfl (fun _ => rfl) rfl rfl

/-- The record with the digest of `meaning`. -/
def record : UnitRecord :=
  recordOf 0xd468b49d9cc9260ece18a68c1cd8cec2701bf585e6f34fb122b7ba2cf49fba51

/-- The meaning of the unit. -/
def meaning (_ : UnitUse) (_ : Nat) : Option PlacedUnit := some supplied

/-- Another meaning: none at a capacity of nothing. -/
def other (_ : UnitUse) (capacity : Nat) : Option PlacedUnit :=
  if capacity = 0 then none else some supplied

/-- The unit with the meaning that its record has the digest of. -/
def recorded : CatalogueUnit := ⟨record, meaning, by rintro _ _ _ ⟨⟩; exact lawful ..⟩

/-- The unit with the other meaning beside the same record. -/
def changed : CatalogueUnit where
  record := record
  meaning := other
  lawful := by
    intro _ _ _ means
    unfold other at means
    split at means <;> cases means
    exact lawful ..

def right : Demonstrandum.Catalogue := [recorded]
def wrong : Demonstrandum.Catalogue := [recorded, changed]

/-- A unit whose meaning supplies nothing at some uses and capacities. -/
def guarded (meaning : DigestNumber) (out : UnitUse → Nat → Bool) : CatalogueUnit where
  record := recordOf meaning
  meaning := fun use capacity => if out use capacity then none else some supplied
  lawful := by
    intro _ _ _ means
    split at means <;> cases means
    exact lawful ..

/-- The digest of the meaning of `near`. -/
def nearDigest : DigestNumber := 0x94bb9eb5f7771d500a22fc220deeb4bc007b6c82d13aa3fa1d106f0cb1db2f30

def near : CatalogueUnit := guarded nearDigest fun _ capacity => capacity == 5
def far : CatalogueUnit := guarded nearDigest fun _ capacity => capacity == 18446744073709551621
def high : CatalogueUnit := guarded (nearDigest + 2 ^ 64) fun _ capacity => capacity == 5

/-- The digest of the meaning of `line`. -/
def lineDigest : DigestNumber := 0x826f2d7ac565fa296fef21ab6781bda79327d820d50dd374362990e7eff46f3e

def line : CatalogueUnit := guarded lineDigest fun use _ => use.key == key% "line.bytes"
def zone : CatalogueUnit := guarded lineDigest fun use _ => use.key == key% "zone.bytes"

def firsts : Demonstrandum.Catalogue := [near, line]
def justFar : Demonstrandum.Catalogue := [far]
def justHigh : Demonstrandum.Catalogue := [high]
def justZone : Demonstrandum.Catalogue := [zone]

/-- Whether a capacity is one, in a body that this module does not publish. -/
@[no_expose] def single (capacity : Nat) : Bool := capacity == 1

def overUnseen : CatalogueUnit := guarded 0 fun _ capacity => single capacity
def overTests : CatalogueUnit := guarded 0 fun _ capacity =>
  capacity == QuodTests.Deployment.byteVocabulary.operations.length

/-- A unit whose meaning has a universe level of its own. -/
def overLevel.{level} : CatalogueUnit := guarded 0 fun _ capacity =>
  (fun _ : PUnit.{level} => capacity == 1) ⟨⟩

/-- Units, one unit and a number, in bodies that this module does not publish. -/
@[no_expose] def further : Demonstrandum.Catalogue := [changed]
@[no_expose] def shut : CatalogueUnit := changed
@[no_expose] def number : DigestNumber := nearDigest

def empty : Demonstrandum.Catalogue := []
def partly : Demonstrandum.Catalogue := recorded :: further
def closed : Demonstrandum.Catalogue := [shut]
def unnumbered : Demonstrandum.Catalogue := [guarded number fun _ capacity => capacity == 5]

def unseen : Demonstrandum.Catalogue := [overUnseen]
def uncovered : Demonstrandum.Catalogue := [overTests]
def undetermined.{level} : Demonstrandum.Catalogue := [overLevel.{level}]

/-- The number of the language, by a name of the tests. -/
def ofLanguage : Nat := languageVersion

end

end DemonstrandumTests.Support.Catalogue
