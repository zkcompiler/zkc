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
  aligned := fun _ => some ⟨fun _ inside => absurd inside (by simp [nothing])⟩
  services := fun _ => some []

/-- The record of a unit that declares nothing, with a digest of its meaning. -/
def recordOf (meaning : DigestNumber) : UnitRecord :=
  ⟨nothing.name, .protocol, [], [], [], [], fun _ _ _ => some nothing, meaning⟩

/-- The record with the digest of `meaning`. -/
def record : UnitRecord :=
  recordOf 0xbb1e6acfd6d993a80f13f4bf89202ac37d2e58fe48db237e0299eeddf767953e

/-- The meaning of the unit. -/
def meaning (_ : UnitUse) (_ : Nat) : Option PlacedUnit := some supplied

/-- Another meaning: none at a capacity of nothing. -/
def other (_ : UnitUse) (capacity : Nat) : Option PlacedUnit :=
  if capacity = 0 then none else some supplied

/-- The unit with the meaning that its record has the digest of. -/
def recorded : CatalogueUnit :=
  ⟨record, meaning, by rintro _ _ _ ⟨⟩; rfl, by rintro _ _ _ ⟨⟩ _ _ _ ⟨⟩; rfl⟩

/-- The unit with the other meaning beside the same record. -/
def changed : CatalogueUnit where
  record := record
  meaning := other
  declared := by
    intro _ capacity _ means
    unfold other at means
    split at means <;> cases means
    rfl
  counted := by
    intro _ capacity _ means _ _ _ served
    unfold other at means
    split at means <;> cases means
    cases served
    rfl

def right : Demonstrandum.Catalogue := [recorded]
def wrong : Demonstrandum.Catalogue := [recorded, changed]

/-- A unit whose meaning supplies nothing at some uses and capacities. -/
def guarded (meaning : DigestNumber) (out : UnitUse → Nat → Bool) : CatalogueUnit where
  record := recordOf meaning
  meaning := fun use capacity => if out use capacity then none else some supplied
  declared := by
    intro use capacity _ means
    split at means <;> cases means
    rfl
  counted := by
    intro use capacity _ means _ _ _ served
    split at means <;> cases means
    cases served
    rfl

/-- The digest of the meaning of `near`. -/
def nearDigest : DigestNumber := 0x70816d894a3e2108350db6abf8d578dfb3d4089abca2d1a041b2e9b57dd6960c

def near : CatalogueUnit := guarded nearDigest fun _ capacity => capacity == 5
def far : CatalogueUnit := guarded nearDigest fun _ capacity => capacity == 18446744073709551621
def high : CatalogueUnit := guarded (nearDigest + 2 ^ 64) fun _ capacity => capacity == 5

/-- The digest of the meaning of `line`. -/
def lineDigest : DigestNumber := 0x99da070af4b7e58174e816a7b9ecb2a79f301cbc627166ccda9c0979e634f9f9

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
