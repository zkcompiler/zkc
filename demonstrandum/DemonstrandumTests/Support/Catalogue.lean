module

public import Demonstrandum.Statement.Catalogue
public import QuodTests.Support.Deployment

/-!
Units that declare nothing, for the test of the command that compares the number in a unit's record
with the digest of its meaning (`DemonstrandumTests.Statement.Catalogue`).

- `meaning` and `other` are two declarations; the record has the digest of the first.
- `near` and `far` differ in one numeral alone, by `2 ^ 64`; `line` and `zone` differ in one key
  alone, before its last eight bytes. The record of each has the digest of the first of its pair, and
  no name of a declaration tells the two apart.
- `overUnseen` is stated over a declaration whose body no other module sees, and `overTests` over one
  of the tests of the compiler, which are no library of units.
-/

namespace DemonstrandumTests.Support.Catalogue

open Demonstrandum Quod.Datum

@[expose] public section

/-- What the unit declares: nothing. -/
def nothing : UnitData := ⟨⟨key% "nothing", 1⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩

/-- What the unit supplies. -/
def supplied : PlacedUnit where
  spec := { declarations := nothing, functions := () }
  aligned := fun _ => some ⟨fun _ inside => absurd inside (by simp [nothing])⟩
  services := fun _ => some []

/-- The record of a unit that declares nothing, with a number as the digest of its meaning. -/
def recordOf (meaning : Nat) : UnitRecord :=
  ⟨nothing.name, .protocol, [], [], [], fun _ _ _ => some nothing, meaning⟩

/-- The record with the digest of `meaning`. -/
def record : UnitRecord :=
  recordOf 0xcfef4b8f3cdfdff6e33c6aaf005208aa51c94c05e26e062bfdea285868f930f6

/-- The meaning of the unit. -/
def meaning (_ : UnitUse) (_ : Nat) : Option PlacedUnit := some supplied

/-- Another meaning: none at a capacity of nothing. -/
def other (_ : UnitUse) (capacity : Nat) : Option PlacedUnit :=
  if capacity = 0 then none else some supplied

/-- The unit with the meaning that its record has the hash of. -/
def recorded : CatalogueUnit := ⟨record, meaning, by rintro _ _ _ ⟨⟩; rfl⟩

/-- The unit with the other meaning beside the same record. -/
def changed : CatalogueUnit := ⟨record, other, by
  intro _ capacity _ means
  unfold other at means
  split at means <;> cases means
  rfl⟩

def right : Demonstrandum.Catalogue := [recorded]
def wrong : Demonstrandum.Catalogue := [recorded, changed]

/-- A unit whose meaning supplies nothing at some uses and capacities. -/
def guarded (meaning : Nat) (out : UnitUse → Nat → Bool) : CatalogueUnit :=
  ⟨recordOf meaning, fun use capacity => if out use capacity then none else some supplied, by
    intro use capacity _ means
    split at means <;> cases means
    rfl⟩

/-- The digest of the meaning of `near`. -/
def nearDigest : Nat := 0x12c0db7b3e1aaa94b36d45246d2819ffe642d20d92deb34f63061fb05ca59df5

def near : CatalogueUnit := guarded nearDigest fun _ capacity => capacity == 5
def far : CatalogueUnit := guarded nearDigest fun _ capacity => capacity == 18446744073709551621

/-- The digest of the meaning of `line`. -/
def lineDigest : Nat := 0x81a426b6cfa5dc779a84cbf24484af731e9faae66a30d770cfa5f0e622e8e137

def line : CatalogueUnit := guarded lineDigest fun use _ => use.key == key% "line.bytes"
def zone : CatalogueUnit := guarded lineDigest fun use _ => use.key == key% "zone.bytes"

def firsts : Demonstrandum.Catalogue := [near, line]
def justFar : Demonstrandum.Catalogue := [far]
def justZone : Demonstrandum.Catalogue := [zone]

/-- Whether a capacity is one, in a body that this module does not publish. -/
@[no_expose] def single (capacity : Nat) : Bool := capacity == 1

def overUnseen : CatalogueUnit := guarded 0 fun _ capacity => single capacity
def overTests : CatalogueUnit := guarded 0 fun _ capacity =>
  capacity == QuodTests.Deployment.byteVocabulary.operations.length

def unseen : Demonstrandum.Catalogue := [overUnseen]
def uncovered : Demonstrandum.Catalogue := [overTests]

end

end DemonstrandumTests.Support.Catalogue
