module

public import Demonstrandum.Statement.Catalogue

/-!
A unit that declares nothing, with two meanings that differ at a capacity of nothing, and a
catalogue of each beside one record. The record has the hash of the first meaning
(`DemonstrandumTests.Statement.Catalogue`).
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

/-- The record of the unit, with the hash of `meaning`. -/
def record : UnitRecord :=
  ⟨nothing.name, .protocol, [], [], [], fun _ _ _ => some nothing, 15933690546360860835⟩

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

end

end DemonstrandumTests.Support.Catalogue
