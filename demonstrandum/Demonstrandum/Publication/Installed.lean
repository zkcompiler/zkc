module

public import Demonstrandum.Publication.Services

/-!
# Each unit that a deployment uses is installed

**In whatever a catalogue means by a deployment, each unit that a use names is installed**
(`Catalogue.installed_of_assembly`), beside whichever other units: what the unit is written over is
declared there, the unit is one of the library's, and its services stand among those of the assembly
(`PlacedUnit.Installed`). So a theorem about a unit that takes this and no more holds at every
deployment that uses the unit.
-/

namespace Demonstrandum

open Quod.Datum

public section

variable {catalogue : Catalogue} {v : Vocabulary} {a : Assembly v} {choices : DeploymentChoices}
  {capacity : Nat}

/-- **A unit is installed in an assembly**: what it is written over is declared there, the unit is
one of the library's at its carriers, and its services stand there side by side. -/
structure PlacedUnit.Installed (placed : PlacedUnit) (a : Assembly v) : Prop where
  holds : v.holds placed.declarations.fragment = true
  supplied : ∃ held, placed.spec a.library.carrier held ∈ a.library.units
  answers : ∃ services, placed.services a.library.interpretation = some services ∧
    services <:+: a.services

/-- A unit placed is one of the units at the carriers of all. -/
theorem PlacedUnit.spec_mem {carrier : Carriers} : {placed : List PlacedUnit} →
    (held : ∀ type ∈ PlacedUnit.supplied placed, type.carrier = carrier type.key) →
    {unit : PlacedUnit} → unit ∈ placed →
    ∃ own, unit.spec carrier own ∈ PlacedUnit.specs carrier placed held
  | [], _, _, inside => by cases inside
  | first :: rest, held, unit, inside => by
    rcases List.mem_cons.mp inside with rfl | later
    · exact ⟨_, List.mem_cons_self⟩
    · obtain ⟨own, among⟩ := PlacedUnit.spec_mem
        (fun type of => held type (List.mem_append_right _ of)) later
      exact ⟨own, List.mem_cons_of_mem _ among⟩

namespace Catalogue

/-- **In whatever a catalogue means by a deployment, each unit that a use names is installed.** -/
theorem installed_of_assembly (means : catalogue.assembly choices capacity = some ⟨v, a⟩)
    {use : UnitUse} (listed : use ∈ choices.all) :
    ∃ unit, catalogue.place capacity use = some unit ∧ unit.Installed a := by
  have valid := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (valid_of_assembly means)).1).1
  obtain ⟨placed, here, together, rfl, services, supplied, rfl⟩ := exists_together means
  obtain ⟨unit, places⟩ := List.exists_mapM_eq_some_iff.mp ⟨placed, here⟩ use listed
  have inside := (mem_placed_iff here).mpr ⟨use, listed, places⟩
  refine ⟨unit, places, ?_, PlacedUnit.spec_mem _ inside,
    PlacedUnit.services_infix supplied unit inside⟩
  have declares : (PlacedUnit.library together).declarations = placed.map (·.declarations) :=
    PlacedUnit.declarations_specs placed _
  simp only [Ownership.valid, Bool.and_eq_true] at valid
  have fits := List.all_eq_true.mp valid.1.1.1.1.2 unit.declarations
    (declares ▸ List.mem_map_of_mem inside)
  simp only [UnitData.fits, Bool.and_eq_true] at fits
  exact fits.1.1.1.1.2

end Catalogue

end

end Demonstrandum
