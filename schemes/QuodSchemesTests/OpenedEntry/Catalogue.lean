module

public import QuodSchemes.OpenedEntry.Spec.Units
public import QuodLibrary.Catalogue

/-!
# The kind of the opened entry in a catalogue

The meaning of the unit that declares the kind of the opened entry, with the record that the scheme
says: its declaration and nothing beside, since the kind is read by a function of the core. With the
units of the library it is the catalogue that the deployment of the scheme is closed at
(`QuodSchemesTests.OpenedEntry.Instance`).
-/

namespace QuodSchemesTests.OpenedEntry.Catalogue

open Quod.Datum Demonstrandum QuodSchemes.OpenedEntry

@[expose] public section

/-- The meaning of the kind of the entries: what the unit declares. -/
def kindMeaning (use : UnitUse) (_ : Nat) : Option PlacedUnit :=
  match use.arguments with
  | [] => some {
      declarations := kindUnit.declarations
      functions := fun _ _ => ()
      services := fun _ => some [] }
  | _ => none

/-- The unit of the kind of the entries. -/
def kindEntry : CatalogueUnit where
  record := { kindRecord with
    meaning := 0x64afc194867e1d59dfb783a56c9d1792a65aa5be17c480b04a9615413b7f4d5a }
  meaning := kindMeaning
  lawful use _ _ means := by
    unfold kindMeaning at means
    split at means <;> cases means
    next given =>
      exact .of_functions (by simp only [kindRecord, given]) rfl rfl (fun _ => rfl) rfl rfl

/-- The units of the library and the kind of the opened entry. -/
def catalogue : Demonstrandum.Catalogue := QuodLibrary.catalogue ++ [kindEntry]

end

end QuodSchemesTests.OpenedEntry.Catalogue
