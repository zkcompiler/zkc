module

public import QuodSchemes.OpenedEntry.Installation
public import QuodLibrary.Catalogue

/-!
# The units of the opened entry as a catalogue

The records and the meanings of the three units that the opened entry uses: the line whose readers
of deployments read one with a commitment for each kind, at the units that the scheme serves; the
hash tree, which is used under the key of the kind that it commits; and the kind of the scheme's
sequence of entries. With the units of the library they are the catalogue that its deployment is
closed at (`QuodSchemesTests.OpenedEntry.Instance`).
-/

namespace QuodSchemesTests.OpenedEntry.Catalogue

open Quod.Datum Demonstrandum QuodSchemes.OpenedEntry
open QuodLibrary

@[expose] public section

/-- The meaning of the line at a use: that of the library's transport, with the reader of
commitments at the units that the scheme serves. -/
def lineMeaning (use : UnitUse) (capacity : Nat) : Option PlacedUnit :=
  match use.arguments with
  | [width] => some {
      spec := Transport.entryCommitted _ width capacity served
      aligned := fun _ => some ⟨fun _ inside => absurd inside List.not_mem_nil⟩
      services := fun {v} I =>
        if found : v.operationInScope? (Transport.hash width capacity).key =
            some (Transport.hash width capacity) then
          some [Transport.oracle I found use.key (use.key.counted Transport.hashClass)]
        else none }
  | _ => none

/-- The unit of the line with commitments. It declares what the library's transport declares. -/
def lineUnit : CatalogueUnit where
  record := { Transport.record with
    name := ⟨key% "transport.commitments", 1⟩
    meaning := 0xe62272fac7de94571f33bee37b691441f6e4332cd493e02f04d4f1e3e75178f9 }
  meaning := lineMeaning
  declared := by
    intro use capacity placed means
    unfold lineMeaning at means
    split at means
    · rename_i width given
      cases means
      simp only [Transport.record, given]
      rfl
    · cases means

/-- The meaning of the tree at a use: the hash of its leaves and nodes, which it declares under the
key of the use, as one random function, counted under that key. -/
def treeMeaning (use : UnitUse) (_ : Nat) : Option PlacedUnit :=
  match use.arguments with
  | [width] => some {
      spec := HashTree.entry _ use.key width
      aligned := fun _ => some ⟨fun _ inside => absurd inside List.not_mem_nil⟩
      services := fun {v} I =>
        if found : v.operationInScope? (HashTree.leafHash use.key width).key =
              some (HashTree.leafHash use.key width) ∧
            v.operationInScope? (HashTree.nodeHash use.key width).key =
              some (HashTree.nodeHash use.key width) then
          some [HashTree.oracle I found.1 found.2 use.key (use.key.counted key% "queries")]
        else none }
  | _ => none

/-- The unit of the tree. -/
def treeUnit : CatalogueUnit where
  record := {
    name := ⟨HashTree.commitmentUnit.name, 1⟩
    part := .commitment
    opens := [.bytes]
    settings := [key% "digest"]
    classes := [key% "queries"]
    declares := fun use arguments _ =>
      match arguments with
      | [width] => some (HashTree.declarations use width)
      | _ => none
    meaning := 0x4b5662e9cd88e8b8e01186fe412a5c205313d2e9f3fb46e22bd43b78e3dd1e34 }
  meaning := treeMeaning
  declared := by
    intro use capacity placed means
    unfold treeMeaning at means
    split at means
    · rename_i given
      cases means
      simp only [given]
      rfl
    · cases means

/-- The meaning of the kind of the entries: it is read by the reader of a sequence. -/
def kindMeaning (use : UnitUse) (_ : Nat) : Option PlacedUnit :=
  match use.arguments with
  | [] => some {
      spec := kindUnit
      aligned := fun v =>
        if item : v.functionInScope? entries.read = some Core.sequenceItem then some ⟨by
          intro kind inside declaration found
          obtain rfl := List.mem_singleton.mp inside
          exact readersAligned (by rfl : vocabulary.kind? entries.key = some entries)
            (found.symm.trans item ▸ (by decide +kernel :
              vocabulary.functionInScope? entries.read = some Core.sequenceItem))⟩
        else none
      services := fun _ => some [] }
  | _ => none

/-- The unit of the kind of the entries. -/
def kindEntry : CatalogueUnit where
  record := {
    name := kindUnit.declarations.name
    part := .protocol
    opens := []
    settings := []
    classes := []
    declares := fun _ arguments _ =>
      match arguments with
      | [] => some kindUnit.declarations
      | _ => none
    meaning := 0xab1cb675459043dd409f4f32c7da1c91621a898f4aefa0f00ce4bcbe37d65845 }
  meaning := kindMeaning
  declared := by
    intro use capacity placed means
    unfold kindMeaning at means
    split at means
    · rename_i given
      cases means
      simp only [given]
    · cases means

/-- The units of the library and the three of the opened entry. -/
def catalogue : Demonstrandum.Catalogue := QuodLibrary.catalogue ++ [lineUnit, treeUnit, kindEntry]

end

end QuodSchemesTests.OpenedEntry.Catalogue
