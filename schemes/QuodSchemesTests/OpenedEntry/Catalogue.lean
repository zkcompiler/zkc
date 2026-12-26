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

/-- What the line supplies at the key of a use, for slots of a number of bytes and seeds of a number
of slots: what the library's transport supplies, with the reader of commitments at the units that
the scheme serves. -/
def linePlaced (width capacity : Nat) (key : Key) : PlacedUnit where
  spec := Transport.entryCommitted _ width capacity served
  aligned _ := some ⟨fun _ inside => absurd inside List.not_mem_nil⟩
  services {v} I :=
    if found : v.operationInScope? (Transport.hash width capacity).key =
        some (Transport.hash width capacity) then
      some [Transport.oracle I found key (key.counted Transport.hashClass)]
    else none

/-- The meaning of the line at a use. -/
def lineMeaning (use : UnitUse) (capacity : Nat) : Option PlacedUnit :=
  match use.arguments with
  | [width] => if width = 0 then none else some (linePlaced width capacity use.key)
  | _ => none

/-- The unit of the line with commitments. It declares what the library's transport declares. -/
def lineUnit : CatalogueUnit where
  record := { Transport.record with
    name := ⟨key% "transport.commitments", 1⟩
    meaning := 0xd7bbcecf8a7b50059f91e3685b62c0be4554c0ded24eaf6e1d1b57b8866be1b0 }
  meaning := lineMeaning
  declared := by
    intro use capacity placed means
    unfold lineMeaning at means
    split at means
    · rename_i width given
      split at means <;> cases means
      simp only [Transport.record, given]
      rename_i positive
      exact ite_eq_right positive
    · cases means
  counted := by
    intro use capacity placed means v I services served
    unfold lineMeaning at means
    split at means
    · split at means <;> cases means
      simp only [linePlaced] at served
      split at served <;> cases served
      rfl
    · cases means

/-- What the tree supplies at the key of a use, for digests of a number of bytes: the hash of its
leaves and nodes, which it declares under that key, as one random function, counted under it. -/
def treePlaced (width : Nat) (key : Key) : PlacedUnit where
  spec := HashTree.entry _ key width
  aligned _ := some ⟨fun _ inside => absurd inside List.not_mem_nil⟩
  services {v} I :=
    if found : v.operationInScope? (HashTree.leafHash key width).key =
          some (HashTree.leafHash key width) ∧
        v.operationInScope? (HashTree.nodeHash key width).key =
          some (HashTree.nodeHash key width) then
      some [HashTree.oracle I found.1 found.2 key (key.counted key% "queries")]
    else none

/-- The meaning of the tree at a use: none for digests of no bytes, which are all the same. -/
def treeMeaning (use : UnitUse) (_ : Nat) : Option PlacedUnit :=
  match use.arguments with
  | [width] => if width = 0 then none else some (treePlaced width use.key)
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
      | [width] => if width = 0 then none else some (HashTree.declarations use width)
      | _ => none
    meaning := 0xc1778423ee9a211b9e2441785a00fd00e0cf773e6dd7a9739aab1ccbd410a733 }
  meaning := treeMeaning
  declared := by
    intro use capacity placed means
    unfold treeMeaning at means
    split at means
    · rename_i given
      split at means <;> cases means
      simp only [given]
      rename_i positive
      exact ite_eq_right positive
    · cases means
  counted := by
    intro use capacity placed means v I services served
    unfold treeMeaning at means
    split at means
    · split at means <;> cases means
      simp only [treePlaced] at served
      split at served <;> cases served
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
    meaning := 0x0982d50ffb169072224ef4f11449d4361f5e4d2162f7b8433d5980395b455dd6 }
  meaning := kindMeaning
  declared := by
    intro use capacity placed means
    unfold kindMeaning at means
    split at means
    · rename_i given
      cases means
      simp only [given]
    · cases means
  counted := by
    intro use capacity placed means v I services served
    unfold kindMeaning at means
    split at means
    · cases means
      cases served
      rfl
    · cases means

/-- The units of the library and the three of the opened entry. -/
def catalogue : Demonstrandum.Catalogue := QuodLibrary.catalogue ++ [lineUnit, treeUnit, kindEntry]

end

end QuodSchemesTests.OpenedEntry.Catalogue
