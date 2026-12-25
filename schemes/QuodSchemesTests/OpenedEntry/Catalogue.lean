module

public import QuodSchemes.OpenedEntry.Installation
public import QuodLibrary.Catalogue

/-!
# The units of the opened entry as a catalogue

The records and the meanings of the two units that the opened entry uses beside the transport: the
hash tree, at a width of digests, the slot of the line, and the handles and openings of its reader,
and the kind of its sequence of entries. With the units of the library they are the catalogue that
its deployment is closed at (`QuodSchemesTests.OpenedEntry.Instance`).
-/

namespace QuodSchemesTests.OpenedEntry.Catalogue

open Quod.Datum Demonstrandum QuodSchemes.OpenedEntry
open QuodLibrary

@[expose] public section

/-- The meaning of the tree at a use: its functions, and the hash of its leaves and nodes as one
random function, counted under the key of the use. -/
def treeMeaning (use : UnitUse) (capacity : Nat) : Option PlacedUnit :=
  match use.arguments with
  | [width, slot, handles, openings] => some {
      declarations := Tree.declarations width
      spec := fun carrier _ => Tree.entryWithReader carrier width slot capacity handles openings
      aligned := fun _ => some ⟨fun _ inside => absurd inside List.not_mem_nil⟩
      services := fun {v} I =>
        if found : v.operationInScope? (Tree.leafHash width).key = some (Tree.leafHash width) ∧
            v.operationInScope? (Tree.nodeHash width).key = some (Tree.nodeHash width) then
          some [Tree.oracle I found.1 found.2 use.key (use.key.counted key% "queries")]
        else none }
  | _ => none

/-- The unit of the tree. -/
def treeUnit : CatalogueUnit where
  record := {
    name := (Tree.declarations 0).name
    part := .commitment
    opens := [.bytes]
    settings := [key% "digest", key% "slot", key% "handles", key% "openings"]
    classes := [key% "queries"]
    declares := fun _ arguments _ =>
      match arguments with
      | [width, _, _, _] => some (Tree.declarations width)
      | _ => none
    meaning := 0xa456a954324f9c3bbb2263ba48de68275062dcac4790b2b5f54ae55e725cea71 }
  meaning := treeMeaning
  declared := by
    intro use capacity placed means
    unfold treeMeaning at means
    split at means
    · rename_i given
      cases means
      simp only [given]
    · cases means
  counted := by
    intro use capacity placed means v I services served
    unfold treeMeaning at means
    split at means
    · cases means
      simp only at served
      split at served <;> cases served
      rfl
    · cases means

/-- The meaning of the kind of the entries: it is read by the reader of a sequence. -/
def kindMeaning (use : UnitUse) (_ : Nat) : Option PlacedUnit :=
  match use.arguments with
  | [] => some {
      declarations := kindUnit.declarations
      spec := fun _ _ => { declarations := kindUnit.declarations, functions := () }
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
    meaning := 0xddf173cc1f7e78e3a30bec8ed989524c3e8947078c74e1f01e0c242f789604e8 }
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

/-- The units of the library and the two of the opened entry. -/
def catalogue : Demonstrandum.Catalogue := QuodLibrary.catalogue ++ [treeUnit, kindEntry]

end

end QuodSchemesTests.OpenedEntry.Catalogue
