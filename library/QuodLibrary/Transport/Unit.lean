module

public import QuodLibrary.Transport.Spec
public import Demonstrandum.Statement.Catalogue

/-!
# The transport in the catalogue

The record of the transport's unit and its meaning at a use. A use gives the bytes of a slot, and
the function that computes the hash of the line; the slots of a seed are the capacity of the
deployment. At a use the unit supplies its declarations with their functions, the reader of the
line, and the hash of the line as one random function, installed under the key of the use, its
queries counted under that key (`Quod.Datum.Key.counted`).
-/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum

@[expose] public section

/-- The class of the queries of the hash of the line. -/
def queries : Key := key% "queries"

/-- **The meaning of the unit** at a use and a capacity. -/
def meaning (use : UnitUse) (capacity : Nat) : Option PlacedUnit :=
  match use.arguments with
  | [width] => some {
      spec := entry _ width capacity
      aligned := fun _ => some ⟨fun _ inside => absurd inside List.not_mem_nil⟩
      services := fun {v} I =>
        if found : v.operationInScope? (hash width capacity).key = some (hash width capacity) then
          some [oracle I found use.key (use.key.counted queries)]
        else none }
  | _ => none

/-- The record of the unit. -/
def record : UnitRecord where
  name := (declarations 0 0).name
  part := .transport
  opens := [.bytes]
  settings := [key% "slot"]
  classes := [queries]
  declares := fun _ arguments capacity =>
    match arguments with
    | [width] => some (declarations width capacity)
    | _ => none
  meaning := 0xadb24073e707dde9a9811bb9441610da116c21326db0bb687ce7977e6bccec06

/-- The unit with its meaning. -/
def unit : CatalogueUnit where
  record := record
  meaning := meaning
  declared := by
    intro use capacity placed means
    unfold meaning at means
    split at means
    · rename_i width given
      cases means
      simp only [record, given]
      rfl
    · cases means

end

end QuodLibrary.Transport
