module

public import Quod.Store.Programs

/-!
# Synthetic names and entries for stores with a protocol root
-/

namespace QuodTests.ProtocolStore

@[expose] public section

open Quod.Datum

def name (s : String) : Digest := .of "protocol" s.toUTF8.data.toList
def raw (s : String) : Digest := name ("open " ++ s)
def edge (s : String) (args : List Size := []) : Filler := ⟨name s, args⟩
def entry := name "main"

def instanceOf (s : String) (slots : List Filler := []) (protocols : List Filler := [])
    (families : List Ty := []) (bindings : List (List OperationKey) := [])
    (packages : List Filler := []) : Digest × Item :=
  (name s, .linked ⟨raw s, 0, families, bindings, slots, packages, protocols⟩)

def item (s : String) (d : Def) (slots : List Filler := []) : List (Digest × Item) :=
  [instanceOf s slots, (raw s, .definition d)]


/-- Install a description with at most one ordinary helper. -/
def small (d : Description) (helper : Option Def := none) : Store :=
  ⟨[instanceOf "main" (helper.toList.map fun _ => edge "check"), (raw "main", .description d)] ++
    helper.toList.flatMap (item "check" ·)⟩

end

end QuodTests.ProtocolStore
