module

public import Demonstrandum.Statement.Ownership
public import QuodLibrary.HashTree.Datum
public import QuodLibrary.Transport.Datum

/-!
# An entry opened: the kind of its oracle message, and the units that it is deployed with

The prover commits to a vector of four naturals by one oracle message of a kind of fixed vectors
(`entries`), which is asked at a position and answered by the natural there. A text declares no
kind: this one is what the scheme's own unit declares (`kindUnit`), and the text beside this module
uses it.

The text deploys the scheme with three units that the library's list does not have: the line whose
readers read a deployment with commitments, the tree of hashes as a commitment, and the unit of the
kind. Their records are here (`lineRecord`, `treeRecord`, `kindRecord`). A text is read beside them,
and a catalogue that has the three units takes them, each with the digest of its unit's meaning,
which is zero here.
-/

namespace QuodSchemes.OpenedEntry

open Demonstrandum Quod.Datum

@[expose] public section

/-! ## The kind -/

/-- The length of the vector committed. -/
def length : Nat := 4

/-- **The kind of the oracle message**: a fixed vector of four naturals, asked at a position below
its length and answered by the natural there. -/
def entries : KindDecl where
  key := key% "entries"
  statics := ⟨0, []⟩
  payload := .sequence .nat (.literal length)
  index := .bounded (.literal length)
  answer := .nat
  read := Core.sequenceItem.key
  readArgs := ⟨[.literal length], [.nat]⟩

/-- The unit of the kind, which declares it and gives no function. -/
def kindUnit : UnitSpec (fun _ => Unit) where
  declarations := ⟨⟨key% "entries", 1⟩, ⟨[], [], [], [entries]⟩, ⟨[], [], [], [entries]⟩⟩
  functions := ()

/-! ## The records of the units -/

/-- The line whose readers read a deployment with a commitment for each kind. A use names the bytes
of a slot, and it declares what the library's transport does. -/
def lineRecord : UnitRecord :=
  { QuodLibrary.Transport.record with name := ⟨key% "transport.commitments", 1⟩, meaning := 0 }

/-- The tree of hashes as a commitment. A use names the bytes of a digest, and it declares the
hashes of the leaves and of the nodes under its key. -/
def treeRecord : UnitRecord where
  name := ⟨QuodLibrary.HashTree.commitmentUnit.name, 1⟩
  part := .commitment
  opens := [.bytes]
  settings := [key% "digest"]
  classes := [key% "queries"]
  declares := fun use arguments _ =>
    match arguments with
    | [width] => if width = 0 then none else some (QuodLibrary.HashTree.declarations use width)
    | _ => none
  meaning := 0

/-- The unit of the kind. -/
def kindRecord : UnitRecord where
  name := kindUnit.declarations.name
  part := .protocol
  opens := []
  settings := []
  classes := []
  declares := fun _ arguments _ =>
    match arguments with
    | [] => some kindUnit.declarations
    | _ => none
  meaning := 0

end

end QuodSchemes.OpenedEntry
