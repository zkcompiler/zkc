module

public import Demonstrandum.Statement.Ownership
public import Quod.Datum.Unit

/-!
# An entry opened: the kind of its oracle message

The prover commits to a vector of four naturals by one oracle message of a kind of fixed vectors
(`entries`), which is asked at a position and answered by the natural there. Closing a deployment
goes by the kinds that its units declare, so a unit of the scheme's own declares this one
(`kindUnit`), and the text beside this module uses the unit.

The text deploys the scheme with the library's transport, its tree of hashes and this unit. The
library has no record of it, so its record is here (`kindRecord`): the text is read beside it, and a
catalogue that has the unit takes it, with the digest of the unit's meaning, which is zero here.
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

/-- The record of the unit of the kind, which takes no arguments. -/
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
