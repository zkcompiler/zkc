module

public import Quod.Datum.Core
public import Quod.Datum.Unit

/-!
# An entry opened: the kind of its oracle message

The prover commits to a vector of four naturals by one oracle message of a kind of fixed vectors
(`entries`), which is asked at a position and answered by the natural there. A text declares no
kind, so this one is said here, as declarations under a name (`declared`) that the text beside this
module uses. It is no unit of a deployment. The text deploys the scheme with the library's transport
and its tree of hashes, and the commitment of the deployment holds the kind.
-/

namespace QuodSchemes.OpenedEntry

open Quod.Datum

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

/-- The declarations that the text uses: the kind, under a name and a version. -/
def declared : UnitData :=
  ⟨⟨key% "entries", 1⟩, ⟨[], [], [], [entries]⟩, ⟨[], [], [], [entries]⟩⟩

end

end QuodSchemes.OpenedEntry
