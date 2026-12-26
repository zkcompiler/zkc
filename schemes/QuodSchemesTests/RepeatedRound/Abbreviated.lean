module

public import QuodSchemes.RepeatedRound.Published
public meta import DemonstrandumTests.Support.Published

/-!
# Published statements under other names

Three declarations that say a published statement, for the theorems of
`QuodSchemesTests.RepeatedRound.Unreleased`: a definition that another module can unfold, a
structure, and a definition whose body this module keeps to itself.
-/

namespace QuodSchemesTests.RepeatedRound.Abbreviated

open Demonstrandum Quod.Datum
open QuodSchemes.RepeatedRound.Published (sound_bytes)

@[expose] public section

/-- What the published theorem of soundness says. -/
def Rejects : Prop := Sound QuodLibrary.catalogue (digest_of% sound_bytes)
  plainCarriers .bool (.bounded 256) (fun claim _ => claim = true)
  fun budget => (budget key% "line.queries" + 2) * (17 / 16 * (1 / 256))

/-- The same as a field. -/
structure Checked : Prop where
  rejects : Rejects

end

public section

/-- The same, with a body that no other module sees. -/
def Kept : Prop := Rejects

theorem kept : Kept := sound_bytes

end

end QuodSchemesTests.RepeatedRound.Abbreviated
