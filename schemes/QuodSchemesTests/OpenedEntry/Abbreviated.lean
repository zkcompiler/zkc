module

public meta import DemonstrandumTests.Support.Published
public import QuodSchemesTests.OpenedEntry.Published

/-!
# Published statements under other names

Three declarations that say a published statement, for the theorems of
`QuodSchemesTests.OpenedEntry.Unreleased`: a definition that another module can unfold, a
structure, and a definition whose body this module keeps to itself.
-/

namespace QuodSchemesTests.OpenedEntry.Abbreviated

open Demonstrandum Quod.Datum
open QuodSchemes.OpenedEntry.Published (sound_opening)
open QuodSchemesTests.OpenedEntry.Published (Zeros vectorOf bound)

@[expose] public section

/-- What the published theorem of soundness says. -/
def Rejects : Prop := Sound QuodLibrary.catalogue (digest_of% sound_opening)
  plainCarriers .bool vectorOf Zeros bound

/-- The same as a field. -/
structure Checked : Prop where
  rejects : Rejects

end

public section

/-- The same, with a body that no other module sees. -/
def Kept : Prop := Rejects

theorem kept : Kept := sound_opening

end

end QuodSchemesTests.OpenedEntry.Abbreviated
