module

public meta import DemonstrandumTests.Support.Published
public import QuodSchemesTests.OpenedEntry.Published

/-!
# What the list of the published theorems does not see

Theorems that are true of the instance of `QuodSchemes.OpenedEntry.Published`, and that the list
neither has nor refuses (`QuodSchemesTests.Support.Releases`). Two name neither of the two published
forms: one is about the instance in hand, and one writes out what a form says. The third is in the
form, and this module keeps it to itself. So a release says of its theorems that they are published,
and not that no other theorem speaks of its instance.
-/

namespace QuodSchemesTests.OpenedEntry.Unlisted

open Demonstrandum Quod.Datum QuodSchemes.OpenedEntry
open QuodSchemes.OpenedEntry.Published (sound sound_opening)
open QuodSchemesTests.OpenedEntry.Published (Zeros vectorOf bound)

public section

/-- A statement about the instance in hand, which names no digest. -/
theorem in_hand :
    deployed.Sound QuodLibrary.catalogue plainCarriers .bool vectorOf Zeros bound :=
  sound

/-- What the published theorem of soundness says, written out. -/
theorem written_out : ∃ whole : Quod.Datum.Instance, whole.digest = digest_of% sound_opening ∧
    whole.Sound QuodLibrary.catalogue plainCarriers .bool vectorOf Zeros bound :=
  sound_opening

/-- The published theorem again, for this module alone. -/
private theorem kept : Sound QuodLibrary.catalogue (digest_of% sound_opening)
    plainCarriers .bool vectorOf Zeros bound :=
  sound_opening

end

end QuodSchemesTests.OpenedEntry.Unlisted
