module

public import QuodSchemes.RepeatedRound.Published
public meta import DemonstrandumTests.Support.Published

/-!
# What the list of the published theorems does not see

Theorems that are true of the instance of `QuodSchemes.RepeatedRound.Published`, and that the list
neither has nor refuses (`QuodSchemesTests.Support.Releases`). Two name neither of the two published
forms: one is about the instance in hand, and one writes out what a form says. The third is in the
form, and this module keeps it to itself. So a release says of its theorems that they are published,
and not that no other theorem speaks of its instance.
-/

namespace QuodSchemesTests.RepeatedRound.Unlisted

open Demonstrandum Quod.Datum QuodSchemes.RepeatedRound
open QuodSchemes.RepeatedRound.Published (sound sound_bytes)

public section

/-- A statement about the instance in hand, which names no digest. -/
theorem in_hand : (deployed 2 255).Sound QuodLibrary.catalogue plainCarriers .bool (.bounded 256)
    (fun claim _ => claim = true)
    fun budget => (budget key% "line.queries" + 2) * (17 / 16 * (1 / 256)) :=
  sound 2 (top := 255) (by decide) (by decide)

/-- What the published theorem of soundness says, written out. -/
theorem written_out : ∃ whole : Quod.Datum.Instance, whole.digest = digest_of% sound_bytes ∧
    whole.Sound QuodLibrary.catalogue plainCarriers .bool (.bounded 256)
      (fun claim _ => claim = true)
      fun budget => (budget key% "line.queries" + 2) * (17 / 16 * (1 / 256)) :=
  sound_bytes

/-- The published theorem again, for this module alone. -/
private theorem kept : Sound QuodLibrary.catalogue (digest_of% sound_bytes)
    plainCarriers .bool (.bounded 256) (fun claim _ => claim = true)
    fun budget => (budget key% "line.queries" + 2) * (17 / 16 * (1 / 256)) :=
  sound_bytes

end

end QuodSchemesTests.RepeatedRound.Unlisted
