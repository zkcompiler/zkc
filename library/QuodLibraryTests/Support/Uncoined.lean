module

public import Demonstrandum.Statement.Sampling

/-! The sampling of an interpretation whose vocabulary declares no primitive coin type: there is
nothing to draw (`uncoined`). The digests of the hashes are primitive types of this sort. -/

namespace QuodLibraryTests

open Quod.Datum Demonstrandum

@[expose] public section

variable {v : Vocabulary}

/-- A vocabulary none of whose types is a coin type has no coin type at any key. -/
theorem no_coin (none : v.types.all (!·.coin) = true) (key : Key) : v.coinType key = false := by
  unfold Vocabulary.coinType
  split
  · next declaration found =>
    simpa using List.all_eq_true.mp none declaration (List.mem_of_find?_eq_some found)
  · rfl

/-- The sampling of an interpretation with no primitive coin type. -/
def uncoined (I : Interpretation v) (none : v.types.all (!·.coin) = true) : Sampling I :=
  ⟨fun key declared => absurd ((no_coin none key).symm.trans declared) nofun⟩

end

end QuodLibraryTests
