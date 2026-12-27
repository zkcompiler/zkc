module

import Demonstrandum.Semantics.Spec.Format
import Demonstrandum.Text.Meaning
import QuodSchemes.RepeatedRound.Datum
import QuodSchemesTests.Support.Units
import QuodTests.Support.SourceText
import QuodTests.Support.TextLines

/-!
# What the text of the repeated round says

The theorem has lines for the two definitions and for the relation. In a line the code that the
reader gave means what the text says: at every interpretation of the vocabulary and at all arguments
it gives the same value.

The number of rounds is any natural. The top value of a challenge is any at which the goals of the
scheme are proved: there are twenty of them, and the kernel computes the lines at each. At a top
that is a variable the size of a challenge is one sum in the text and another in the code, and the
kernel does not find the two to be the same.
-/

namespace QuodSchemesTests.RepeatedRound.Text

open Demonstrandum Demonstrandum.Text QuodSchemes.RepeatedRound

/-- The top values of a challenge at which the goals of the scheme are proved. -/
def tops : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 31, 63, 127, 255]

/-- They are all of them: these goals ask that the number of challenges is one to which a byte is
reduced. -/
theorem mem_tops {top : Nat} (fits : reduces 1 (top + 1) = true) : top ∈ tops := by
  have below : top < 256 := by
    rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp fits).2 with divides | small
    · exact Nat.le_of_dvd (by decide) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp divides))
    · exact Nat.lt_of_lt_of_le (of_decide_eq_true small) (by decide)
  exact (by decide +kernel :
    ∀ top : Fin 256, reduces 1 (top.val + 1) = true → top.val ∈ tops) ⟨top, below⟩ fits

/-- **The code means what the text says**, in the definitions and in the relation of
`repeated_round.quod`, for every number of rounds and each of these top values. -/
theorem code_as_said (count : Nat) : Says repeated_round.vocabulary textRecords
    (file_characters% "../../../QuodSchemes/RepeatedRound/repeated_round.quod")
      (⟨key% "holds", holds.linked, []⟩ :: tops.flatMap fun top => [
        ⟨key% "passes", passes.linked, [top]⟩,
        ⟨key% "Valid", Valid.linked, [count, top]⟩]) := by
  text_says

end QuodSchemesTests.RepeatedRound.Text
