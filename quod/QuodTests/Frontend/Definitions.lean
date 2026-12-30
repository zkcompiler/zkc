module

import Quod.Frontend.File
import QuodTests.Description.Folding
import QuodTests.Description.Sumcheck
import QuodTests.Support.GivenVocabulary
import QuodTests.Support.KernelRfl
import QuodTests.Support.SourceText
import QuodTests.Support.SourceTexts

/-!
# Texts of the definitions that are written by hand

Definitions that other tests use are written there as data. Here each has a text, in
`QuodTests.Support.SourceTexts`, and the kernel computes that the text gives that data: every
statement, position, type and slot. The hand-written side is the one that the other tests use, and
nothing of it is repeated here. It holds more declarations than it mentions, and the text gives it
with the least vocabulary.
-/

namespace QuodTests.Frontend.Definitions

open Quod.Datum Quod.Frontend

/-- The code of each definition that a text gives, in order. -/
def codes (vocabulary : Vocabulary) (text : List Nat) : Option (List (Option Def)) :=
  valueOf (·.definitions.map (·.code)) (readBeside vocabulary text)

/-! ## The check of the three moves -/

example :
    codes Description.Thread.vocabulary Texts.schnorr =
      some [some Description.Thread.check.least] := by
  kernel_rfl

/-! ## A step that halves a table -/

example :
    codes Description.Thread.halve.vocabulary Texts.halving =
      some [some Description.Thread.halve.least] := by
  kernel_rfl

/-! ## The definitions of the sumcheck, with loops in loops -/

example :
    codes Description.Sumcheck.vocabulary Texts.sumcheck =
      some ([Description.Sumcheck.checkRound, Description.Sumcheck.message,
        Description.Sumcheck.fold, Description.Sumcheck.challenges,
        Description.Sumcheck.evaluate].map (some ·.least)) := by
  kernel_rfl

/-! ## The definitions of the test by folding, with choices and questions -/

example :
    codes Description.Folding.vocabulary Texts.folding =
      some [some Description.Folding.fold.least, some Description.Folding.check.least] := by
  kernel_rfl

end QuodTests.Frontend.Definitions
