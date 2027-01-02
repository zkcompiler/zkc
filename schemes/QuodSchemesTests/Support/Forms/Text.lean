module

import Demonstrandum.Text.Meaning
import DemonstrandumTests.Support.TextLines
import QuodSchemesTests.Support.Forms.Datum
import QuodSchemesTests.Support.Units
import QuodTests.Support.PrintedText
import QuodTests.Support.SourceText
meta import QuodSchemesTests.Support.Forms.Datum
meta import QuodSchemesTests.Support.Units

/-!
# Unusual forms as a text

`forms.quod` is no scheme. It has what the printer of rules takes in a way of its own and what no
other text of these tests has: a loop that reads an item of a tuple behind an operation, one that
does not read what it carries and one in which nothing is said, a check that reads nothing, strings
of bytes, and names that the printed theorems have too. The modules of its rules stand beside it, so
the build of the tests says that Lean takes each of these. The kernel finds that the text gives the
values of `QuodSchemesTests.Support.Forms.Datum`, and that the code means what the text says.
-/

namespace QuodSchemesTests.Support.Forms.Text

open Demonstrandum.Text Quod.Frontend QuodTests.Frontend QuodSchemesTests.Support.Forms

file_gives_data "forms.quod" textUnits textRecords QuodSchemesTests.Support.Forms

/-- **The code means what the text says**, in the functions and the protocols of `forms.quod`. -/
theorem code_as_said : Says forms.vocabulary textRecords (file_characters% "forms.quod") [
      ⟨.definition key% "swept", swept.linked⟩,
      ⟨.definition key% "newest", newest.linked⟩,
      ⟨.definition key% "check", check.linked⟩,
      ⟨.definition key% "plain", plain.linked⟩,
      ⟨.definition key% "not_", not_.linked⟩,
      ⟨.live key% "Answers" [key% "P"],
        Answers.linked.roleProgram? forms.vocabulary (.live [0])⟩,
      ⟨.live key% "Answers" [key% "P", key% "V"],
        Answers.linked.roleProgram? forms.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Answers", Answers.linked.hearer? forms.vocabulary⟩,
      ⟨.decision key% "Answers", Answers.linked.roleProgram? forms.vocabulary .decide⟩,
      ⟨.live key% "Powers" [key% "P"],
        Powers.linked.roleProgram? forms.vocabulary (.live [0])⟩,
      ⟨.live key% "Powers" [key% "P", key% "V"],
        Powers.linked.roleProgram? forms.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Powers", Powers.linked.hearer? forms.vocabulary⟩,
      ⟨.decision key% "Powers", Powers.linked.roleProgram? forms.vocabulary .decide⟩,
      ⟨.live key% "Names" [key% "P"],
        Names.linked.roleProgram? forms.vocabulary (.live [0])⟩,
      ⟨.live key% "Names" [key% "P", key% "V"],
        Names.linked.roleProgram? forms.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Names", Names.linked.hearer? forms.vocabulary⟩,
      ⟨.decision key% "Names", Names.linked.roleProgram? forms.vocabulary .decide⟩] := by
  text_says

/-- Each line has arguments where its naturals are ones. -/
theorem each_has_arguments : code_as_said.withoutArguments 1 = [] := by kernel_rfl

end QuodSchemesTests.Support.Forms.Text
