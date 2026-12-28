module

public import Demonstrandum.Text.Meaning
public import DemonstrandumTests.Text.Forms
public import QuodTests.Cli.Linear.Datum
import Demonstrandum.Semantics.Loops
import Demonstrandum.Semantics.Types.Size
import QuodTests.Cli.Row.Datum
import QuodTests.Cli.Shapes.Datum
import QuodTests.Frontend.Schemes
import QuodTests.Support.SourceText
import QuodTests.Support.TextLines

/-!
# What the texts of the tests say

The code of each definition and of each relation, and the programs of each protocol, mean what the
text says: in the text with each form of an expression, of a definition and of a relation, and in
the texts of the tests that have files. The forms of a protocol have a text of their own
(`DemonstrandumTests.Text.Protocols`).
-/

namespace DemonstrandumTests.Text

open Demonstrandum.Text QuodTests.Frontend

namespace Forms

/-- The code of the text with each form, by its names. -/
@[expose] public def lines : List Line := [
  ⟨.definition key% "asked", Printed.asked.linked⟩,
  ⟨.definition key% "second", Printed.second.linked⟩,
  ⟨.definition key% "constants", Printed.constants.linked⟩,
  ⟨.definition key% "sizes", Printed.sizes.linked⟩,
  ⟨.definition key% "parts", Printed.parts.linked⟩,
  ⟨.definition key% "single", Printed.single.linked⟩,
  ⟨.definition key% "items", Printed.items.linked⟩,
  ⟨.definition key% "choices", Printed.choices.linked⟩,
  ⟨.definition key% "signs", Printed.signs.linked⟩,
  ⟨.definition key% "longer", Printed.longer.linked⟩,
  ⟨.definition key% "twice", Printed.twice.linked⟩,
  ⟨.definition key% "updates", Printed.updates.linked⟩,
  ⟨.definition key% "questions", Printed.questions.linked⟩,
  ⟨.definition key% "orders", Printed.orders.linked⟩,
  ⟨.definition key% "skips", Printed.skips.linked⟩,
  ⟨.definition key% "declines", Printed.declines.linked⟩,
  ⟨.definition key% "rounds", Printed.rounds.linked⟩,
  ⟨.definition key% "grows", Printed.grows.linked⟩,
  ⟨.definition key% "widens", Printed.widens.linked⟩,
  ⟨.definition key% "table", Printed.table.linked⟩,
  ⟨.definition key% "collects", Printed.collects.linked⟩,
  ⟨.definition key% "ramps", Printed.ramps.linked⟩,
  ⟨.definition key% "keeps", Printed.keeps.linked⟩,
  ⟨.definition key% "pick", Printed.pick.linked⟩,
  ⟨.definition key% "picks", Printed.picks.linked⟩,
  ⟨.live key% "Several" [key% "P"],
    Printed.Several.linked.roleProgram? Printed.forms.vocabulary (.live [0])⟩,
  ⟨.live key% "Several" [key% "P", key% "V"],
    Printed.Several.linked.roleProgram? Printed.forms.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Several", Printed.Several.linked.hearer? Printed.forms.vocabulary⟩,
  ⟨.decision key% "Several",
    Printed.Several.linked.roleProgram? Printed.forms.vocabulary .decide⟩,
  ⟨.definition key% "Scaled", Printed.Scaled.linked⟩,
  ⟨.live key% "Single" [key% "P"],
    Printed.Single.linked.roleProgram? Printed.forms.vocabulary (.live [0])⟩,
  ⟨.live key% "Single" [key% "P", key% "V"],
    Printed.Single.linked.roleProgram? Printed.forms.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Single", Printed.Single.linked.hearer? Printed.forms.vocabulary⟩,
  ⟨.decision key% "Single",
    Printed.Single.linked.roleProgram? Printed.forms.vocabulary .decide⟩,
  ⟨.definition key% "Tripled", Printed.Tripled.linked⟩,
  ⟨.live key% "Weighted" [key% "P"],
    Printed.Weighted.linked.roleProgram? Printed.forms.vocabulary (.live [0])⟩,
  ⟨.live key% "Weighted" [key% "P", key% "V"],
    Printed.Weighted.linked.roleProgram? Printed.forms.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Weighted", Printed.Weighted.linked.hearer? Printed.forms.vocabulary⟩,
  ⟨.decision key% "Weighted",
    Printed.Weighted.linked.roleProgram? Printed.forms.vocabulary .decide⟩,
  ⟨.definition key% "Summed", Printed.Summed.linked⟩,
  ⟨.live key% "Bare" [key% "P"],
    Printed.Bare.linked.roleProgram? Printed.forms.vocabulary (.live [0])⟩,
  ⟨.live key% "Bare" [key% "P", key% "V"],
    Printed.Bare.linked.roleProgram? Printed.forms.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Bare", Printed.Bare.linked.hearer? Printed.forms.vocabulary⟩,
  ⟨.decision key% "Bare",
    Printed.Bare.linked.roleProgram? Printed.forms.vocabulary .decide⟩,
  ⟨.definition key% "Shown", Printed.Shown.linked⟩]

/-- **The code means what the text says**, in each form of the language. -/
theorem code_as_said : Says Printed.forms.vocabulary records characters lines := by
  text_says

/-- Each line has arguments where its naturals are ones. -/
theorem each_has_arguments : code_as_said.withoutArguments 1 = [] := by kernel_rfl

end Forms

namespace Linear

open QuodTests.Cli.Linear

/-- The code of `linear.quod`, by its names. -/
@[expose] public def lines : List Line := [
  ⟨.definition key% "check", check.linked⟩, ⟨.definition key% "tagged", tagged.linked⟩,
  ⟨.live key% "Linear" [key% "P"],
    Linear.linked.roleProgram? linear.vocabulary (.live [0])⟩,
  ⟨.live key% "Linear" [key% "P", key% "V"],
    Linear.linked.roleProgram? linear.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Linear", Linear.linked.hearer? linear.vocabulary⟩,
  ⟨.decision key% "Linear",
    Linear.linked.roleProgram? linear.vocabulary .decide⟩,
  ⟨.definition key% "Known", Known.linked⟩]

/-- The code of `linear.quod` means what the text says. -/
theorem code_as_said : Says linear.vocabulary (Units.records ++ Schemes.records)
    (file_characters% "../../../quod/QuodTests/Cli/Linear/linear.quod") lines := by
  text_says

/-- Each line has arguments where its naturals are ones. -/
theorem each_has_arguments : code_as_said.withoutArguments 1 = [] := by kernel_rfl

end Linear

namespace Row

open QuodTests.Cli.Row

/-- The code of `row.quod` means what the text says. -/
theorem code_as_said : Says row.vocabulary (Units.records ++ Schemes.records)
    (file_characters% "../../../quod/QuodTests/Cli/Row/row.quod") [
      ⟨.definition key% "same", same.linked⟩,
      ⟨.live key% "Read" [key% "P"], Read.linked.roleProgram? row.vocabulary (.live [0])⟩,
      ⟨.live key% "Read" [key% "P", key% "V"],
        Read.linked.roleProgram? row.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Read", Read.linked.hearer? row.vocabulary⟩,
      ⟨.decision key% "Read", Read.linked.roleProgram? row.vocabulary .decide⟩,
      ⟨.definition key% "All", All.linked⟩] := by
  text_says

/-- Each line has arguments where its naturals are ones. -/
theorem each_has_arguments : code_as_said.withoutArguments 1 = [] := by kernel_rfl

end Row

namespace Shapes

open QuodTests.Cli.Shapes

/-- The code of `shapes.quod` means what the text says. -/
theorem code_as_said : Says shapes.vocabulary (Units.records ++ Schemes.records)
    (file_characters% "../../../quod/QuodTests/Cli/Shapes/shapes.quod") [
      ⟨.live key% "Plain" [key% "P"],
        Plain.linked.roleProgram? shapes.vocabulary (.live [0])⟩,
      ⟨.live key% "Plain" [key% "P", key% "V"],
        Plain.linked.roleProgram? shapes.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Plain", Plain.linked.hearer? shapes.vocabulary⟩,
      ⟨.decision key% "Plain", Plain.linked.roleProgram? shapes.vocabulary .decide⟩,
      ⟨.definition key% "Kept", Kept.linked⟩,
      ⟨.live key% "Giving" [key% "P"],
        Giving.linked.roleProgram? shapes.vocabulary (.live [0])⟩,
      ⟨.live key% "Giving" [key% "P", key% "V"],
        Giving.linked.roleProgram? shapes.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Giving", Giving.linked.hearer? shapes.vocabulary⟩,
      ⟨.decision key% "Giving", Giving.linked.roleProgram? shapes.vocabulary .decide⟩,
      ⟨.live key% "Handed" [key% "P"],
        Handed.linked.roleProgram? shapes.vocabulary (.live [0])⟩,
      ⟨.live key% "Handed" [key% "P", key% "V"],
        Handed.linked.roleProgram? shapes.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Handed", Handed.linked.hearer? shapes.vocabulary⟩,
      ⟨.decision key% "Handed", Handed.linked.roleProgram? shapes.vocabulary .decide⟩,
      ⟨.definition key% "Held", Held.linked⟩,
      ⟨.live key% "Unread" [key% "P"],
        Unread.linked.roleProgram? shapes.vocabulary (.live [0])⟩,
      ⟨.live key% "Unread" [key% "P", key% "V"],
        Unread.linked.roleProgram? shapes.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Unread", Unread.linked.hearer? shapes.vocabulary⟩,
      ⟨.decision key% "Unread", Unread.linked.roleProgram? shapes.vocabulary .decide⟩,
      ⟨.live key% "Empty" [key% "P"],
        Empty.linked.roleProgram? shapes.vocabulary (.live [0])⟩,
      ⟨.live key% "Empty" [key% "P", key% "V"],
        Empty.linked.roleProgram? shapes.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Empty", Empty.linked.hearer? shapes.vocabulary⟩,
      ⟨.decision key% "Empty", Empty.linked.roleProgram? shapes.vocabulary .decide⟩,
      ⟨.live key% "Unclaimed" [key% "P"],
        Unclaimed.linked.roleProgram? shapes.vocabulary (.live [0])⟩,
      ⟨.live key% "Unclaimed" [key% "P", key% "V"],
        Unclaimed.linked.roleProgram? shapes.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Unclaimed", Unclaimed.linked.hearer? shapes.vocabulary⟩,
      ⟨.decision key% "Unclaimed", Unclaimed.linked.roleProgram? shapes.vocabulary .decide⟩] := by
  text_says

/-- No run is compared of these programs, since each is given a value of the type `index<0>`. -/
example : code_as_said.withoutArguments 1 = [
    .live key% "Empty" [key% "P"], .live key% "Empty" [key% "P", key% "V"],
    .live key% "Unclaimed" [key% "P"], .live key% "Unclaimed" [key% "P", key% "V"],
    .heard key% "Unclaimed", .decision key% "Unclaimed"] := by
  kernel_rfl

end Shapes

end DemonstrandumTests.Text
