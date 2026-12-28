module

import QuodSchemes.EqualLogarithm.Published
import QuodSchemes.OpenedEntry.Instance
import QuodSchemesTests.EqualLogarithm.Text.Meaning
import QuodSchemesTests.EqualRatioLine.Record
import QuodSchemesTests.EqualRatioLine.Text.Meaning
import QuodSchemesTests.OpenedEntry.Text.Meaning
import QuodSchemesTests.RepeatedRound.Record
import QuodSchemesTests.RepeatedRound.Text.Meaning
import QuodSchemesTests.Support.InstanceAsSaid
import QuodTests.Support.KernelRfl

/-!
# The programs of the published instances, and their texts

Each of the four schemes that the library publishes is the record of a text. Its instance and its
prover are made of programs that mean what the text says (`logarithm_as_said`, `ratio_as_said`,
`rounds_as_said`, `entry_as_said`). Each is the theorem of the text (`code_as_said`) and that the
record makes the two, with nothing else said of a program.

The text settles what the programs mean: a record with the check in the place of its relation is not
of the text (`other_apart`).
-/

namespace QuodSchemesTests.Record.Said

open Demonstrandum Demonstrandum.Text Quod.Datum QuodSchemes
open QuodLibrary (catalogue provers)

/-- **The equality of two logarithms.** -/
theorem logarithm_as_said : MadeAsSaid EqualLogarithm.equal_logarithm.vocabulary textRecords
    (file_characters% "../../QuodSchemes/EqualLogarithm/equal_logarithm.quod")
    key% "Exchange" [key% "P"] key% "SameLogarithm" EqualLogarithm.Line.scheme catalogue provers
    EqualLogarithm.deployed.1 EqualLogarithm.deployed.2 :=
  EqualLogarithm.Text.code_as_said.of_made EqualLogarithm.Published.made (by decide +kernel) rfl
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

/-- **The equal ratio over the line.** -/
theorem ratio_as_said : MadeAsSaid EqualRatioLine.equal_ratio_line.vocabulary textRecords
    (file_characters% "../../QuodSchemes/EqualRatioLine/equal_ratio_line.quod")
    key% "Exchange" [key% "P"] key% "SameRatio" EqualRatioLine.Line.scheme catalogue provers
    (EqualRatioLine.deployed 64 QuodLibrary.Arithmetic.Primes.p25519 32)
    (EqualRatioLine.proverCode 64) :=
  EqualRatioLine.Text.code_as_said.of_made EqualRatioLine.Record.made (by decide +kernel) rfl
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

/-- **The repeated round**, at two rounds and challenges of a whole byte. -/
theorem rounds_as_said : MadeAsSaid RepeatedRound.repeated_round.vocabulary textRecords
    (file_characters% "../../QuodSchemes/RepeatedRound/repeated_round.quod")
    key% "Repeated" [key% "P"] key% "Valid" RepeatedRound.Rounds.scheme catalogue provers
    (RepeatedRound.deployed 2 255) RepeatedRound.proverCode :=
  RepeatedRound.Text.code_as_said.of_made RepeatedRound.Record.made (by decide +kernel) rfl
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

/-- **The opened entry**, which commits to its message. -/
theorem entry_as_said : MadeAsSaid OpenedEntry.opened_entry.vocabulary textRecords
    (file_characters% "../../QuodSchemes/OpenedEntry/opened_entry.quod")
    key% "Opening" [key% "P"] key% "Zero" OpenedEntry.Entry.scheme catalogue provers
    OpenedEntry.deployed OpenedEntry.proverCode :=
  OpenedEntry.Text.code_as_said.of_made OpenedEntry.made (by decide +kernel) rfl
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

/-- The equal ratio over the line, with its check in the place of its relation. -/
def other : Scheme :=
  { EqualRatioLine.Line.scheme with relation := EqualRatioLine.check.linked }

/-- **A record with other code for the relation is not of the text**, whatever instance and prover
are said to be made of it: the text says one thing of the relation, and the check takes other
arguments. -/
theorem other_apart (whole : Instance) (prover : Resolved) :
    ¬ MadeAsSaid EqualRatioLine.equal_ratio_line.vocabulary textRecords
      (file_characters% "../../QuodSchemes/EqualRatioLine/equal_ratio_line.quod")
      key% "Exchange" [key% "P"] key% "SameRatio" other catalogue provers whole prover := by
  rintro ⟨_, a, _, -, -, -, -, wrong⟩
  obtain ⟨_, _, held, -⟩ := id wrong
  obtain ⟨same, -⟩ := (EqualRatioLine.Text.code_as_said.over a.model.interpretation held).unique
    wrong (one := EqualRatioLine.SameRatio.linked) (other := EqualRatioLine.check.linked)
    (subject := .definition key% "SameRatio") (naturals := [])
    (mem_of_codeOf (by kernel_rfl)) (mem_of_codeOf (by kernel_rfl)) rfl rfl
  exact absurd same (by decide)

end QuodSchemesTests.Record.Said
