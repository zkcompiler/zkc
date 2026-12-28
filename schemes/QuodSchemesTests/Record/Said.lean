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
# The published instances, and what their texts say

Each of the four schemes that the library publishes is the record of a text. Its instance and its
prover are made of programs that mean what the text says of the scheme (`logarithm_as_said`,
`ratio_as_said`, `rounds_as_said`, `entry_as_said`). Each is the theorem of the text
(`code_as_said`) and that the record makes the two, with nothing else said of a program.

An instance or a prover that the record does not make is not made as the text says
(`not_said_of_not_made`). What a relation says does not show in what a record makes: with a relation
that always holds, the record of the repeated round makes the same instance and the same prover
(`lax_made`). That record is not of the text (`lax_apart`).
-/

namespace QuodSchemesTests.Record.Said

open Demonstrandum Demonstrandum.Text Quod.Datum QuodSchemes
open QuodLibrary (catalogue provers)

/-- **The equality of two logarithms.** -/
theorem logarithm_as_said : MadeAsSaid EqualLogarithm.equal_logarithm.vocabulary textRecords
    (file_characters% "../../QuodSchemes/EqualLogarithm/equal_logarithm.quod") key% "Line"
    EqualLogarithm.Line.scheme catalogue provers EqualLogarithm.deployed.1
    EqualLogarithm.deployed.2 :=
  EqualLogarithm.Text.code_as_said.of_made EqualLogarithm.Published.made (by decide +kernel)
    (names := ⟨key% "Exchange", [key% "P"], key% "SameLogarithm"⟩) (by kernel_rfl) rfl
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

/-- **The equal ratio over the line.** -/
theorem ratio_as_said : MadeAsSaid EqualRatioLine.equal_ratio_line.vocabulary textRecords
    (file_characters% "../../QuodSchemes/EqualRatioLine/equal_ratio_line.quod") key% "Line"
    EqualRatioLine.Line.scheme catalogue provers
    (EqualRatioLine.deployed 64 QuodLibrary.Arithmetic.Primes.p25519 32)
    (EqualRatioLine.proverCode 64) :=
  EqualRatioLine.Text.code_as_said.of_made EqualRatioLine.Record.made (by decide +kernel)
    (names := ⟨key% "Exchange", [key% "P"], key% "SameRatio"⟩) (by kernel_rfl) rfl
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

/-- **The repeated round**, at two rounds and challenges of a whole byte. -/
theorem rounds_as_said : MadeAsSaid RepeatedRound.repeated_round.vocabulary textRecords
    (file_characters% "../../QuodSchemes/RepeatedRound/repeated_round.quod") key% "Rounds"
    RepeatedRound.Rounds.scheme catalogue provers (RepeatedRound.deployed 2 255)
    RepeatedRound.proverCode :=
  RepeatedRound.Text.code_as_said.of_made RepeatedRound.Record.made (by decide +kernel)
    (names := ⟨key% "Repeated", [key% "P"], key% "Valid"⟩) (by kernel_rfl) rfl
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

/-- **The opened entry**, which commits to its message. -/
theorem entry_as_said : MadeAsSaid OpenedEntry.opened_entry.vocabulary textRecords
    (file_characters% "../../QuodSchemes/OpenedEntry/opened_entry.quod") key% "Entry"
    OpenedEntry.Entry.scheme catalogue provers OpenedEntry.deployed OpenedEntry.proverCode :=
  OpenedEntry.Text.code_as_said.of_made OpenedEntry.made (by decide +kernel)
    (names := ⟨key% "Opening", [key% "P"], key% "Zero"⟩) (by kernel_rfl) rfl
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

/-! ## What the record does not make, or the text does not declare -/

section

variable {small : Vocabulary} {records : List UnitRecord} {characters : List Nat} {name : Key}

/-- What a record does not make is not made as a text says, whatever the text is. -/
theorem not_said_of_not_made {text : Scheme} {whole : Instance} {prover : Resolved}
    (apart : text.made whole.naturals catalogue provers ≠ some (whole, prover)) :
    ¬ MadeAsSaid small records characters name text catalogue provers whole prover :=
  fun said => apart said.1

-- The instance of the repeated round, said to be at naturals where the record makes none.
example : ¬ MadeAsSaid small records characters name RepeatedRound.Rounds.scheme catalogue provers
    { RepeatedRound.deployed 2 255 with naturals := [2, 250] } RepeatedRound.proverCode :=
  not_said_of_not_made (by decide +kernel)

-- The equal ratio with a slot of 96 bytes for a challenge, where the record has 64.
example : ¬ MadeAsSaid small records characters name EqualRatioLine.Line.scheme catalogue provers
    (EqualRatioLine.deployed 96 QuodLibrary.Arithmetic.Primes.p25519 32)
    (EqualRatioLine.proverCode 96) :=
  not_said_of_not_made (by decide +kernel)

-- The verifier in the place of the prover.
example : ¬ MadeAsSaid small records characters name EqualRatioLine.Line.scheme catalogue provers
    (EqualRatioLine.deployed 64 QuodLibrary.Arithmetic.Primes.p25519 32)
    (EqualRatioLine.deployed 64 QuodLibrary.Arithmetic.Primes.p25519 32).verifier :=
  not_said_of_not_made (by decide +kernel)

-- The name of the protocol, under which the text declares no scheme.
example {text : Scheme} {whole : Instance} {prover : Resolved} :
    ¬ MadeAsSaid small records
      (file_characters% "../../QuodSchemes/RepeatedRound/repeated_round.quod") key% "Repeated"
      text catalogue provers whole prover := by
  rintro ⟨-, _, _, _, declared, -⟩
  exact nomatch Eq.trans (a := none) (by kernel_rfl) declared

end

/-! ## Another relation -/

/-- A relation at the types of that of the repeated round, which holds of each claim with each
witness: the claim is itself. -/
def always : Resolved :=
  .mk { RepeatedRound.Valid.code with
    body := .mk [.compute .bool (.function key% "data.eq" ⟨[], [.bool]⟩ [1, 1])] 0 } 0 [] [] [] []

/-- The record of the repeated round with that relation. -/
def lax : Scheme := { RepeatedRound.Rounds.scheme with relation := always }

/-- It makes the instance and the prover that are published. -/
theorem lax_made : lax.made [2, 255] catalogue provers =
    some (RepeatedRound.deployed 2 255, RepeatedRound.proverCode) := by decide +kernel

/-- **A record with a relation that always holds is not of the text**, whatever instance and prover
it makes: the text says one thing of the relation, and that does not hold of a claim that is
false. -/
theorem lax_apart (whole : Instance) (prover : Resolved) :
    ¬ MadeAsSaid RepeatedRound.repeated_round.vocabulary textRecords
      (file_characters% "../../QuodSchemes/RepeatedRound/repeated_round.quod") key% "Rounds"
      lax catalogue provers whole prover := by
  rintro ⟨-, names, _, a, declared, -, wrong⟩
  obtain rfl : (⟨key% "Repeated", [key% "P"], key% "Valid"⟩ : SchemeNames) = names :=
    Option.some.inj (Eq.trans (by kernel_rfl) declared)
  obtain ⟨_, _, held, -⟩ := id wrong
  have same := ((RepeatedRound.Text.code_as_said.over a.model.interpretation held).unique wrong
    (one := RepeatedRound.Valid.linked) (other := always) (subject := .definition key% "Valid")
    (naturals := [2, 255]) (mem_of_codeOf (by kernel_rfl)) (mem_of_codeOf (by kernel_rfl)) rfl
    rfl).2 (false, (⟨0, by decide⟩ : Fin 256), ())
  have here : meaning a.model.interpretation RepeatedRound.Valid.linked [2, 255]
      [.bool false, .nat 0] = PFunctor.FreeM.pure (.bool false) := by kernel_rfl
  have there : meaning a.model.interpretation always [2, 255] [.bool false, .nat 0] =
      PFunctor.FreeM.pure (.bool true) := by kernel_rfl
  nomatch here.symm.trans (Eq.trans same there)

end QuodSchemesTests.Record.Said
