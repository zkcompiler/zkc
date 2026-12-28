module

import Demonstrandum.Publication.Carried
import QuodSchemes.EqualLogarithm.Published
import QuodSchemes.OpenedEntry.Instance
import QuodSchemes.Record.Instance
import QuodSchemesTests.EqualRatioLine.Record
import QuodSchemesTests.RepeatedRound.Record
import QuodTests.Cli.Row.Datum
import QuodTests.Cli.Shapes.Datum

/-!
# What the instance of a record is, at the records of the texts

Each of the four schemes that the library publishes is the record of a text over the line. That the
record makes the instance and the prover gives, at whatever assembly the catalogue means by its
choices, that the instance is one that a statement can be about, and that its two programs are the
ones that the games run at the types of the relation (`ratio_runs`, `logarithm_runs`, `rounds_run`,
`entry_runs`). The last commits to its message, and the third is at two rounds and challenges of a
whole byte. Nothing is said of a goal.

**What making an instance does not say** is that the prover takes a witness of the relation. The
record with a protocol whose prover takes one number, and a relation of a number with four, has an
instance and a prover (`mixed_made`). The instance is one that a statement can be about, and the
prover is none that the games run (`mixed_apart`). So that is a premise about the prover. No text
gives such a record: the reader of a text refuses a scheme whose relation is of another protocol.

**What a deployment carries** is a verifier that asks services alone. The hearer of the opened entry
asks for a message and for coins: it does not run alone, the model does not answer what it asks, and
the deployment does not carry it (`hearer_apart`).
-/

namespace QuodSchemesTests.Record.Instance

open Demonstrandum Quod.Datum QuodSchemes QuodTests.Cli
open QuodLibrary (catalogue provers)

set_option maxRecDepth 100000

/-! ## The records of the texts -/

/-- What is said of a record at the naturals, with the instance and the prover that it makes: at
every assembly that the catalogue means by its choices, what a statement asks of the instance, and
that the two programs are the ones that the games run. -/
def Runs (text : Scheme) (naturals : List Nat) (whole : Instance) (prover : Resolved)
    (claim witness : GroundTy) : Prop :=
  ∀ {v : Vocabulary} {a : Assembly v},
    catalogue.assembly text.choices (text.capacity naturals) = some ⟨v, a⟩ →
      whole.RunsAt catalogue claim a ∧
        (text.checkedAt naturals).GeneratedProver v
          (catalogue.deployment provers text.choices (text.capacity naturals)) whole.verifier prover
            ⟨claim, .bytes, witness⟩

/-- It is so of every record over the line that makes the two, where the relation is typed at the
naturals and the prover takes its witness. -/
theorem runs_of_made {text : Scheme} {naturals : List Nat} {whole : Instance} {prover : Resolved}
    {claim witness : GroundTy}
    (made : text.made naturals catalogue provers = some (whole, prover))
    (line : text.choices.carrier.transport?.map (·.unit) =
      some QuodLibrary.Transport.record.name)
    (typed : (text.checkedAt naturals).RelationTyped claim witness)
    (takes : parametersAt prover naturals = [.bytes, claim, witness])
    (known : witness.hasValue = true) : Runs text naturals whole prover claim witness :=
  fun means => ⟨Scheme.runsAt_of_made line made means rfl typed,
    Scheme.prover_of_made line made means rfl typed rfl takes known⟩

/-- **The equal ratio over the line.** -/
theorem ratio_runs : Runs EqualRatioLine.Line.scheme []
    (EqualRatioLine.deployed 64 QuodLibrary.Arithmetic.Primes.p25519 32)
    (EqualRatioLine.proverCode 64) EqualRatioLine.Published.claim
    EqualRatioLine.Published.element :=
  runs_of_made EqualRatioLine.Record.made (by decide +kernel) ⟨rfl, rfl, rfl, rfl⟩ rfl rfl

/-- **The equality of two logarithms.** -/
theorem logarithm_runs : Runs EqualLogarithm.Line.scheme [] EqualLogarithm.deployed.1
    EqualLogarithm.deployed.2 EqualLogarithm.claimType EqualLogarithm.scalarType :=
  runs_of_made EqualLogarithm.Published.made (by decide +kernel) ⟨rfl, rfl, rfl, rfl⟩
    (by decide +kernel) rfl

/-- **The repeated round**, at two rounds and challenges of a whole byte. -/
theorem rounds_run : Runs RepeatedRound.Rounds.scheme [2, 255] (RepeatedRound.deployed 2 255)
    RepeatedRound.proverCode .bool (.bounded 256) :=
  runs_of_made RepeatedRound.Record.made (by decide +kernel) ⟨rfl, rfl, rfl, rfl⟩ rfl rfl

/-- **The opened entry**, which commits to its message. -/
theorem entry_runs : Runs OpenedEntry.Entry.scheme [] OpenedEntry.deployed OpenedEntry.proverCode
    .bool (.sequence 4 fun _ => .nat) :=
  runs_of_made OpenedEntry.made (by decide +kernel) ⟨rfl, rfl, rfl, rfl⟩ rfl rfl

/-! ## A prover that takes no witness of the relation -/

/-- The type of a number of the field. -/
abbrev number : GroundTy := .primitive key% "field"

/-- The plain protocol of a test text, whose prover takes one number, with the relation of another
test text, of a number and four, deployed as the equal ratio is. -/
def mixed : Scheme where
  stages := [Shapes.Plain.linked]
  relation := Row.All.linked
  choices := EqualRatioLine.Line.scheme.choices
  numbers := []
  goals := []

/-- **The record makes an instance and a prover**, which takes a claim of the relation and one
number. -/
theorem mixed_made : (mixed.made [] catalogue provers).map (fun pair => parametersAt pair.2 []) =
    some [.bytes, number, number] := by decide +kernel

/-- The relation takes a number and four. -/
theorem mixed_typed : (mixed.checkedAt []).RelationTyped number (.sequence 4 fun _ => number) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- With the witness that the prover takes, the relation is not typed: no witness meets both
premises of `Quod.Datum.Scheme.prover_of_made` on it. -/
theorem mixed_untyped : ¬ (mixed.checkedAt []).RelationTyped number number :=
  fun typed => absurd typed.takes (by decide +kernel)

/-- **The instance is one that a statement can be about, and the prover is none that the games
run**: at no deployment and no types is there a calling convention for it. -/
theorem mixed_apart {whole : Instance} {prover : Resolved}
    (made : mixed.made [] catalogue provers = some (whole, prover)) {v : Vocabulary}
    {a : Assembly v}
    (means : catalogue.assembly mixed.choices (mixed.capacity []) = some ⟨v, a⟩) :
    whole.RunsAt catalogue number a ∧ ∀ deployment verify inputs,
      ¬ (mixed.checkedAt []).GeneratedProver v deployment verify prover inputs := by
  refine ⟨Scheme.runsAt_of_made (by decide +kernel) made means rfl mixed_typed, ?_⟩
  intro deployment verify inputs programs
  have takes : parametersAt prover [] = [.bytes, number, number] := by
    simpa [made] using mixed_made
  have one := programs.types.1.symm.trans takes
  have four := programs.verifier.types.2.2.2.symm.trans mixed_typed.takes
  simp only [List.cons.injEq, and_true, true_and] at one four
  cases one.2.symm.trans four.2

/-! ## What a deployment carries -/

/-- **The verifier of the opened entry**, since the deployment carries it: it runs alone, it asks
for no oracle message by a name that was not issued, and the model answers what it asks. -/
theorem carried : OpenedEntry.verifierCode.alone = true ∧
    Execution.readsRightly OpenedEntry.verifierCode = true ∧
      Execution.covers OpenedEntry.vocabulary OpenedEntry.assembly.model.serviceKeys
        OpenedEntry.verifierCode = true :=
  have is : catalogue.carries OpenedEntry.choices 3 OpenedEntry.verifierCode = true := by
    decide +kernel
  ⟨Catalogue.alone_of_carries OpenedEntry.meant is,
    Catalogue.readsRightly_of_carries OpenedEntry.meant is,
    Catalogue.covers_of_carries OpenedEntry.meant is⟩

/-- **Its hearer is not carried**, does not run alone and asks what the model does not answer. -/
theorem hearer_apart : catalogue.carries OpenedEntry.choices 3 OpenedEntry.hearer = false ∧
    OpenedEntry.hearer.alone = false ∧
      Execution.covers OpenedEntry.vocabulary OpenedEntry.assembly.model.serviceKeys
        OpenedEntry.hearer = false := by decide +kernel

end QuodSchemesTests.Record.Instance
