module

import Demonstrandum.Bridge.World.Declared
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

The four records here are of texts over the line: the equal ratio, the equality of two logarithms,
the repeated round and the opened entry. That a record makes the instance and the prover gives, at
whatever assembly the catalogue means by its choices, that the instance is one that a statement can
be about, and that its two programs are the ones that the games run at the types of the relation
(`ratio_runs`, `logarithm_runs`, `rounds_run`, `entry_runs`). The last commits to its message, and
the third is at two rounds and challenges of a whole byte. The catalogue is any that has the line's
unit under its name: the last is so at the two units alone that its deployment names
(`entry_runs_alone`), and with the tree alone the record makes no instance (`entry_alone`).

What a statement asks of the instance and the scheme together is had too, once the relation computes
the published one: of the repeated round, that the claim is true (`rounds_publish`), and not that it
is false (`rounds_apart`). Nothing is said of a goal.

**What making an instance does not say** is about the witness of the relation, and it is two
things. One is that the prover takes such a witness. The record with a protocol whose prover takes
one number, and a relation of a number with four, has an instance and a prover (`mixed_made`). The
instance is one that a statement can be about, and the prover is none that the games run
(`mixed_apart`). So that is a premise about the prover. No text gives such a record: the reader of a
text refuses a scheme whose relation is of another protocol. The other is that the witness is data.
The record of the opened entry with a relation of a claim and a message makes an instance too, and
the games read no such relation (`holding_made`, `holding_untyped`).

**The programs that a deployment runs** are the checked ones that run alone. The verifier of the
opened entry is one, since the deployment carries it, and so is its prover, which the deployment
does not carry (`carried`, `prover_runs`). Its hearer asks for a message and for coins: it does not
run alone, the model does not run it, and the deployment does not carry it (`hearer_apart`).
-/

namespace QuodSchemesTests.Record.Instance

open Demonstrandum Quod.Datum QuodSchemes QuodTests.Cli
open QuodLibrary (catalogue provers)

set_option maxRecDepth 100000

/-! ## The records of the texts -/

/-- What is said of a record at the naturals, with the instance and the prover that it makes at a
catalogue: at every assembly that the catalogue means by its choices, what a statement asks of the
instance, and that the two programs are the ones that the games run. -/
def Runs (text : Scheme) (naturals : List Nat) (whole : Instance) (prover : Resolved)
    (claim witness : GroundTy) (catalogue : Catalogue := catalogue) : Prop :=
  ∀ {v : Vocabulary} {a : Assembly v},
    catalogue.assembly text.choices (text.capacity naturals) = some ⟨v, a⟩ →
      whole.RunsAt catalogue claim a ∧
        (text.checkedAt naturals).GeneratedProver v
          (catalogue.deployment provers text.choices (text.capacity naturals)) whole.verifier prover
            ⟨claim, .bytes, witness⟩

/-- It is so of every record over the line that makes the two, at every catalogue that has the
line's unit under its name, where the witness of the relation is data and the prover takes it. -/
theorem runs_of_made {catalogue : Catalogue} {text : Scheme} {naturals : List Nat}
    {whole : Instance} {prover : Resolved} {claim witness : GroundTy}
    (made : text.made naturals catalogue provers = some (whole, prover))
    (line : text.choices.carrier.transport?.map (·.unit) =
      some QuodLibrary.Transport.record.name)
    (related : parametersAt text.relation naturals = [claim, witness])
    (data : witness.isData = true)
    (takes : (parametersAt prover naturals).getLast? = some witness)
    (carried : catalogue.find? (·.record.name = QuodLibrary.Transport.record.name) =
      some QuodLibrary.Transport.unit := by rfl) :
    Runs text naturals whole prover claim witness catalogue := fun means =>
  have typed := Scheme.typed_of_made line made means carried related data
  ⟨Scheme.runsAt_of_made line made means carried typed,
    Scheme.prover_of_made line made means carried typed rfl takes⟩

/-- **The equal ratio over the line.** -/
theorem ratio_runs : Runs EqualRatioLine.Line.scheme []
    (EqualRatioLine.deployed 64 QuodLibrary.Arithmetic.Primes.p25519 32)
    (EqualRatioLine.proverCode 64) EqualRatioLine.Published.claim
    EqualRatioLine.Published.element :=
  runs_of_made EqualRatioLine.Record.made (by decide +kernel) rfl rfl rfl

/-- **The equality of two logarithms.** -/
theorem logarithm_runs : Runs EqualLogarithm.Line.scheme [] EqualLogarithm.deployed.1
    EqualLogarithm.deployed.2 EqualLogarithm.claimType EqualLogarithm.scalarType :=
  runs_of_made EqualLogarithm.Published.made (by decide +kernel) rfl rfl (by decide +kernel)

/-- **The repeated round**, at two rounds and challenges of a whole byte. -/
theorem rounds_run : Runs RepeatedRound.Rounds.scheme [2, 255] (RepeatedRound.deployed 2 255)
    RepeatedRound.proverCode .bool (.bounded 256) :=
  runs_of_made RepeatedRound.Record.made (by decide +kernel) rfl rfl rfl

/-- **The opened entry**, which commits to its message. -/
theorem entry_runs : Runs OpenedEntry.Entry.scheme [] OpenedEntry.deployed OpenedEntry.proverCode
    .bool (.sequence 4 fun _ => .nat) :=
  runs_of_made OpenedEntry.made (by decide +kernel) rfl rfl rfl

/-! ## At another catalogue -/

/-- The transport of the line and the tree of hashes. -/
def lineWithTree : Catalogue := [QuodLibrary.Transport.unit, QuodLibrary.HashTree.unit]

/-- **The opened entry at the two units alone that its deployment names**: the record makes the same
instance and the same prover, and the same is so of them. -/
theorem entry_runs_alone :
    OpenedEntry.Entry.scheme.made [] lineWithTree provers =
        some (OpenedEntry.deployed, OpenedEntry.proverCode) ∧
      Runs OpenedEntry.Entry.scheme [] OpenedEntry.deployed OpenedEntry.proverCode
        .bool (.sequence 4 fun _ => .nat) lineWithTree :=
  have made : OpenedEntry.Entry.scheme.made [] lineWithTree provers =
      some (OpenedEntry.deployed, OpenedEntry.proverCode) := by decide +kernel
  ⟨made, runs_of_made made (by decide +kernel) rfl rfl rfl⟩

/-- With one of the two alone it makes none. -/
theorem entry_alone : lineWithTree.map (fun unit =>
    (OpenedEntry.Entry.scheme.made [] [unit] provers).isSome) = [false, false] := by
  decide +kernel

/-! ## What the instance and the scheme have in common -/

/-- **What a statement asks of the repeated round's instance and scheme together**, where the
published relation is what the record's relation computes: that the claim is true. -/
theorem rounds_publish : Publishes RepeatedRound.assembly
    (catalogue.deployment provers RepeatedRound.Rounds.scheme.choices
      (RepeatedRound.Rounds.scheme.capacity [2, 255]))
    (RepeatedRound.Rounds.scheme.checkedAt [2, 255]) catalogue (RepeatedRound.deployed 2 255)
    (types := plainCarriers) (claim := .bool) (witness := .bounded 256)
    fun claim _ => claim = true :=
  Scheme.publishes_of_made (by decide +kernel) RepeatedRound.Record.made
    (show catalogue.assembly RepeatedRound.Rounds.choices
        (RepeatedRound.Rounds.scheme.capacity [2, 255]) = _ by
      rw [show RepeatedRound.Rounds.scheme.capacity [2, 255] = 1 by decide +kernel,
        ← RepeatedRound.deployment_choices.1, ← RepeatedRound.deployment_choices.2]
      exact RepeatedRound.meant) rfl ⟨rfl, rfl, rfl, rfl⟩ (RepeatedRound.computes 2 255)

/-- **It is not so of a relation that the code does not compute**: that the claim is false. -/
theorem rounds_apart : ¬ Publishes RepeatedRound.assembly
    (catalogue.deployment provers RepeatedRound.Rounds.scheme.choices
      (RepeatedRound.Rounds.scheme.capacity [2, 255]))
    (RepeatedRound.Rounds.scheme.checkedAt [2, 255]) catalogue (RepeatedRound.deployed 2 255)
    (types := plainCarriers) (claim := .bool) (witness := .bounded 256)
    fun claim _ => claim = false := by
  rintro ⟨-, -, -, -, _, _, falsely⟩
  obtain ⟨_, _, truly⟩ := rounds_publish.computes
  have known : Fin 256 := 0
  exact Bool.false_ne_true ((falsely true known).mp ((truly true known).mpr rfl)).symm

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

/-! ## A witness that is a message -/

/-- The record of the opened entry with a relation of a claim and a message: that the claim is
true. -/
def holding : Scheme :=
  { OpenedEntry.Entry.scheme with
    relation := .mk
      { vocabulary := OpenedEntry.opened_entry.vocabulary
        families := [], interfaces := [], slots := [], packages := []
        signature := ⟨0, [.bool, .handle key% "entries" [] []], .bool, ⟨[], []⟩⟩
        body := .mk [] 1 } 0 [] [] [] [] }

/-- **The record makes an instance and a prover.** -/
theorem holding_made : (holding.made [] catalogue provers).isSome = true := by decide +kernel

/-- **The games read no such relation**: it is typed at no claim and no witness. -/
theorem holding_untyped (claim witness : GroundTy) :
    ¬ (holding.checkedAt []).RelationTyped claim witness := fun typed => by
  have takes : [GroundTy.bool, .handle key% "entries" [] []] = [claim, witness] :=
    (by decide +kernel : parametersAt holding.relation [] = _).symm.trans typed.takes
  cases takes
  exact absurd typed.data (by decide +kernel)

/-! ## The programs that a deployment runs -/

/-- **The verifier of the opened entry**, since the deployment carries it: it runs alone, it asks
for no oracle message by a name that was not issued, and the model runs it. -/
theorem carried : OpenedEntry.verifierCode.alone = true ∧
    Execution.readsRightly OpenedEntry.verifierCode = true ∧
      OpenedEntry.assembly.model.runsCode false [] OpenedEntry.verifierCode = true :=
  have is : catalogue.carries OpenedEntry.choices 3 OpenedEntry.verifierCode = true := by
    decide +kernel
  have alone := Catalogue.alone_of_carries OpenedEntry.meant is
  ⟨alone, Catalogue.readsRightly_of_carries OpenedEntry.meant is,
    Catalogue.runsCode_of_checked OpenedEntry.meant (by decide +kernel) alone rfl⟩

/-- **The model runs its prover too**, which the deployment does not carry. -/
theorem prover_runs : catalogue.carries OpenedEntry.choices 3 OpenedEntry.proverCode = false ∧
    OpenedEntry.assembly.model.runsCode false [] OpenedEntry.proverCode = true :=
  ⟨by decide +kernel, Catalogue.runsCode_of_checked OpenedEntry.meant (by decide +kernel)
    (by decide +kernel) rfl⟩

/-- **What it asks is declared**, since it is checked: the hash of the line is one of its
operations. At the vocabulary of the core, where it is not checked, nothing declares this hash. -/
theorem hash_declared :
    OpenedEntry.vocabulary.declaresOperation (.declared key% "line.hash") = true ∧
      OpenedEntry.verifierCode.checked Core.vocabulary = false ∧
        Core.vocabulary.declaresOperation (.declared key% "line.hash") = false :=
  ⟨Resolved.declares_of_checked (code := OpenedEntry.verifierCode) (statement := false)
    (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

/-- **Its hearer is not carried**: it does not run alone, and the model does not run it. -/
theorem hearer_apart : catalogue.carries OpenedEntry.choices 3 OpenedEntry.hearer = false ∧
    OpenedEntry.hearer.alone = false ∧
      OpenedEntry.assembly.model.runsCode false [] OpenedEntry.hearer = false := by decide +kernel

end QuodSchemesTests.Record.Instance
