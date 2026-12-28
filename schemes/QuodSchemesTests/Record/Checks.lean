module

import QuodTests.Cli.Row.Datum
import QuodTests.Cli.Shapes.Datum
import QuodSchemes.EqualLogarithm.Datum
import QuodSchemes.EqualRatio.Datum
import QuodSchemes.EqualRatioLine.Datum
import QuodSchemes.OpenedEntry.Datum
import QuodSchemes.RepeatedRound.Datum
import QuodSchemes.Record.OverLine
import QuodSchemesTests.EqualRatioLine.Record

/-!
# What is decided of a record over the line, part by part

Three conjunctions are decided of a record for its published statements: that its deployment is over
the line alone (`QuodSchemes.OverLine.overLine`), what completeness asks of the program that speaks
(`lineProves`), and the form of the goal (`plainGoal`). Here the parts of each stand in a list, and
each is the conjunction of its list, by a theorem.

**No part follows from making the instance.** For each there is a record that makes an instance and
a prover, and that fails this part and no other of its list. Two of them need another catalogue than
the library's: one with the line's unit under a second name, and one with a unit that a protocol
asks and that counts queries.

**What else the theorems ask of a record, making the instance checks.** Each of the records under
`refused` makes none, and differs in one thing from one of those under `accepted`, which each make
one: how many protocols there are, the static naturals that are given or taken, the output, the
relation, the claim, the witness, what the verifier hears or asks, and the slot. That nothing is to
be decided of these beside it is what the proofs of `QuodSchemes.Record.OverLine` say.

Three of these records name an oracle message, and a deployment over the line alone holds no kind of
one. Where a deployment holds the kind, a verifier may hear such a message, and no claim has one
(`held`); a relation may have one as its witness (`QuodSchemesTests.Record.Instance`,
`holding_made`).

Most of the records have a protocol of a text in them: one of the test text `shapes.quod`, whose
protocols have each one coin and one form that something refuses, or the protocol of the equal ratio
whose verifier asks a hash. Projection writes the programs of each. A text gives a relation only of
its protocol, so a record with another relation is no record of a text; what is decided is decided
of records. Such a relation is written here as code that reads neither the claim nor the witness
(`relating`). The relation of each record is checked code at its own vocabulary, but for the one
that is named for this (`relations_checked`).

That the hearer, the decision and the program that speaks of a record are the programs of its
protocol is no part of a check either: it follows from making the instance
(`Quod.Datum.Scheme.programs_of_made`), at the vocabulary that the catalogue means. At the
vocabulary of its own description the protocol of the equality of two logarithms has no hearer.
-/

namespace QuodSchemesTests.Record.Checks

open Demonstrandum Demonstrandum.Source Quod.Datum QuodTests.Cli.Shapes
open QuodSchemes QuodSchemes.OverLine
open QuodLibrary (catalogue provers)

set_option maxRecDepth 100000

/-! ## The lists -/

/-- The parts of what is decided of a deployment, in their order: what carries, what is committed
to, and what else is used. -/
def deploymentParts (catalogue : Catalogue) (choices : DeploymentChoices) : List Bool :=
  [decide (choices.carrier.transport?.map (·.unit) = some QuodLibrary.Transport.record.name),
    choices.commitments.isEmpty, choices.uses.all (countsNothing catalogue)]

/-- **That a deployment is over the line alone is the conjunction of these parts.** -/
theorem overLine_parts (catalogue : Catalogue) (choices : DeploymentChoices) :
    overLine catalogue choices = (deploymentParts catalogue choices).all id := by
  simp [overLine, deploymentParts, Bool.and_assoc]

/-- The parts of what is decided of the program that speaks, in their order: what it takes, and what
it asks. None where it or the relation has not two parameters. -/
def speakerParts (text : Scheme) : List Bool :=
  match text.relation.signature.parameters, text.speaker.signature.parameters with
  | [_, witness], [_, known] =>
    [decide (witness = known),
      text.speaker.signature.interface.keys.all
        ([Core.send.key, Core.getCoin.key, Core.sample.key].contains ·)]
  | _, _ => []

/-- **What completeness asks of the program that speaks is the conjunction of these parts.** -/
theorem lineProves_parts (text : Scheme) :
    lineProves text = ((speakerParts text).all id && !(speakerParts text).isEmpty) := by
  unfold lineProves speakerParts
  generalize text.relation.signature.parameters = parameters
  generalize text.speaker.signature.parameters = spoken
  split <;> simp_all

/-- The parts of what is decided of a goal, in their order: the property, the reductions, and the
algorithm. -/
def goalParts (goal : Goal Resolved) (property : Key) : List Bool :=
  [decide (goal.property = property), goal.reductions.isEmpty, goal.construction.isNone]

/-- **The form of a goal is the conjunction of these parts.** -/
theorem plainGoal_parts (goal : Goal Resolved) (property : Key) :
    plainGoal goal property = (goalParts goal property).all id := by
  simp [plainGoal, goalParts, Bool.and_assoc]

/-! ## The records -/

/-- The record of the equal ratio over the line. -/
abbrev ratio : Scheme := EqualRatioLine.Line.scheme

/-- **The plain record**: the plain protocol of the test text and its relation, with what the equal
ratio chooses of the deployment. -/
def plain : Scheme where
  stages := [Plain.linked]
  relation := Kept.linked
  choices := ratio.choices
  numbers := []
  goals := []

/-- Whether a record makes an instance and a prover, at the library's catalogue or another. -/
def makes (text : Scheme) (naturals : List Nat) (catalogue : Catalogue := catalogue)
    (provers : Provers := provers) : Bool :=
  (text.made naturals catalogue provers).isSome

/-- **The records of the texts pass every part**: the plain one, the equal ratio, the equality of
two logarithms and the repeated round. -/
example : [plain, ratio, EqualLogarithm.Line.scheme, RepeatedRound.Rounds.scheme].map
      (fun text => (deploymentParts catalogue text.choices, speakerParts text)) =
    List.replicate 4 ([true, true, true], [true, true]) := by decide +kernel

/-! ## The deployment -/

/-- The line's unit under another name. -/
def renamed : CatalogueUnit where
  record := { QuodLibrary.Transport.record with name := ⟨key% "pipe", 1⟩ }
  meaning := QuodLibrary.Transport.unit.meaning
  lawful use capacity placed means :=
    { QuodLibrary.Transport.unit.lawful use capacity placed means with }

/-- What makes provers of the line's unit, under that name. -/
def renamedProving : ProvingUnit where
  record := renamed.record
  runs := QuodLibrary.Transport.proving.runs
  lawful use capacity placed runs :=
    { QuodLibrary.Transport.proving.lawful use capacity placed runs with }

/-- The tree of hashes as a unit that a protocol asks: the queries of its hashes are counted. -/
def asked : CatalogueUnit where
  record := { QuodLibrary.HashTree.record with name := ⟨key% "asked", 1⟩, part := .protocol }
  meaning := QuodLibrary.HashTree.unit.meaning
  lawful use capacity placed means :=
    { QuodLibrary.HashTree.unit.lawful use capacity placed means with }

/-- The plain record over another carrier. -/
def over (carrier : Carrier) : Scheme := { plain with choices := { plain.choices with carrier } }

/-- The use of a transport at some arguments, as the equal ratio has it at a slot of 64 bytes. -/
def line (sizes : List Nat) (unit : UnitName := QuodLibrary.Transport.record.name) : Carrier :=
  .line [4] ⟨key% "line", unit, sizes, [.named key% "sha2-256.mgf1"]⟩

/-- The plain record that uses the tree of hashes beside the line. -/
def beside : Scheme :=
  { plain with choices := { plain.choices with
    uses := ⟨key% "tree", asked.record.name, [32], [.named key% "sha2-256.mgf1"]⟩ ::
      plain.choices.uses } }

/-- **Each part of the deployment refuses by itself a record that makes an instance.** In the order
of the parts: one over the line's unit under another name, at a catalogue that has it there; the
record of the opened entry, which commits to a vector; and one that uses a unit whose queries are
counted, at a catalogue that has such a unit for a protocol. -/
theorem deployment_alone :
    [(makes (over (line [64] renamed.record.name)) [] (renamed :: catalogue)
          (renamedProving :: provers),
        deploymentParts (renamed :: catalogue) (over (line [64] renamed.record.name)).choices),
      (makes OpenedEntry.Entry.scheme [],
        deploymentParts catalogue OpenedEntry.Entry.scheme.choices),
      (makes beside [] (asked :: catalogue), deploymentParts (asked :: catalogue) beside.choices)] =
    (List.range 3).map fun part => (true, (List.range 3).map (· != part)) := by decide +kernel

/-! ## The program that speaks -/

/-- The hash of the line, at the slot and the capacity of the plain record. -/
abbrev hash : OperationDecl := QuodLibrary.Transport.hash 64 1

/-- The plain protocol with a role that is said to ask the hash of the line: the prover, which is
the role 0, or the verifier. What a role is said to ask is an upper bound, so the protocol passes
its check: neither asks anything. -/
def asking (role : Nat) : ResolvedDescription :=
  let signature := Plain.description.signature
  .mk { Plain.description with
    vocabulary := { Plain.description.vocabulary with operations := [hash] }
    signature := { signature with
      roles := signature.roles.modify role ({ · with own := ⟨[hash.key], []⟩ }) } } 0 [] [] [] [] []

/-- **Each part of the program that speaks refuses by itself a record that makes an instance**: one
whose relation has a witness of another type than what the program is given, and one whose prover
may ask the hash of the line. -/
theorem speaker_alone :
    [({ plain with relation := QuodTests.Cli.Row.All.linked } : Scheme),
        { plain with stages := [asking 0] }].map
      (fun text => (makes text [], deploymentParts catalogue text.choices, speakerParts text)) =
    [(true, [true, true, true], [false, true]), (true, [true, true, true], [true, false])] := by
  decide +kernel

/-! ## The goal -/

/-- **Making the instance reads no goal.** -/
theorem made_of_goals (text : Scheme) (goals : List (Goal Resolved)) (naturals : List Nat)
    (catalogue : Catalogue) (provers : Provers) :
    ({ text with goals } : Scheme).made naturals catalogue provers =
      text.made naturals catalogue provers := rfl

/-- **Each part of the form of a goal refuses by itself**: the goal of soundness of the equal ratio
as one of completeness, with a reduction to a problem, and with an algorithm. -/
theorem goal_alone :
    let goal := ratio.goals[(⟨0, Nat.zero_lt_two⟩ : Fin ratio.goals.length)]
    let algorithm : Constructed Resolved :=
      ⟨key% "rewind", ratio.relation, .natural (.literal 1), .natural (.literal 0)⟩
    goalParts goal Property.soundness = [true, true, true] ∧
      [goalParts goal Property.completeness,
        goalParts { goal with reductions := [⟨algorithm, key% "problem", []⟩] } Property.soundness,
        goalParts { goal with construction := some algorithm } Property.soundness] =
      (List.range 3).map fun part => (List.range 3).map (· != part) := by decide +kernel

/-! ## What making the instance asks -/

/-- The type of the claim and of the witness of the plain protocol. -/
abbrev field : Ty := .primitive key% "field"

/-- The type of a handle of the oracle message of the test text. -/
def marked : Ty := .handle key% "marks" [] []

/-- A type with no value: the naturals below zero. -/
def empty : Ty := .bounded (.literal 0)

/-- Code of a relation, at a number of static naturals: it gives what its body does. It has the
vocabulary of the plain record's relation, or that and an operation that it is said to ask, or
another. -/
def relation (naturals : Nat) (parameters : List Ty) (result : Ty) (body : Body)
    (asks : List OperationDecl := []) (vocabulary : Vocabulary := Kept.code.vocabulary) :
    Resolved :=
  .mk { vocabulary := { vocabulary with operations := asks }
        families := [], interfaces := [], slots := [], packages := []
        signature := ⟨naturals, parameters, result, ⟨asks.map (·.key), []⟩⟩
        body } 0 [] [] [] []

/-- The body that gives true. -/
def holds : Body := .mk [.compute .bool (.boolean true)] 0

/-- The body that gives a number. -/
def counts : Body := .mk [.compute .nat (.natural (.literal 1))] 0

/-- **A relation of a claim and a witness of two types** that holds of every two. -/
def relating (claim witness : Ty) : Resolved := relation 0 [claim, witness] .bool holds

/-- The plain protocol with static naturals of its own and of what surrounds it, beside a relation
that takes some. -/
def sized (own surrounding related : Nat) : Scheme :=
  let signature := { Plain.description.signature with naturals := own }
  { plain with
    stages := [.mk { Plain.description with signature } surrounding [] [] [] [] []]
    relation := relation related [field, field] .bool holds }

/-- **Records that make an instance**, each with its static naturals: every one under `refused`
differs from one of these in one thing. -/
def accepted : List (Scheme × List Nat) :=
  [(plain, []), (ratio, []), (RepeatedRound.Rounds.scheme, [2, 255]),
    ({ plain with relation := relating field field }, []), (sized 0 0 0, []), (sized 1 0 1, [7]),
    ({ plain with stages := [asking 0] }, [])]

/-- **The records that make no instance**, each with what it differs in from one that makes one, and
the static naturals. -/
def refused : List (String × Scheme × List Nat) :=
  [("two protocols", { plain with stages := plain.stages ++ plain.stages }, []),
    ("a static natural that the scheme does not take", plain, [7]),
    ("one, where the scheme takes two", RepeatedRound.Rounds.scheme, [2]),
    ("one, where the protocol takes none", sized 0 0 1, [7]),
    ("one, where the relation takes none", sized 1 0 0, [7]),
    ("one that the protocol takes for what surrounds it", sized 0 1 1, [7]),
    ("none, where the protocol takes one for what surrounds it", sized 0 1 0, []),
    ("a protocol that gives a result", { plain with stages := [Giving.linked] }, []),
    ("the relation of another protocol", { plain with relation := ratio.relation }, []),
    ("a relation of four parameters", { ratio with relation := EqualRatioLine.check.linked }, []),
    ("a relation that gives a number",
      { plain with relation := relation 0 [field, field] .nat counts }, []),
    ("a relation that is no checked code: it gives its claim for a Boolean",
      { plain with relation := relation 0 [field, field] .bool (.mk [] 1) }, []),
    ("a relation that is said to ask the hash of the line",
      { plain with relation := relation 0 [field, field] .bool holds [hash] }, []),
    ("a relation whose witness is an oracle message of a kind that the deployment does not hold",
      { plain with relation := relation 0 [field, marked] .bool holds [] Held.code.vocabulary },
      []),
    ("a claim that holds such a message",
      { plain with stages := [Handed.linked], relation := Held.linked }, []),
    ("a verifier that hears such a message", { plain with stages := [Unread.linked] }, []),
    ("a claim of a type with no value",
      { plain with stages := [Unclaimed.linked], relation := relating empty field }, []),
    ("a prover whose witness is of a type with no value",
      { plain with stages := [Empty.linked] }, []),
    ("a verifier that is said to ask the hash of the line",
      { plain with stages := [asking 1] }, []),
    ("a verifier that asks a hash that the deployment does not have",
      { ratio with stages := [EqualRatio.Proving.linked] }, []),
    ("a slot with no room for the coin", over (line [1]), []),
    ("a slot of no bytes", over (line [0]), []),
    ("a transport with no slot", over (line []), []),
    ("a transport with two", over (line [64, 64]), [])]

/-- Whether the relation of a record is checked code at its own vocabulary. -/
def relationChecked (text : Scheme) : Bool :=
  match text.relation with
  | .mk written .. => text.relation.checked written.vocabulary true

/-- **Each of them makes no instance, and what is decided beside it does not say so**: their
deployments are over the line alone. Those that they differ from make one. -/
theorem refused_none :
    accepted.map (fun (text, naturals) => (makes text naturals, overLine catalogue text.choices)) =
        List.replicate accepted.length (true, true) ∧
      refused.map (fun (_, text, naturals) =>
          (makes text naturals, overLine catalogue text.choices)) =
        List.replicate refused.length (false, true) := by decide +kernel

/-- **The relation of each is checked code by itself**, at its own vocabulary, but that of the one
that is named for it. -/
theorem relations_checked :
    accepted.all (fun (text, _) => relationChecked text) = true ∧
      (refused.filter fun (_, text, _) => !relationChecked text).map (·.1) =
        ["a relation that is no checked code: it gives its claim for a Boolean"] := by
  decide +kernel

/-- A record that commits to the oracle message of the test text, with a tree of hashes. -/
def holding (text : Scheme) : Scheme :=
  { text with choices := { text.choices with
    commitments := [⟨marks.kind, QuodLibrary.HashTree.record.name, [32],
      [.named key% "sha2-256.mgf1"]⟩] } }

/-- **A claim holds no message, whatever a deployment commits to.** Where it commits to the message
of the test text, the record whose verifier hears one makes an instance, and the one whose claim
holds one makes none. The plain record makes none there, since its protocol has no such message. -/
theorem held :
    [{ plain with stages := [Unread.linked] },
        { plain with stages := [Handed.linked], relation := Held.linked }, plain].map
      (fun text => makes (holding text) []) = [true, false, false] := by decide +kernel

/-! ## The programs of a record -/

/-- **The programs of the record of the equal ratio are those of its protocol**, at whatever
vocabulary the catalogue means by its choices. -/
example {v : Vocabulary} {a : Assembly v}
    (means : catalogue.assembly ratio.choices (ratio.capacity []) = some ⟨v, a⟩) :
    ∃ stage, ratio.stages.getLast? = some stage ∧ stage.hearer? v = some ratio.hearer ∧
      stage.roleProgram? v .decide = some ratio.decision ∧
      stage.roleProgram? v (.live (CheckedScheme.speakers stage.source.signature)) =
        some ratio.speaker :=
  Scheme.programs_of_made EqualRatioLine.Record.made means

/-- It is so at that vocabulary and not at every one: the protocol of the equality of two
logarithms has no hearer and no decision at the vocabulary of its own description, since the check
that it calls mentions a function that no line of the protocol does. -/
example :
    EqualLogarithm.Exchange.linked.hearer? EqualLogarithm.Exchange.description.vocabulary = none ∧
      EqualLogarithm.Exchange.linked.roleProgram? EqualLogarithm.Exchange.description.vocabulary
        .decide = none := by decide +kernel

end QuodSchemesTests.Record.Checks
