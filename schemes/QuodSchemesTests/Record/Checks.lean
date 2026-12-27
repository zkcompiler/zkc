module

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

The checks of a record over the line (`QuodSchemes.OverLine.lineReady`, and `lineProves` beside it
for completeness) are conjunctions. Here the parts of three of them stand in lists: of the form of
the protocol and the relation (`stageShape`), of the numbers (`numbersFit`), and of the program
that speaks (inside `lineProves`). Each check is the conjunction of its list, by a theorem, and for
each part but one a record fails that part and no other of its list.

The records have a protocol of a text in them: one of the test text `shapes.quod`, whose protocols
have each one coin and one form that a check refuses, or the protocol of the equal ratio whose
verifier asks a hash. Projection writes the programs of each. Where a part reads the relation
alone, the record is the plain one with one field of the signature of its relation changed. A text
gives a relation only of a protocol, so such a record is no record of a text; the checks are of
records.

The part with no record of its own is the first of the numbers: the blocks are counted. Counting
blocks refuses no step of its own, and the record here that fails it, the repeated round at one
static natural, where the protocol does not stand, fails the room of a slot too.

The parts of `lineReady` beside these two lists, and the one of `lineProves`, are about the
programs of the instance; `QuodSchemesTests.RepeatedRound.Record` says where each is refused.

That the hearer, the decision and the program that speaks of a record are the programs of its
protocol is no part of a check: it follows from making the instance
(`Quod.Datum.Scheme.programs_of_made`), at the vocabulary that the catalogue means. At the
vocabulary of its own description the protocol of the equality of two logarithms has no hearer.
-/

namespace QuodSchemesTests.Record.Checks

open Demonstrandum Demonstrandum.Source Quod.Datum QuodTests.Cli.Shapes
open QuodSchemes QuodSchemes.OverLine

set_option maxRecDepth 100000

/-! ## The lists -/

/-- The parts of what is decided of the form, in its order; none where the record has not one
protocol and a relation of two parameters. -/
def shapeParts (text : Scheme) (naturals : List Nat) : List Bool :=
  match text.stages, text.relation.signature.parameters with
  | [stage], [claim, witness] =>
    [decide (stage.source.signature.naturals = naturals.length),
      decide (naturalsOf stage = naturals.length),
      decide (claim = stage.source.signature.claim),
      decide (stage.source.signature.output = .tuple []),
      decide (text.relation.signature.result = .bool),
      claim.isData (fun _ => false), witness.isData (fun _ => false),
      text.hearer.signature.interface.keys.all ([Core.coin.key, Core.receive.key].contains ·),
      decide (text.decision.signature.interface.keys = [])]
  | _, _ => []

/-- **The check of the form is the conjunction of its parts.** -/
theorem stageShape_parts (text : Scheme) (naturals : List Nat) :
    stageShape text naturals =
      ((shapeParts text naturals).all id && !(shapeParts text naturals).isEmpty) := by
  unfold stageShape shapeParts
  generalize text.stages = stages
  generalize text.relation.signature.parameters = parameters
  split <;> split <;> simp_all [Bool.and_assoc]

/-- The parts of what is decided of the numbers, in its order. -/
def numberParts (sizesOf : Key → Option Nat) (text : Scheme) (naturals : List Nat)
    (width capacity : Nat) : List Bool :=
  match text.stages, text.relation.signature.parameters with
  | [stage], [claim, _] =>
    [(stage.tally blockTally naturals (0, false)).isSome,
      (stage.tally (coinTally (coinReduces sizesOf width) capacity) naturals 0).isSome,
      valuedAt naturals claim]
  | _, _ => []

/-- **The check of the numbers is the conjunction of its parts.** -/
theorem numbersFit_parts (sizesOf : Key → Option Nat) (text : Scheme) (naturals : List Nat)
    (width capacity : Nat) :
    numbersFit sizesOf text naturals width capacity =
      ((numberParts sizesOf text naturals width capacity).all id &&
        !(numberParts sizesOf text naturals width capacity).isEmpty) := by
  unfold numbersFit numberParts
  generalize text.stages = stages
  generalize text.relation.signature.parameters = parameters
  split <;> split <;> simp_all [Bool.and_assoc]

/-- The parts of what is decided of the program that speaks, in its order. -/
def speakerParts (text : Scheme) (naturals : List Nat) : List Bool :=
  match text.relation.signature.parameters, text.speaker.signature.parameters with
  | [_, witness], [_, known] =>
    [decide (witness = known), valuedAt naturals witness,
      text.speaker.signature.interface.keys.all
        ([Core.send.key, Core.getCoin.key, Core.sample.key].contains ·)]
  | _, _ => []

/-- **The check beside the first for completeness is that the prover runs the code of the model, and
the conjunction of these parts.** -/
theorem lineProves_parts (catalogue : Catalogue) (provers : Provers) (text : Scheme)
    (naturals : List Nat) :
    lineProves catalogue provers text naturals =
      match text.made naturals catalogue provers,
          catalogue.assembly text.choices (text.capacity naturals) with
      | some (_, prover), some ⟨_, a⟩ =>
        a.model.runsCode false naturals prover &&
          ((speakerParts text naturals).all id && !(speakerParts text naturals).isEmpty)
      | _, _ => false := by
  unfold lineProves speakerParts
  generalize text.relation.signature.parameters = parameters
  generalize text.speaker.signature.parameters = spoken
  cases text.made naturals catalogue provers with
  | none => rfl
  | some pair =>
    cases catalogue.assembly text.choices (text.capacity naturals) with
    | none => rfl
    | some table =>
      obtain ⟨_, prover⟩ := pair
      obtain ⟨v, a⟩ := table
      show (_ && _) = (_ && _)
      congr 1
      split <;> simp_all [Bool.and_assoc]

/-! ## The records -/

/-- The record of the equal ratio over the line. -/
abbrev ratio : Scheme := EqualRatioLine.Line.scheme

/-- **The plain record**: the plain protocol of the test text and its relation, with what the equal
ratio chooses of the deployment, which no part here reads. -/
def plain : Scheme where
  stages := [Plain.linked]
  relation := Kept.linked
  choices := ratio.choices
  numbers := []
  goals := []

/-- Linked code with its signature changed. -/
def signed (change : Signature → Signature) : Resolved → Resolved
  | .mk written naturals families interfaces slots packages =>
    .mk { written with signature := change written.signature } naturals families interfaces slots
      packages

/-- The plain record with the signature of its relation changed. -/
def related (change : Signature → Signature) : Scheme :=
  { plain with relation := signed change plain.relation }

/-- The plain protocol as one that takes a static natural before its own. -/
def outer : ResolvedDescription :=
  match Plain.linked with
  | .mk description _ families interfaces definitions kinds protocols =>
    .mk description 1 families interfaces definitions kinds protocols

/-- The type of a handle of the oracle message of the test text. -/
def marked : Ty := .handle key% "marks" [] []

/-- A type with no value: the naturals below zero. -/
def empty : Ty := .bounded (.literal 0)

/-- Sizes at which a coin of every type fits a slot of 64 bytes and not one of a byte. -/
def sizes : Key → Option Nat := fun _ => some (2 ^ 255 - 19)

/-! ## The form -/

/-- **The records of the texts pass every part**: the plain one, the equal ratio and the equality of
two logarithms. -/
example : [shapeParts plain [], shapeParts ratio [], shapeParts EqualLogarithm.Line.scheme []] =
    List.replicate 3 (List.replicate 9 true) := by decide +kernel

/-- **Each part of the form refuses by itself.** In the order of the parts: a protocol that takes a
static natural before its own, at one natural, which the description does not take, and at none,
which the protocol does not stand at; a relation whose claim is of another type; a protocol that
gives a result; a relation that gives a number; a claim that holds an oracle message; a relation
whose witness is an oracle message; a verifier that hears an oracle message; and the protocol of
the equal ratio whose verifier asks a hash. -/
example :
    [shapeParts { plain with stages := [outer] } [7],
      shapeParts { plain with stages := [outer] } [],
      shapeParts (related fun s => { s with parameters := .nat :: s.parameters.drop 1 }) [],
      shapeParts { plain with stages := [Giving.linked] } [],
      shapeParts (related ({ · with result := .nat })) [],
      shapeParts { plain with stages := [Handed.linked], relation := Held.linked } [],
      shapeParts (related fun s => { s with parameters := s.parameters.take 1 ++ [marked] }) [],
      shapeParts { plain with stages := [Unread.linked] } [],
      shapeParts { ratio with stages := [EqualRatio.Proving.linked] } []] =
    (List.range 9).map fun part => (List.range 9).map (· != part) := by decide +kernel

/-- **A record with two protocols, or with a relation of four parameters, has no part and does not
pass**; the record of the opened entry fails the two parts on what the verifier asks. -/
example : shapeParts { plain with stages := plain.stages ++ plain.stages } [] = [] ∧
    shapeParts { ratio with relation := EqualRatioLine.check.linked } [] = [] ∧
    stageShape { ratio with relation := EqualRatioLine.check.linked } [] = false ∧
    shapeParts OpenedEntry.Entry.scheme [] =
      [true, true, true, true, true, true, true, false, false] := by decide +kernel

/-! ## The numbers -/

/-- **Each part of the numbers but the first refuses by itself**: a slot of one byte has no room
for the coin, and a claim of a type with no value is no claim. At one static natural, where the
protocol of the repeated round does not stand, neither the blocks are counted nor a slot is found
to have room. -/
example :
    [numberParts sizes plain [] 64 1, numberParts sizes plain [] 1 1,
      numberParts sizes
        { related (fun s => { s with parameters := empty :: s.parameters.drop 1 }) with
          stages := [Unclaimed.linked] } [] 64 1,
      numberParts sizes RepeatedRound.Rounds.scheme [2] 64 1] =
    [[true, true, true], [true, false, true], [true, true, false], [false, false, true]] := by
  decide +kernel

/-- The record with the claim of no value passes the form: the part of the numbers alone refuses
it. -/
example : stageShape
    { related (fun s => { s with parameters := empty :: s.parameters.drop 1 }) with
      stages := [Unclaimed.linked] } [] = true := by decide +kernel

/-! ## The program that speaks -/

/-- **Each part of the program that speaks refuses by itself**: a relation whose witness is of
another type than what the program is given; a witness of a type with no value, which the program
of a protocol of that witness is given; and the program of the equal ratio whose prover asks a
hash. The plain record and the equal ratio pass the three. -/
example :
    [speakerParts plain [], speakerParts ratio [],
      speakerParts (related fun s => { s with parameters := s.parameters.take 1 ++ [.bool] }) [],
      speakerParts
        { related (fun s => { s with parameters := s.parameters.take 1 ++ [empty] }) with
          stages := [Empty.linked] } [],
      speakerParts { ratio with stages := [EqualRatio.Proving.linked] } []] =
    [[true, true, true], [true, true, true], [false, true, true], [true, false, true],
      [true, true, false]] := by decide +kernel

/-! ## The programs of a record -/

/-- **The programs of the record of the equal ratio are those of its protocol**, at whatever
vocabulary the catalogue means by its choices. -/
example {v : Vocabulary} {a : Assembly v}
    (means : QuodLibrary.catalogue.assembly ratio.choices (ratio.capacity []) = some ⟨v, a⟩) :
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
