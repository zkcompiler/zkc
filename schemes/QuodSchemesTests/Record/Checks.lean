module

public import QuodTests.Support.PrintedText
import QuodSchemes.EqualLogarithm.Datum
import QuodSchemes.EqualRatio.Datum
import QuodSchemes.EqualRatioLine.Datum
import QuodSchemes.OpenedEntry.Datum
import QuodSchemes.RepeatedRound.Datum
import QuodSchemes.Record.OverLine
import QuodSchemesTests.EqualRatioLine.Record
import QuodSchemesTests.Support.Units

/-!
# What is decided of a record over the line, part by part

The checks of a record over the line (`QuodSchemes.OverLine.lineReady`, and `lineProves` beside it
for completeness) are conjunctions. Here the parts of three of them stand in lists: of the form of
the protocol and the relation (`stageShape`), of the numbers (`numbersFit`), and of the program
that speaks (inside `lineProves`). Each check is the conjunction of its list, by a theorem, and for
each part but one a record fails that part and no other of its list.

The records are those of the texts of this tree with one thing of another text in them: a relation
or a protocol that a longer text of the equal ratio over the line gives, the relation of the
equality of two logarithms, the protocol of the equal ratio whose verifier asks a hash, and the
record of a text of the opened entry with one passage changed. A text gives a relation only of a
protocol, so the records with another relation are no record of a text; the checks are of records.

The part with no record of its own is the first of the numbers: the blocks are counted. Counting
blocks refuses no step, so it fails only where the protocol does not stand at the static naturals,
and there no slot is found to have room either.

The parts of `lineReady` beside these two lists, and the one of `lineProves`, are about the
programs of the instance; `QuodSchemesTests.RepeatedRound.Record` says where each is refused.

That the hearer, the decision and the program that speaks of a record are the programs of its
protocol is no part of a check: it follows from making the instance
(`Quod.Datum.Scheme.programs_of_made`), at the vocabulary that the catalogue means. At the
vocabulary of its own description the protocol of the equality of two logarithms has no hearer.
-/

namespace QuodSchemesTests.Record.Checks

open Demonstrandum Demonstrandum.Source Quod.Datum Quod.Frontend QuodTests.Frontend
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

/-- Sizes at which a coin of every type fits a slot of 64 bytes. -/
def sizes : Key → Option Nat := fun _ => some (2 ^ 255 - 19)

/-- The text of the equal ratio over the line with a kind of oracle message, five definitions that
take a claim and one thing more, and three protocols more. -/
def longer : List Nat :=
  (changed_characters% "../../QuodSchemes/EqualRatioLine/equal_ratio_line.quod"
    "use arithmetic 1
" "use arithmetic 1
kind marks = sequence::item<4, nat>
") ++ characters% "
def number(claim: Claim, x: field) -> field:
    return x
def handle(claim: Claim, marked: Oracle<marks>) -> bool:
    return true
def truth(claim: Claim, x: bool) -> bool:
    return x
def nothing(claim: Claim, x: index<0>) -> bool:
    return true
def nowhere(claim: index<0>, x: field) -> bool:
    return true
protocol Giving roles(P, public V)(claim: Claim @(P, V), x: field @P) -> kept: field @all:
    c <- draw field from V to P
    return c
protocol Empty roles(P, public V)(claim: Claim @(P, V), x: index<0> @P):
    c <- draw field from V to P
protocol Unclaimed roles(P, public V)(claim: index<0> @(P, V), x: field @P):
    c <- draw field from V to P
"

/-- The records of the equal ratio with a relation and a protocol of the longer text in them, each
by the names of the two; the record's own where a name is none. -/
def varied (pairs : List (Option Key × Option Key)) : Option (List Scheme) :=
  (valueOf (fun made => pairs.mapM fun (relation, stage) => do
    let relation ← match relation with
      | some name => (made.definitions.find? (·.name == name)).bind (·.linked)
      | none => some ratio.relation
    let stages ← match stage with
      | some name => ((made.protocols.find? (·.name == name)).bind (·.linked)).map ([·])
      | none => some ratio.stages
    pure { ratio with relation, stages }) (elaborateWith textUnits longer textRecords)).join

/-- The protocol of the equal ratio as one that takes a static natural before its own. -/
def outer : ResolvedDescription :=
  match EqualRatioLine.Exchange.linked with
  | .mk description _ families interfaces definitions kinds protocols =>
    .mk description 1 families interfaces definitions kinds protocols

/-- The record of a text of the opened entry with one passage changed. -/
def entry (text : List Nat) : Option Scheme :=
  (valueOf (·.schemes.head?.map (·.toScheme)) (elaborateWith textUnits text textRecords)).join

/-- The text of the opened entry with one passage changed. -/
local macro "entry% " old:str new:str : term =>
  `(changed_characters% "../../QuodSchemes/OpenedEntry/opened_entry.quod" $old $new)

/-! ## The form -/

/-- **The records of the texts pass every part**: the equal ratio and the equality of two
logarithms. -/
example : shapeParts ratio [] = List.replicate 9 true ∧
    shapeParts EqualLogarithm.Line.scheme [] = List.replicate 9 true := by decide +kernel

/-- **Each part of the form refuses by itself.** In the order of the parts: with a protocol that
takes a static natural before its own, at one natural, which the description does not take, and at
none, which the protocol does not stand at; with the relation of the equality of two
logarithms, whose claim is of another type; with a protocol that gives a result; with a relation
that gives a number; with a claim that holds an oracle message, in a text of the opened entry whose
verifier asks nothing; with a relation whose witness is an oracle message; with a verifier that
asks an entry of a committed vector, in a text of the opened entry that decides without it; and
with the protocol of the equal ratio whose verifier asks a hash. -/
example :
    [some (shapeParts { ratio with stages := [outer] } [7]),
      some (shapeParts { ratio with stages := [outer] } []),
      some (shapeParts { ratio with relation := EqualLogarithm.SameLogarithm.linked } []),
      (varied [(none, some key% "Giving"), (some key% "number", none)]).map
        (·.flatMap (shapeParts · [])),
      (entry (entry% "(claim: bool @(P, V), values: [nat; 4] @P):
    vector <- send values to V as oracle entries
    first <- draw Position from V to P
    second <- draw Position from V to P
    target <- draw index<2 ^ 128> from V to P
    guard @V accepts(vector, first, second, target, claim)
" "(claim: bool @(P, V), vector: Oracle<entries> @(P, V), values: [nat; 4] @P):
    first <- draw Position from V to P
    guard @V claim
")).map (shapeParts · []),
      (varied [(some key% "handle", none)]).map (·.flatMap (shapeParts · [])),
      (entry (entry% "    answer <- ask entries::query(vector, split.1)
" "    answer = 0
")).map (shapeParts · []),
      some (shapeParts { ratio with stages := [EqualRatio.Proving.linked] } [])] =
    [some [false, true, true, true, true, true, true, true, true],
      some [true, false, true, true, true, true, true, true, true],
      some [true, true, false, true, true, true, true, true, true],
      some ([true, true, true, false, true, true, true, true, true] ++
        [true, true, true, true, false, true, true, true, true]),
      some [true, true, true, true, true, false, true, true, true],
      some [true, true, true, true, true, true, false, true, true],
      some [true, true, true, true, true, true, true, false, true],
      some [true, true, true, true, true, true, true, true, false]] := by decide +kernel

/-- **A record with two protocols, or with a relation of four parameters, has no part and does not
pass**; the record of the opened entry, as its text has it, fails the two parts on what the
verifier asks. -/
example : shapeParts { ratio with stages := ratio.stages ++ ratio.stages } [] = [] ∧
    shapeParts { ratio with relation := EqualRatioLine.check.linked } [] = [] ∧
    stageShape { ratio with relation := EqualRatioLine.check.linked } [] = false ∧
    shapeParts OpenedEntry.Entry.scheme [] =
      [true, true, true, true, true, true, true, false, false] := by decide +kernel

/-! ## The numbers -/

/-- **Each part of the numbers but the first refuses by itself**: a slot of one byte has no room
for a coin of the equal ratio, and a claim of a type with no value is no claim. Where the protocol
does not stand at the static naturals, neither the blocks are counted nor a slot is found to have
room. -/
example :
    [some (numberParts sizes ratio [] 64 1), some (numberParts sizes ratio [] 1 1),
      (varied [(some key% "nowhere", some key% "Unclaimed")]).map
        (·.flatMap (numberParts sizes · [] 64 1)),
      some (numberParts sizes RepeatedRound.Rounds.scheme [2] 64 1)] =
    [some [true, true, true], some [true, false, true], some [true, true, false],
      some [false, false, true]] := by decide +kernel

/-! ## The program that speaks -/

/-- **Each part of the program that speaks refuses by itself**: a relation whose witness is of
another type than what the program is given; a witness of a type with no value, which the program
of a protocol of that witness is given; and the program of the equal ratio whose prover asks a
hash. The record of the equal ratio passes the three. -/
example :
    [some (speakerParts ratio []),
      (varied [(some key% "truth", none), (some key% "nothing", some key% "Empty")]).map
        (·.flatMap (speakerParts · [])),
      some (speakerParts { ratio with stages := [EqualRatio.Proving.linked] } [])] =
    [some [true, true, true], some ([false, true, true] ++ [true, false, true]),
      some [true, true, false]] := by decide +kernel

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
