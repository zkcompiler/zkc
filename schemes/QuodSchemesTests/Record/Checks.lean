module

import QuodTests.Cli.Row.Datum
import QuodTests.Cli.Shapes.Datum
import QuodSchemes.EqualLogarithm.Published
import QuodSchemes.OpenedEntry.Datum
import QuodSchemes.Record.OverLine
import QuodSchemes.SumCheck.Author.Given
import QuodSchemes.SumCheck.Datum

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
`holding_made`). In two others the verifier asks a hash that the deployment does not have, or the
prover is said to ask it. Where a deployment has it their protocols pass their check
(`asked_beside`).

Two things are the word of what makes provers: whether a slot has room for a coin (`room_by_word`),
and what the prover is (`prover_by_word`). So a theorem that speaks of one of them has the premise
that this holds the line's unit under its name (`deployed_of_overLine`,
`Quod.Datum.Scheme.prover_of_made`). **The theorem of soundness speaks of neither**, so it holds of
an instance that there is only where that word is not true (`narrow_sound`). The theorem of
completeness has the premise, which fails there (`not_listed`).

Most of the records have a protocol of a text in them: one of the test text `shapes.quod`, whose
protocols have each one coin and one form that something refuses. Projection writes the programs of
each. A text gives a relation only of its protocol, so a record with another relation is no record
of a text; what is decided is decided of records. Such a relation is written here as code that reads
neither the claim nor the witness (`relating`). The relation of each record is checked code at its
own vocabulary, but for the one that is named for this (`relations_checked`).

That the hearer, the decision and the program that speaks of a record are the programs of its
protocol is no part of a check either: it follows from making the instance
(`Quod.Datum.Scheme.programs_of_made`), at the vocabulary that the catalogue means. At the
vocabulary of its own description the protocol of the equality of two logarithms has no hearer.
-/

namespace QuodSchemesTests.Record.Checks

open Demonstrandum Demonstrandum.Source Quod.Datum QuodTests.Cli.Shapes
open QuodSchemes QuodSchemes.OverLine
open QuodLibrary (catalogue provers)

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

/-- The record of the equality of two logarithms. -/
abbrev logarithms : Scheme := EqualLogarithm.Line.scheme

/-- The record of sum-check, over tables. -/
abbrev table : Scheme := SumCheck.Table.scheme

/-- **The plain record**: the plain protocol of the test text and its relation, with what sum-check
chooses of the deployment. -/
def plain : Scheme where
  stages := [Plain.linked]
  relation := Kept.linked
  choices := table.choices
  numbers := []
  goals := []

/-- Whether a record makes an instance and a prover, at the library's catalogue or another. -/
def makes (text : Scheme) (naturals : List Nat) (catalogue : Catalogue := catalogue)
    (provers : Provers := provers) : Bool :=
  (text.made naturals catalogue provers).isSome

/-- **The records of the texts make an instance and pass every part**: the plain one, the equality
of two logarithms, and sum-check at two columns and eight rows. -/
example : [(plain, []), (logarithms, []), (table, [2, 3])].map (fun (text, naturals) =>
      (makes text naturals, deploymentParts catalogue text.choices, speakerParts text)) =
    List.replicate 3 (true, [true, true, true], [true, true]) := by decide +kernel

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

/-- The use of a transport at some arguments, as sum-check has it at a slot of 64 bytes. -/
def line (sizes : List Nat) (unit : UnitName := QuodLibrary.Transport.record.name) : Carrier :=
  .line [6] ⟨key% "line", unit, sizes, [.named key% "sha2-256.mgf1"]⟩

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

/-- The plain protocol with a role that is said to ask an operation, the hash of the line where no
other is named: the prover, which is the role 0, or the verifier. What a role is said to ask is an
upper bound, so the protocol passes its check: neither asks anything. -/
def asking (role : Nat) (operation : OperationDecl := hash) : ResolvedDescription :=
  let signature := Plain.description.signature
  .mk { Plain.description with
    vocabulary := { Plain.description.vocabulary with operations := [operation] }
    signature := { signature with
      roles := signature.roles.modify role ({ · with own := ⟨[operation.key], []⟩ }) } }
    0 [] [] [] [] []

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

/-- **Each part of the form of a goal refuses by itself**: the goal of soundness of the equality
of two logarithms as one of completeness, with a reduction to a problem, and with an algorithm. -/
theorem goal_alone :
    let goal := logarithms.goals[(⟨0, Nat.zero_lt_two⟩ : Fin logarithms.goals.length)]
    let algorithm : Constructed Resolved :=
      ⟨key% "rewind", logarithms.relation, .natural (.literal 1), .natural (.literal 0)⟩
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

/-- The hash of a leaf of the tree that a record has beside the line (`beside`). -/
abbrev leaf : OperationDecl := QuodLibrary.HashTree.leafHash key% "tree" 32

/-- **The plain protocol with a verifier that asks this hash** in what it decides: it asks it at no
bytes, and accepts whatever the answer is. -/
def hashing : ResolvedDescription :=
  let check := relation 0 [field] .bool (.mk [.compute .bytes (.bytes .empty),
    .op (QuodLibrary.Digest.digest 32) leaf.key ⟨[], []⟩ [0], .compute .bool (.boolean true)] 0)
    [leaf]
  let signature := Plain.description.signature
  .mk { Plain.description with
    vocabulary := { Plain.description.vocabulary with operations := [leaf] }
    slots := [check.source.signature]
    signature := { signature with decisionInterface := ⟨[leaf.key], []⟩ }
    body := .mk [.coin 1 field, .tell 0 [] [3], .shared (.compute (.tuple []) (.tuple []))]
      [0, 0, 0] }
    0 [] [] [(check, [])] [] []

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
  [(plain, []), (logarithms, []), (sized 2 0 2, [2, 255]),
    ({ plain with relation := relating field field }, []), (sized 0 0 0, []), (sized 1 0 1, [7]),
    ({ plain with stages := [asking 0] }, [])]

/-- **The records that make no instance**, each with what it differs in from one that makes one, and
the static naturals. -/
def refused : List (String × Scheme × List Nat) :=
  [("two protocols", { plain with stages := plain.stages ++ plain.stages }, []),
    ("a static natural that the scheme does not take", plain, [7]),
    ("one, where the scheme takes two", sized 2 0 2, [2]),
    ("one, where the protocol takes none", sized 0 0 1, [7]),
    ("one, where the relation takes none", sized 1 0 0, [7]),
    ("one that the protocol takes for what surrounds it", sized 0 1 1, [7]),
    ("none, where the protocol takes one for what surrounds it", sized 0 1 0, []),
    ("a protocol that gives a result", { plain with stages := [Giving.linked] }, []),
    ("a relation of a claim of another type", { plain with relation := relating .bool field }, []),
    ("a relation of four parameters",
      { logarithms with relation := EqualLogarithm.check.linked }, []),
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
      { plain with stages := [hashing] }, []),
    ("a prover that is said to ask a hash that the deployment does not have",
      { plain with stages := [asking 0 leaf] }, []),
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

/-- Whether the protocols of a record pass their check at the declarations of its deployment, and
whether it makes an instance. -/
def passes (text : Scheme) (catalogue : Catalogue) : Bool × Bool :=
  ((catalogue.assembly text.choices (text.capacity [])).any fun declared =>
      text.stages.all (CheckedScheme.stageAdmitted declared.1), makes text [] catalogue)

/-- **Neither protocol with this hash passes its check where the deployment does not have it**, and
both do where a tree beside the line has it, at a catalogue that has the tree for a protocol. There
the record whose prover may ask it makes an instance. The one whose verifier asks it makes none
there either: what a verifier over the line asks is the hash of the line and what checks a
commitment (`QuodLibrary.Transport.asks_of_wraps`). -/
theorem asked_beside :
    [asking 0 leaf, hashing].map (fun stage =>
      (passes { plain with stages := [stage] } catalogue,
        passes { beside with stages := [stage] } (asked :: catalogue))) =
    [((false, false), (true, true)), ((false, false), (true, false))] := by decide +kernel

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

/-! ## What makes the provers -/

/-- What makes provers of the line as the library has it, at a change of the purpose that a prover
is made at, and saying where `every` is true that a coin of every type is drawn. -/
def making (purpose : List UInt8 → List UInt8) (every : Bool) : ProvingUnit where
  record := QuodLibrary.Transport.record
  runs use capacity := (QuodLibrary.Transport.proving.runs use capacity).map fun placed =>
    { placed with proves := placed.proves.map fun proves =>
      { prover := fun whole uses given => proves.prover whole uses (purpose given)
        decodes := fun sizes type => every || proves.decodes sizes type } }
  lawful use capacity _ runs := by
    obtain ⟨own, given, rfl⟩ := Option.map_eq_some_iff.mp runs
    have lawful := QuodLibrary.Transport.proving.lawful use capacity own given
    exact
      { commits := lawful.commits
        alone := fun _ here => by
          obtain ⟨said, is, rfl⟩ := Option.map_eq_some_iff.mp here
          exact fun whole uses given => lawful.alone said is whole uses (purpose given)
        asks := fun _ here => by
          obtain ⟨said, is, rfl⟩ := Option.map_eq_some_iff.mp here
          exact fun whole uses given => lawful.asks said is whole uses (purpose given) }

/-- **Whether a slot has room for a coin is the word of what makes provers.** The record whose slot
has no room for its coin makes an instance beside one that says of the line that it draws every
coin, and none beside the same one that says what the line does. -/
theorem room_by_word : [true, false].map (fun every =>
    makes (over (line [1])) [] catalogue [making id every]) = [true, false] := by decide +kernel

/-- **Sum-check of a table over the residues of 17**, at slots of one byte, with the error of the
two: one element in 17 passes at a coin, and a slot is out by one part in 16. -/
def narrow : Scheme :=
  { table with
    choices := { table.choices with
      carrier := line [1]
      uses := [⟨key% "arithmetic", QuodLibrary.Arithmetic.record.name, [17, 1], []⟩] }
    goals := [{
      property := Property.soundness
      construction := none
      reductions := []
      error := .mul (.add (.count key% "line.queries") (.ratio (.parameter 1) (.literal 1)))
        (.ratio (.literal 1) (.literal 16)) }] }

/-- One byte does not reduce to such an element, so this too has an instance by that word alone. -/
theorem narrow_by_word : [true, false].map (fun every =>
    makes narrow [1, 1] catalogue [making id every]) = [true, false] := by decide +kernel

instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The relation of a table of one column and two rows with a sum, over the residues of 17. -/
abbrev Adds (claim : (Fin (2 ^ 1) → Fin 1 → ZMod 17) × ZMod 17 × Unit) (known : Unit) : Prop :=
  SumCheck.Author.Table.Related 1 1 claim known

/-- What is given for its soundness: the evidence of the text, which is over every field. -/
noncomputable def given : Soundness narrow 1 (QuodLibrary.Arithmetic.unitAt 17 1) [1, 1]
    (claim := SumCheckRules.Table.claim 1 1) (witness := SumCheckRules.Table.witness) Adds
    ((1 : Nat) / (17 : Nat)) where
  over := by decide +kernel
  takes := (parametersAt_tidy _ _).trans rfl
  described := SumCheck.Sum.linked
  last := rfl
  computes together stated known :=
    (SumCheckRules.Table.relates (meant together) 1 1 stated known).trans
      (SumCheck.Author.adds_iff (F := ZMod 17) 1 1 stated known)
  output := .tuple []
  proof together _ _ := ((SumCheck.Author.sumEvidence (noAnswers together) 1 1).change
    (fun stated related =>
      ⟨(), (SumCheck.Author.adds_iff (F := ZMod 17) 1 1 stated ()).mp related⟩)
    fun _ held => held).mono (share together _).le
  unrelated := ⟨((fun _ _ => 0, 1, ()) : (Fin (2 ^ 1) → Fin 1 → ZMod 17) × ZMod 17 × Unit),
    fun _ same => absurd (show (1 : ZMod 17) = ∑ _row : Fin (2 ^ 1), ∏ _column : Fin 1, 0 from same)
      (by decide)⟩

/-- **The theorem of soundness holds of that instance**, at the value of the goal's error: it asks
nothing of what makes provers (`sound_of_record`). -/
theorem narrow_sound {whole : Instance} {prover : Resolved}
    (made : narrow.made [1, 1] catalogue [making id true] = some (whole, prover)) :
    whole.Sound catalogue (QuodLibrary.Arithmetic.carrier (ZMod 17)) (SumCheckRules.Table.claim 1 1)
      SumCheckRules.Table.witness Adds fun budget =>
        (budget key% "line.queries" + (1 : Nat)) * ((1 : Nat) / (16 : Nat)) := by
  obtain ⟨valued, enough, small⟩ := of_covers (text := narrow) (sizes := [1, 1])
    (largest := (1 : Nat) / (17 : Nat)) (error := narrow.goals[0].error) (by decide +kernel)
  refine sound_of_record (text := narrow) QuodLibrary.catalogue_line ⟨0, Nat.one_pos⟩
    (by decide +kernel) made given.takes (fun means _ => Classical.choice ?_) valued enough
    given.unrelated small
  obtain ⟨wide, takes, plain, transport, use, all, carries, slot, named, numbers⟩ :=
    of_overUnit given.over
  refine ⟨.of_stage_placed made given.last
    (placed_units 1 _ _ takes all carries slot wide named numbers) ?_ means⟩
  rw [plain]
  exact fun together _ => stageSound (computes_of_same (carrier_meant together)
    (given.computes together)) (given.computes together) (given.proof together)

/-- **There the premise of the theorem of completeness fails** (`complete_of_record`): under the
line's name is another unit than the line's. The two say different things of a number below 251 at
a slot of one byte. -/
theorem not_listed :
    [making id true].find? (·.record.name = QuodLibrary.Transport.record.name) ≠
      some QuodLibrary.Transport.proving := by
  intro same
  let draws (unit : ProvingUnit) : Option Bool :=
    ((line [1]).transport?.bind fun use => (unit.runs use 1).bind (·.proves)).map
      (·.decodes (fun _ => none) (.bounded 251))
  have drawing : ∀ unit, some (making id true) = some unit → draws unit = some true := by
    rintro unit ⟨⟩
    decide +kernel
  exact absurd (drawing _ same) (by decide +kernel)

/-- **The prover is what that makes, and the instance is not.** Beside one that makes provers at
another purpose the plain record has the instance that it has beside the library's, and another
prover. -/
theorem prover_by_word :
    let made (provers : Provers) := plain.made [] catalogue provers
    let elsewhere := made [making (fun _ => [0]) false]
    made [making id false] = made provers ∧
      elsewhere.map (·.1) = (made provers).map (·.1) ∧
        elsewhere.map (·.2) ≠ (made provers).map (·.2) := by decide +kernel

/-! ## The programs of a record -/

/-- **The programs of the record of the equality of two logarithms are those of its protocol**, at
whatever vocabulary the catalogue means by its choices. -/
example {v : Vocabulary} {a : Assembly v}
    (means : catalogue.assembly logarithms.choices (logarithms.capacity []) = some ⟨v, a⟩) :
    ∃ stage, logarithms.stages.getLast? = some stage ∧ stage.hearer? v = some logarithms.hearer ∧
      stage.roleProgram? v .decide = some logarithms.decision ∧
      stage.roleProgram? v (.live (CheckedScheme.speakers stage.source.signature)) =
        some logarithms.speaker :=
  Scheme.programs_of_made EqualLogarithm.Published.made means

/-- It is so at that vocabulary and not at every one: the protocol of the equality of two
logarithms has no hearer and no decision at the vocabulary of its own description, since the check
that it calls mentions a function that no line of the protocol does. -/
example :
    EqualLogarithm.Exchange.linked.hearer? EqualLogarithm.Exchange.description.vocabulary = none ∧
      EqualLogarithm.Exchange.linked.roleProgram? EqualLogarithm.Exchange.description.vocabulary
        .decide = none := by decide +kernel

end QuodSchemesTests.Record.Checks
