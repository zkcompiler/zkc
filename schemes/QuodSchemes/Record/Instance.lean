module

public import Demonstrandum.Publication
public import Demonstrandum.Source.Supported
public import QuodLibrary.Transport.Proving
public import QuodSchemes.Record
import Demonstrandum.Publication.Carried
import Demonstrandum.Semantics.Types.Facts
import QuodLibrary.Transport.Types

/-!
# What the instance of a record is, over the line

A record makes its instance and its prover at a catalogue, with what makes provers beside it and
nothing else given (`Quod.Datum.Scheme.made`). Where its proof is carried by the line's unit, making
them has checked what a published statement asks of the instance beside the goal, whatever the
record commits to:

- the verifier is the one that the games run, at the types of the relation (`verifier_of_made`),
  since the line wraps every program to the same types (`QuodLibrary.Transport.types_of_wraps`);
- the instance is one that a statement can be about (`runsAt_of_made`): its deployment is closed,
  its verifier asks the services of the deployment and nothing of an interaction, and every run of
  it ends with a verdict.

What such an instance and the record's scheme have in common is then had at once
(`publishes_of_made`). A scheme writes that its record makes the instance, what its choices mean,
the types of its relation and what that computes. The deployment is the one that the catalogue makes
of the choices.

The model runs the prover too (`runsProver_of_made`), and the prover is the one that the games run
where the witness that it takes is one of the relation (`prover_of_made`). That is a premise: making
the two compares the claim of the relation with that of the protocol, and not the witness, which is
no part of a verifier. That the witness is data is a premise as well: the games read a relation of
data, and of the claim it follows, since the line takes no other (`typed_of_made`).
-/

namespace Quod.Datum.Scheme

open Demonstrandum QuodLibrary.Transport

public section

variable {text : Scheme} {naturals : List Nat} {catalogue : Catalogue} {provers : Provers}
  {whole : Instance} {prover : Resolved} {v : Vocabulary} {a : Assembly v}
  {claim witness : GroundTy}

/-- What a scheme's verifier is at choices over the line's unit, whatever they commit to: what the
line makes of the programs of the claim's stage, where the scheme has no setup. -/
private theorem wrapped_of_verifier {scheme : CheckedScheme} {choices : DeploymentChoices}
    {capacity : Nat} {verifier : Resolved}
    (carried : catalogue.find? (·.record.name = record.name) = some unit)
    (line : choices.carrier.transport?.map (·.unit) = some record.name)
    (makes : scheme.verifier v (catalogue.deployment provers choices capacity) = some verifier) :
    scheme.setupStage = none ∧ ∃ stage hearer decision width vocabulary uses purpose,
      scheme.claimStage = some stage ∧
        wrapped width capacity vocabulary uses purpose choices.format
          (.ofStage stage.source.signature hearer decision) = some verifier := by
  obtain ⟨stage, last, makes⟩ := Option.bind_eq_some_iff.mp makes
  obtain ⟨hearer, -, makes⟩ := Option.bind_eq_some_iff.mp makes
  obtain ⟨decision, -, makes⟩ := Option.bind_eq_some_iff.mp makes
  obtain ⟨empty, makes⟩ := Option.ite_none_right_eq_some.mp makes
  have bare : scheme.setupStage = none := by
    unfold CheckedScheme.context at empty
    split at empty
    · cases empty
    · assumption
  cases carrier : choices.carrier with
  | transcript | channel => rw [carrier] at line; cases line
  | line purpose transport =>
    rw [carrier] at line
    have named : transport.unit = record.name := Option.some.inj line
    simp only [Catalogue.verifier, carrier] at makes
    obtain ⟨_, -, makes⟩ := Option.bind_eq_some_iff.mp makes
    obtain ⟨uses, -, makes⟩ := Option.bind_eq_some_iff.mp makes
    obtain ⟨wraps, transports, makes⟩ := Option.bind_eq_some_iff.mp makes
    obtain ⟨placed, places, transports⟩ := Option.bind_eq_some_iff.mp transports
    rw [Catalogue.place, named, carried, Option.bind_some] at places
    obtain ⟨width, -, -, rfl⟩ := placed_of_meaning places
    cases transports
    exact ⟨bare, stage, hearer, decision, width, _, uses, purpose, last, makes⟩

/-- What a scheme's prover is at choices over the line's unit, whatever they commit to: what the
line makes of the programs of the claim's stage. -/
private theorem wrapped_of_prover {scheme : CheckedScheme} {choices : DeploymentChoices}
    {capacity : Nat} {prover : Resolved}
    (listed : provers.find? (·.record.name = record.name) = some proving)
    (line : choices.carrier.transport?.map (·.unit) = some record.name)
    (makes : scheme.prover v (catalogue.deployment provers choices capacity) = some prover) :
    ∃ stage decision speaker width vocabulary uses purpose, scheme.claimStage = some stage ∧
      wrappedProver width capacity vocabulary uses purpose choices.format stage.source.signature
        decision speaker = some prover := by
  obtain ⟨stage, last, makes⟩ := Option.bind_eq_some_iff.mp makes
  obtain ⟨decision, -, makes⟩ := Option.bind_eq_some_iff.mp makes
  obtain ⟨speaker, -, makes⟩ := Option.bind_eq_some_iff.mp makes
  have makes := (Option.ite_none_right_eq_some.mp makes).2
  cases carrier : choices.carrier with
  | transcript | channel => rw [carrier] at line; cases line
  | line purpose transport =>
    rw [carrier] at line
    have named : transport.unit = record.name := Option.some.inj line
    simp only [Catalogue.prover, carrier] at makes
    obtain ⟨_, -, makes⟩ := Option.bind_eq_some_iff.mp makes
    obtain ⟨uses, -, makes⟩ := Option.bind_eq_some_iff.mp makes
    obtain ⟨transports, places, makes⟩ := Option.bind_eq_some_iff.mp makes
    obtain ⟨placed, places, transports⟩ := Option.bind_eq_some_iff.mp places
    rw [Provers.place, named, listed, Option.bind_some] at places
    obtain ⟨width, -, -, rfl⟩ := proves_of_provingAt places
    cases transports
    exact ⟨stage, decision, speaker, width, _, uses, purpose, last, makes⟩

variable (line : text.choices.carrier.transport?.map (·.unit) = some record.name)
  (made : text.made naturals catalogue provers = some (whole, prover))
  (means : catalogue.assembly text.choices (text.capacity naturals) = some ⟨v, a⟩)
include line made means

/-- **The model of a record's deployment runs the prover that the record makes**, where what makes
provers has the line's under its name. Admission has checked the prover as code, it asks nothing of
an interaction, and it takes the naturals of the record. -/
theorem runsProver_of_made (listed : provers.find? (·.record.name = record.name) = some proving) :
    a.model.runsCode false naturals prover = true := by
  obtain ⟨-, -, -, -, v', a', means', -, proves, admitted, -⟩ := of_made made
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (Option.some.inj (means.symm.trans means'))
  obtain ⟨stage, _, _, _, _, _, _, last, makes⟩ := wrapped_of_prover listed line proves
  simp only [CheckedScheme.admitted, CheckedScheme.claimShaped, last, proves, Option.all,
    CheckedScheme.programAdmitted, Bool.and_eq_true, beq_iff_eq] at admitted
  exact Catalogue.runsCode_of_checked means admitted.1.2.1 (CheckedScheme.deployed_alone made)
    (admitted.1.1.1.1.2.1.symm.trans (types_of_proves makes naturals).1.symm)

variable (carried : catalogue.find? (·.record.name = record.name) = some unit)
include carried

/-- **The relation of a record that makes an instance is typed as the games read it**, where its
witness is data. It is one of the protocol's claim and gives a Boolean, which admission has
compared, and the line takes a claim that is data and has a value. -/
theorem typed_of_made (takes : parametersAt text.relation naturals = [claim, witness])
    (data : witness.isData = true) : (text.checkedAt naturals).RelationTyped claim witness := by
  obtain ⟨-, -, -, -, v', a', means', verifies, -, admitted, -⟩ := of_made made
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (Option.some.inj (means.symm.trans means'))
  obtain ⟨-, stage, _, _, _, _, _, _, last, makes⟩ := wrapped_of_verifier carried line verifies
  obtain ⟨only, one⟩ := stage_of_made made
  obtain rfl : only = stage := by
    simpa [CheckedScheme.claimStage, checkedAt, one] using last
  obtain ⟨rfl, gives⟩ := relation_of_made made one takes
  simp only [CheckedScheme.admitted, verifies, Option.any, CheckedScheme.programAdmitted,
    Bool.and_eq_true] at admitted
  obtain ⟨plain, inhabited⟩ := claim_of_wraps makes admitted.2.1
  exact ⟨takes, gives, by
    rw [GroundTy.isDataAll, GroundTy.isDataAll, GroundTy.isDataAll, data, Bool.and_true,
      Bool.and_true]
    exact isData_eval _ naturals [] (fun _ none => by cases none) _ [] plain,
    hasValue_eval _ naturals [] (fun _ none => by cases none) _ [] inhabited⟩

variable (typed : (text.checkedAt naturals).RelationTyped claim witness)
include typed

/-- **The verifier of a record's instance is the one that the games run**: it takes the bytes of a
proof beside a claim of the relation's type. -/
theorem verifier_of_made :
    (text.checkedAt naturals).GeneratedVerifier v
      (catalogue.deployment provers text.choices (text.capacity naturals)) whole.verifier
        ⟨claim, .bytes, witness⟩ := by
  obtain ⟨-, -, -, -, v', a', means', verifies, -, admitted, -⟩ := of_made made
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (Option.some.inj (means.symm.trans means'))
  obtain ⟨bare, stage, hearer, decision, width, _, uses, purpose, last, makes⟩ :=
    wrapped_of_verifier carried line verifies
  obtain ⟨-, takes, gives⟩ := types_of_wraps makes naturals
  simp only [CheckedScheme.admitted, CheckedScheme.claimShaped, last, Bool.and_eq_true]
    at admitted
  obtain ⟨only, one⟩ := stage_of_made made
  obtain rfl : only = stage := by
    simpa [CheckedScheme.claimStage, checkedAt, one] using last
  exact .of_types bare verifies ((relation_of_made made one typed.takes).1 ▸ takes)
    (gives.trans (GroundTy.eq_of_same _ _ admitted.1.1.1.1.2.2)) typed rfl rfl

/-- **The instance of a record is one that a statement can be about**, at what the record's choices
mean. -/
theorem runsAt_of_made : whole.RunsAt catalogue claim a := by
  have generated := verifier_of_made line made means carried typed
  obtain ⟨formed, chosen, wide, same, v', a', means', verifies, -, admitted, -⟩ := of_made made
  obtain ⟨rfl, equal⟩ := Sigma.mk.inj_iff.mp (Option.some.inj (means.symm.trans means'))
  obtain rfl := eq_of_heq equal
  obtain ⟨-, stage, _, _, _, _, _, _, last, makes⟩ := wrapped_of_verifier carried line verifies
  have shaped := admitted
  simp only [CheckedScheme.admitted, CheckedScheme.claimShaped, last, Bool.and_eq_true,
    beq_iff_eq] at shaped
  exact .of_admitted formed (by rw [chosen, wide]; exact means) generated admitted same
    (shaped.1.1.1.1.2.1.symm.trans (types_of_wraps makes naturals).1.symm)

/-- **What the instance of a record and the record's scheme have in common**, at the deployment that
the catalogue makes of the record's choices, where the scheme's relation computes the published
one. -/
theorem publishes_of_made {types : Carriers} {relation : Relates types claim witness}
    (computes : Computes a.model.interpretation text.relation naturals relation) :
    Publishes a (catalogue.deployment provers text.choices (text.capacity naturals))
      (text.checkedAt naturals) catalogue whole relation where
  formed := (of_made made).1
  meant := ⟨a, (runsAt_of_made line made means carried typed).meant, rfl⟩
  verifier := verifier_of_made line made means carried typed
  naturals := (of_made made).2.2.2.1
  computes := computes

/-- **The prover that a record makes is the one that the games run**, where what makes provers has
the line's under its name and the last that the prover takes is a witness of the relation's type. It
takes a tag and a claim of the relation before that, since the line gives every prover these. That
the witness has a value, admission has checked, since the line makes no prover of another; that the
prover runs alone is so of every one that is made
(`Demonstrandum.CheckedScheme.deployed_alone`). -/
theorem prover_of_made
    (listed : provers.find? (·.record.name = record.name) = some proving)
    (takes : (parametersAt prover naturals).getLast? = some witness) :
    (text.checkedAt naturals).GeneratedProver v
      (catalogue.deployment provers text.choices (text.capacity naturals)) whole.verifier prover
        ⟨claim, .bytes, witness⟩ := by
  have generated := verifier_of_made line made means carried typed
  obtain ⟨-, -, -, -, v', a', means', -, proves, admitted, -⟩ := of_made made
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (Option.some.inj (means.symm.trans means'))
  obtain ⟨stage, _, _, _, _, _, _, last, makes⟩ := wrapped_of_prover listed line proves
  obtain ⟨only, one⟩ := stage_of_made made
  obtain rfl : only = stage := by
    simpa [CheckedScheme.claimStage, checkedAt, one] using last
  obtain ⟨-, _, known, shaped, given, gives⟩ := types_of_proves makes naturals
  simp only [CheckedScheme.admitted, proves, Option.all, CheckedScheme.programAdmitted,
    Bool.and_eq_true] at admitted
  obtain ⟨_, _, shaped', inhabited⟩ := witness_of_proves makes admitted.1.2.1
  cases shaped.symm.trans shaped'
  rw [← (relation_of_made made one typed.takes).1] at given
  rw [given] at takes
  cases takes
  exact generated.prover proves (by simp [Catalogue.deployment]) given gives
    (hasValue_eval _ naturals [] (fun _ none => by cases none) known [] inhabited)

end

public section

variable {text : Scheme} {naturals : List Nat} {catalogue : Catalogue} {provers : Provers}
  {whole : Instance} {prover : Resolved}

/-- **Every protocol of a record that makes an instance is in the class** that the theorems of a
round and of a hearing ask (`Demonstrandum.Source.Supported`), at the vocabulary that the catalogue
means by the choices: its author proves of no protocol that it is typed jointly or that its
verifiers only hear. -/
theorem supported_of_made (made : text.made naturals catalogue provers = some (whole, prover))
    {v : Vocabulary} {a : Assembly v}
    (means : catalogue.assembly text.choices (text.capacity naturals) = some ⟨v, a⟩)
    {stage : ResolvedDescription} (member : stage ∈ text.stages) : Source.Supported v stage := by
  obtain ⟨-, -, -, -, v', a', means', -, -, admitted, -⟩ := of_made made
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (Option.some.inj (means.symm.trans means'))
  simp only [CheckedScheme.admitted, Bool.and_eq_true, List.all_eq_true] at admitted
  have one := admitted.1.1.1.1.1.1.1.2 stage member
  simp only [CheckedScheme.stageAdmitted, Bool.and_eq_true] at one
  exact .of_checked one.1.1 one.1.2

/-- **The one protocol of a record that makes an instance**: at the vocabulary that the catalogue
means, projection gives the hearer, the decision and the program that speaks of the record, and the
protocol takes as many static naturals as are given, none of them an argument of an instance of
it. -/
theorem protocol_of_made (made : text.made naturals catalogue provers = some (whole, prover))
    {v : Vocabulary} {a : Assembly v}
    (means : catalogue.assembly text.choices (text.capacity naturals) = some ⟨v, a⟩)
    {stage : ResolvedDescription} (one : text.stages = [stage]) :
    stage.hearer? v = some text.hearer ∧ stage.roleProgram? v .decide = some text.decision ∧
      stage.roleProgram? v (.live (CheckedScheme.speakers stage.source.signature)) =
        some text.speaker ∧
      stage.source.signature.naturals = naturals.length ∧
        naturals.length = Source.naturalsOf stage := by
  obtain ⟨final, ending, heard, decided, spoke⟩ := programs_of_made made means
  rw [one, List.getLast?_singleton] at ending
  obtain rfl := Option.some.inj ending
  obtain ⟨-, -, -, -, _, _, -, -, -, admitted, -⟩ := of_made made
  have last : (text.checkedAt naturals).claimStage = some stage := by
    simp [CheckedScheme.claimStage, checkedAt, one]
  simp only [CheckedScheme.admitted, CheckedScheme.claimShaped, last, Bool.and_eq_true,
    beq_iff_eq, List.all_eq_true] at admitted
  have counted : stage.source.signature.naturals = naturals.length := admitted.1.1.1.1.2.1
  refine ⟨heard, decided, spoke, counted, ?_⟩
  have own := admitted.1.1.1.1.1.1.1.2 stage
    (by change stage ∈ text.stages; rw [one]; exact List.mem_singleton_self _)
  simp only [CheckedScheme.stageAdmitted, Bool.and_eq_true] at own
  obtain ⟨-, closed⟩ := own
  cases stage with
  | mk =>
    simp only [CheckedScheme.stageClosed, Bool.and_eq_true, beq_iff_eq] at closed
    obtain ⟨⟨rfl, -⟩, -⟩ := closed
    rw [Source.naturalsOf, Nat.zero_add]
    exact counted.symm

end

end Quod.Datum.Scheme
