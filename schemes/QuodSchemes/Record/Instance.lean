module

public import Demonstrandum.Publication
public import QuodLibrary.Transport.Proving
public import QuodSchemes.Record
import Demonstrandum.Publication.Carried
import QuodLibrary.Transport.Types

/-!
# What the instance of a record is, over the line

A record makes its instance and its prover at a catalogue with nothing else given
(`Quod.Datum.Scheme.made`). Where its proof is carried by the line's unit, making them has checked
what a published statement asks of the instance beside the goal, whatever the record commits to:

- the verifier is the one that the games run, at the types of the relation (`verifier_of_made`),
  since the line wraps every program to the same types (`QuodLibrary.Transport.types_of_wraps`);
- the instance is one that a statement can be about (`runsAt_of_made`): its deployment is closed,
  its verifier asks the services of the deployment and nothing of an interaction, and every run of
  it ends with a verdict.

What such an instance and the record's scheme have in common is then had at once
(`publishes_of_made`). A scheme writes that its record makes the instance, what its choices mean,
the types of its relation and what that computes. The deployment is the one that the catalogue makes
of the choices.

The prover is the one that the games run where it takes a witness of the relation
(`prover_of_made`). That is a premise: making the two compares the claim of the relation with that
of the protocol, and not the witness, which is no part of a verifier.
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

variable (line : text.choices.carrier.transport?.map (·.unit) = some record.name)
  (made : text.made naturals catalogue provers = some (whole, prover))
  (means : catalogue.assembly text.choices (text.capacity naturals) = some ⟨v, a⟩)
  (carried : catalogue.find? (·.record.name = record.name) = some unit)
  (typed : (text.checkedAt naturals).RelationTyped claim witness)
include line made means carried typed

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
  simp only [CheckedScheme.admitted, Bool.and_eq_true] at admitted
  obtain ⟨⟨⟨⟨⟨-, shaped⟩, -⟩, related⟩, -⟩, -⟩ := admitted
  simp only [CheckedScheme.claimShaped, last, Bool.and_eq_true] at shaped
  -- The claim of the stage is that of the relation, at the naturals.
  have alike : stage.source.signature.claim.eval naturals [] [] = claim := by
    have takes := typed.takes
    unfold CheckedScheme.relationShaped at related
    rw [last] at related
    split at related
    case h_2 => cases related
    next _ stated known is parameters =>
    cases is
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at related
    rw [parametersAt, parameters] at takes
    rw [← (List.cons.inj takes).1]
    rcases related.1.2 with same | same
    · exact congrArg (Ty.eval naturals [] []) same.symm
    · exact (GroundTy.eq_of_same _ _ same).symm
  exact .of_types bare verifies (alike ▸ takes) (gives.trans (GroundTy.eq_of_same _ _ shaped.2))
    typed rfl rfl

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
  alone := (runsAt_of_made line made means carried typed).verifies.2.1
  rightly := Catalogue.readsRightly_of_carries
    (runsAt_of_made line made means carried typed).meant
    (Bool.and_eq_true_iff.mp (of_made made).1).2
  naturals := (of_made made).2.2.2.1
  computes := computes

/-- **The prover that a record makes is the one that the games run**, where what makes provers has
the line's under its name and the prover takes a witness of the relation's type. That it runs alone
is so of every prover that is made (`Demonstrandum.CheckedScheme.deployed_alone`). -/
theorem prover_of_made
    (listed : provers.find? (·.record.name = record.name) = some proving)
    (takes : parametersAt prover naturals = [.bytes, claim, witness])
    (known : witness.hasValue = true) :
    (text.checkedAt naturals).GeneratedProver v
      (catalogue.deployment provers text.choices (text.capacity naturals)) whole.verifier prover
        ⟨claim, .bytes, witness⟩ := by
  have generated := verifier_of_made line made means carried typed
  obtain ⟨-, -, -, -, v', a', means', -, proves, -, -⟩ := of_made made
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (Option.some.inj (means.symm.trans means'))
  cases carrier : text.choices.carrier with
  | transcript | channel => rw [carrier] at line; cases line
  | line purpose transport =>
    rw [carrier] at line
    have named : transport.unit = record.name := Option.some.inj line
    refine generated.prover proves (by simp [Catalogue.deployment]) takes ?_ known
    obtain ⟨stage, -, makes⟩ := Option.bind_eq_some_iff.mp proves
    obtain ⟨decision, -, makes⟩ := Option.bind_eq_some_iff.mp makes
    obtain ⟨speaker, -, makes⟩ := Option.bind_eq_some_iff.mp makes
    have makes := (Option.ite_none_right_eq_some.mp makes).2
    simp only [Catalogue.prover, carrier] at makes
    obtain ⟨_, -, makes⟩ := Option.bind_eq_some_iff.mp makes
    obtain ⟨uses, -, makes⟩ := Option.bind_eq_some_iff.mp makes
    obtain ⟨transports, places, makes⟩ := Option.bind_eq_some_iff.mp makes
    obtain ⟨placed, places, transports⟩ := Option.bind_eq_some_iff.mp places
    rw [Provers.place, named, listed, Option.bind_some] at places
    obtain ⟨width, -, -, rfl⟩ := proves_of_provingAt places
    cases transports
    obtain ⟨-, _, _, -, -, gives⟩ := types_of_proves makes naturals
    exact gives

end

end Quod.Datum.Scheme
