module

public import Demonstrandum.Statement.Catalogue.Prover
public import Demonstrandum.Statement.Published
import Demonstrandum.Statement.Published.Laws

/-!
# The instance of a scheme

An author writes a scheme (`CheckedScheme`: its stages, relation, naturals and goals) and what they
choose of the deployment as data (`Quod.Datum.DeploymentChoices`). `CheckedScheme.deployed` makes
the instance of the two at a catalogue and at what makes provers beside it
(`Demonstrandum.Provers`), with nothing else given: the capacity is the widest block of coins that
the scheme's hearer draws, the verifier and the prover are what the deployment makes of the scheme's
programs, and the naturals are the scheme's. What cannot run is refused there, whichever check
refuses it: the choices do not close, they mean nothing, no verifier or no prover is made, the
scheme is not admitted at what they mean, or the instance is none that a statement can be about
(`Quod.Datum.Instance.wellFormed`).

The prover runs alone (`CheckedScheme.deployed_alone`), as a published statement of completeness
asks of one. And the instance and its prover are of the units that the choices name, and of no
others of the catalogue and of the list beside it (`CheckedScheme.deployed_at_units`).

The deployment that a scheme itself names, which a statement about its games reads, is not read
here. The scheme is taken over the one that the choices say (`CheckedScheme.over`), at the registry
that the catalogue gives (`Catalogue.registry`).

A published statement names an instance by its digest and says nothing of a scheme. That the
instance is the one of a scheme is a fact beside it, which the programs that write a release
compute.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

namespace CheckedScheme

/-- A scheme over the deployment that choices say, as its admission reads one: the most coins of a
block, and the kinds that are committed to. The purpose and the bytes of a slot stand empty, since
the reader of a catalogue's registry takes both from the choices. -/
def over (scheme : CheckedScheme) (choices : DeploymentChoices) (capacity : Nat) : CheckedScheme :=
  { scheme with deployment := {
      coins := .line [] ⟨choices.format, 0, capacity⟩
      providers := choices.commitments.map fun use => ⟨use.kind.key, use.unit.key, use.kind.key⟩ } }

/-- The instance of a scheme, and its prover, at a closed deployment and at what it means, where the
scheme is admitted and a statement can be about the instance. The programs are what the deployment
makes of those of the scheme. -/
def deployedAt (scheme : CheckedScheme) (catalogue : Catalogue) (provers : Provers)
    (deployment : ClosedDeployment) {v : Vocabulary} (a : Assembly v) :
    Option (Instance × Resolved) := do
  let registry := catalogue.registry provers deployment.choices deployment.capacity
    a.library.interpretation.ranks.sizes
  let scheme := scheme.over deployment.choices deployment.capacity
  let verifier ← scheme.verifier v registry
  let prover ← scheme.prover v registry
  let whole : Instance := ⟨languageVersion, deployment, scheme.naturals, verifier⟩
  if scheme.admitted v registry && whole.wellFormed catalogue then some (whole, prover)
  else none

/-- **The instance of a scheme, and its prover**, at a catalogue, at what makes provers beside it
and at what the author of the scheme chooses of the deployment. -/
def deployed (scheme : CheckedScheme) (catalogue : Catalogue) (provers : Provers)
    (choices : DeploymentChoices) : Option (Instance × Resolved) :=
  match scheme.needs with
  | none => none
  | some (widest, _) =>
    match choices.close catalogue.records widest, catalogue.assembly choices widest with
    | some deployment, some ⟨_, a⟩ => scheme.deployedAt catalogue provers deployment a
    | _, _ => none

end CheckedScheme

end

public section

namespace CheckedScheme

variable {scheme : CheckedScheme} {catalogue : Catalogue} {provers : Provers}
  {choices : DeploymentChoices} {whole : Instance} {prover : Resolved}

/-- **What the instance of a scheme and its prover are made of**: at what the choices mean, the
scheme over the deployment that they say is admitted, the two programs are the ones that are
generated there, and a statement can be about the instance. -/
theorem of_deployed (made : scheme.deployed catalogue provers choices = some (whole, prover)) :
    whole.wellFormed catalogue = true ∧ whole.deployment.choices = choices ∧
      ∃ (v : Vocabulary) (a : Assembly v),
        catalogue.assembly choices whole.deployment.capacity = some ⟨v, a⟩ ∧
          let registry := catalogue.registry provers choices whole.deployment.capacity
            a.library.interpretation.ranks.sizes
          let scheme := scheme.over choices whole.deployment.capacity
          whole.naturals = scheme.naturals ∧ scheme.verifier v registry = some whole.verifier ∧
            scheme.prover v registry = some prover ∧ scheme.admitted v registry = true := by
  unfold deployed at made
  split at made
  · cases made
  split at made
  case h_2 => cases made
  next closes means =>
  obtain ⟨_, -, rfl⟩ := DeploymentChoices.found_of_close closes
  simp only [deployedAt, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some, Bool.and_eq_true, Option.some.injEq, Prod.mk.injEq] at made
  obtain ⟨_, verifies, _, proves, ⟨admitted, formed⟩, rfl, rfl⟩ := made
  exact ⟨formed, rfl, _, _, means, rfl, verifies, proves, admitted⟩

/-- **The instance of a scheme is one that a statement can be about**, at the choices that it is
made from. -/
theorem deployed_formed (made : scheme.deployed catalogue provers choices = some (whole, prover)) :
    whole.wellFormed catalogue = true ∧ whole.deployment.choices = choices :=
  ⟨(of_deployed made).1, (of_deployed made).2.1⟩

/-- **The prover of an instance is what its deployment makes** of a decision and a program that
speaks. -/
theorem prover_of_deployed
    (made : scheme.deployed catalogue provers choices = some (whole, prover)) :
    ∃ signature decision speaker, catalogue.prover provers choices whole.deployment.capacity
      signature decision speaker = some prover := by
  obtain ⟨-, -, _, _, -, -, -, proves, -⟩ := of_deployed made
  obtain ⟨stage, -, proves⟩ := Option.bind_eq_some_iff.mp proves
  obtain ⟨decision, -, proves⟩ := Option.bind_eq_some_iff.mp proves
  obtain ⟨speaker, -, proves⟩ := Option.bind_eq_some_iff.mp proves
  obtain ⟨_, reads, proves⟩ := Option.bind_eq_some_iff.mp proves
  cases reads
  exact ⟨_, _, _, (Option.ite_none_right_eq_some.mp proves).2⟩

/-- **The prover of an instance runs alone**, as a published statement of completeness asks. -/
theorem deployed_alone (made : scheme.deployed catalogue provers choices = some (whole, prover)) :
    prover.alone = true := by
  obtain ⟨_, _, _, makes⟩ := prover_of_deployed made
  exact List.all_eq_true.mpr fun key asked =>
    congrArg (!·) (Catalogue.alone_of_prover makes key asked)

/-- **A scheme has one instance and one prover at two catalogues that agree at the uses of its
deployment**, where what makes provers beside each agrees there too. -/
theorem deployed_at_units (scheme : CheckedScheme) {other : Catalogue} {others : Provers}
    (agree : catalogue.Agree other choices.all) (beside : provers.Agree others choices.all) :
    scheme.deployed catalogue provers choices = scheme.deployed other others choices := by
  unfold deployed
  split
  · rfl
  next widest _ _ =>
  have closes : choices.close catalogue.records widest = choices.close other.records widest := by
    simp only [DeploymentChoices.close, agree.found]
  rw [closes, agree.assembly]
  split
  · next deployment _ _ here _ =>
    obtain ⟨_, -, rfl⟩ := DeploymentChoices.found_of_close here
    unfold deployedAt
    simp only [agree.registry beside,
      Instance.wellFormed_at_units (deployed := ⟨_, ⟨choices, _, _⟩, _, _⟩) agree]
  · rfl

end CheckedScheme

end

end Demonstrandum
