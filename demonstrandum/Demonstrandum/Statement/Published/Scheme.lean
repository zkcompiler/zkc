module

public import Demonstrandum.Statement.Published

/-!
# The instance of a scheme

An author writes a scheme (`CheckedScheme`: its stages, relation, deployment, naturals and goals)
and what they choose of the deployment as data (`Quod.Datum.DeploymentChoices`).
`CheckedScheme.deployed` makes the instance of the two at a catalogue, with nothing else given: the
capacity is the widest block of coins that the scheme's hearer draws, the verifier and the prover
are those generated at what the choices mean, and the naturals are the scheme's. What cannot run is
refused there, whichever check refuses it: the choices do not close, they mean nothing, no verifier
or no prover is generated, the scheme is not admitted at what they mean, or the instance is none
that a statement can be about (`Quod.Datum.Instance.wellFormed`). So the deployment carries the
verifier, which ties the two ways in which a scheme's deployment is written, as a statement reads it
and as data.

A scheme that is written over wider blocks of coins than its hearer draws has none here, since the
deployment is closed at the widest block that is drawn, where its code is not checked.

A published statement names an instance by its digest and says nothing of a scheme. That the
instance is the one of a scheme is a fact beside it, which the programs that write a release
compute.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

namespace CheckedScheme

/-- The instance of a scheme, and its prover, at a closed deployment and at what it means, where the
scheme is admitted and a statement can be about the instance. -/
def deployedAt (scheme : CheckedScheme) (catalogue : Catalogue) (deployment : ClosedDeployment)
    {v : Vocabulary} (a : Assembly v) : Option (Instance × Resolved) := do
  let verifier ← scheme.verifier v a.deployments
  let prover ← scheme.prover v a.deployments
  let whole : Instance := ⟨languageVersion, deployment, scheme.naturals, verifier⟩
  if scheme.admitted v a.deployments && whole.wellFormed catalogue then some (whole, prover)
  else none

/-- **The instance of a scheme, and its prover**, at a catalogue and at what its author chooses of
the deployment. -/
def deployed (scheme : CheckedScheme) (catalogue : Catalogue) (choices : DeploymentChoices) :
    Option (Instance × Resolved) :=
  match scheme.needs with
  | none => none
  | some (widest, _) =>
    match choices.close catalogue.records widest, catalogue.assembly choices widest with
    | some deployment, some ⟨_, a⟩ => scheme.deployedAt catalogue deployment a
    | _, _ => none

end CheckedScheme

end

public section

/-- **The instance of a scheme is one that a statement can be about**, at the choices that it is
made from. -/
theorem CheckedScheme.deployed_formed {scheme : CheckedScheme} {catalogue : Catalogue}
    {choices : DeploymentChoices} {whole : Instance} {prover : Resolved}
    (made : scheme.deployed catalogue choices = some (whole, prover)) :
    whole.wellFormed catalogue = true ∧ whole.deployment.choices = choices := by
  unfold CheckedScheme.deployed at made
  split at made
  · cases made
  split at made
  case h_2 => cases made
  next closes _ =>
  obtain ⟨_, -, rfl⟩ := DeploymentChoices.found_of_close closes
  simp only [CheckedScheme.deployedAt, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some, Bool.and_eq_true, Option.some.injEq, Prod.mk.injEq] at made
  obtain ⟨_, -, _, -, ⟨-, formed⟩, rfl, rfl⟩ := made
  exact ⟨formed, rfl⟩

end

end Demonstrandum
