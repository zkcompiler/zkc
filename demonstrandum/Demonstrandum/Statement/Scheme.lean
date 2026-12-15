module

public import Quod.Datum.Scheme
public import Quod.Datum.Check.Code
public import Quod.Description.Role
public import Quod.Description.Demand
public import Demonstrandum.Statement.Deployment

/-!
# A checked scheme and its generated programs

A scheme that a statement reads is its stages, one relation, a deployment and its goals. The
stages are resolved descriptions: a setup (a key generation) first where the scheme has one,
and the protocol of the claim last. The scheme lists no verifier, prover or keys: they are
generated, so the verifier that a statement reads is the one that a registry of deployments
reads the scheme's deployment into at the programs of its description.

- The verifier is the wrapper that the registry reads the deployment into, over the hearer and
  the decision of the claim's stage, the programs that projection gives at the requests for
  them. Its verdict is how its run ends: the claim's stage has the empty tuple as its output,
  so the verifier accepts exactly where it returns a value.
- The prover is the program of the claim's speaking group (its roles that are not the public
  verifier), under the sender that the registry reads the deployment into, which is given the
  hearer and the decision as well (the line's sender computes the root of the wrapper from
  them).
- The keys are the program of the setup stage's roles together: its public output is what the
  verifier and the prover are given as their context, and the claim's stage reads it as the
  first of the pair that is its claim (the second is the statement that a player chooses), so
  the stage's code and the relation read it.

The deployment is data (`Demonstrandum.Deployment`): the source of the coins of a block and a
provider for each kind of oracle message. A registry of deployments reads it into the verifier
and the prover, and into the coin types that it decodes; the registry is an argument of the
generated programs, of admission and of the statement of a goal, so it is visible in them. A
registry that does not read a deployment gives no verifier, and the scheme is not admitted.
Admission checks the code that the registry gives and not that it wraps the programs: that the
verifier reads as the description's hearer and decision is a theorem of the registry's reader
(of the line's, the wrapper's equation), which a proof of a goal uses.

Admission (`CheckedScheme.admitted`) is a Boolean check of the scheme at a registry: one or
two stages, each checked (typed, its programs checked) and erasing (its public verifier's view
has a hearer); the providers of the deployment chosen for exactly the kinds of oracle message
that the stages declare, each once, and each served by the registry's reader of the deployment,
which is no Boolean of its own: the registry gives no verifier where its reader does not serve
one, so the verifier that admission asks for says that each is served
(`CheckedScheme.kindsServed_of_admitted`); what
the claim's hearer needs of the source of its coins, read off its demand at
the scheme's naturals, within the deployment: its widest block within the capacity of the
source (none with the transcript, the slots of a seed on the line) and every coin type that it
draws decoded by the registry's reader of the deployment; the claim's stage at the scheme's
naturals with the empty tuple as its output; the setup's claim and witnesses the empty tuple;
the relation checked, of the claim and a witness to a Boolean, asking nothing; and the verifier
generated. What depends on a model (that the model's services answer the operations of the
verifier, the prover and the relation, and that the goal's error has a value) is the model's
coverage of a goal (`Demonstrandum.Statement.Registry`).
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- A scheme as a statement reads it. -/
structure CheckedScheme where
  /-- A setup first where the scheme has one, and the protocol of the claim last. -/
  stages : List ResolvedDescription
  /-- The one relation of the scheme: of a claim and a witness, to a Boolean. -/
  relation : Resolved
  deployment : Deployment
  /-- The scheme's naturals: the description's naturals of every stage. -/
  naturals : List Nat
  goals : List (Goal Resolved)

namespace CheckedScheme

variable (v : Vocabulary) (scheme : CheckedScheme)

/-- The stage of the claim: the last. -/
def claimStage : Option ResolvedDescription :=
  scheme.stages.getLast?

/-- The setup stage: the first of two. -/
def setupStage : Option ResolvedDescription :=
  if scheme.stages.length = 2 then scheme.stages.head? else none

/-- The types of what the claim's stage is given besides its claim: the setup's public output,
where the scheme has a setup. -/
def context : List Ty :=
  match scheme.setupStage with
  | some stage => [stage.source.signature.output]
  | none => []

/-- The roles of a signature that speak: those not of the public verifier. -/
def speakers (signature : DescriptionSignature) : List Nat :=
  (List.range signature.roles.length).filter fun role =>
    !((signature.roles[role]?.map (·.publicVerifier)).getD false)

/-- The hearer of the claim's stage: the live program of its public verifiers, called at the
claim. -/
def hearer : Option Resolved :=
  scheme.claimStage.bind (·.hearer? v)

/-- The decision of the claim's stage, as projection gives it. -/
def decision : Option Resolved :=
  scheme.claimStage.bind (·.roleProgram? v .decide)

/-- The program of the claim's speaking group, as projection gives it. -/
def speaker : Option Resolved :=
  scheme.claimStage.bind fun stage =>
    stage.roleProgram? v (.live (speakers stage.source.signature))

/-- **The generated verifier**: the wrapper that the registry reads the deployment into, over
the hearer and the decision of the claim's stage. -/
def verifier (deployments : Deployments) : Option Resolved := do
  let stage ← scheme.claimStage
  deployments.verifier scheme.deployment scheme.context stage.source.signature
    (← scheme.hearer v) (← scheme.decision v)

/-- **The generated prover**: the claim's speaking group under the sender that the registry
reads the deployment into, given the hearer and the decision of the claim's stage. -/
def prover (deployments : Deployments) : Option Resolved := do
  let stage ← scheme.claimStage
  deployments.prover scheme.deployment scheme.context stage.source.signature
    (← scheme.hearer v) (← scheme.decision v) (← scheme.speaker v)

/-- **The generated keys**: the program of the setup stage's roles together. Its naturals are
the scheme's and then the addresses of the roles. -/
def keys : Option Resolved :=
  scheme.setupStage.bind fun stage =>
    stage.roleProgram? v (.live (List.range stage.source.signature.roles.length))

/-! ## Admission -/

/-- A stage is checked and its public verifiers only hear: the description, its programs and
what it links are checked, and the public verifiers of every description of its tree only
hear. -/
def stageAdmitted (stage : ResolvedDescription) : Bool :=
  stage.checked v && stage.passive

/-- The kinds of oracle message that the stages declare, each once. -/
def declaredKinds : List Key :=
  (scheme.stages.flatMap fun stage => stage.source.vocabulary.kinds.map (·.key)).eraseDups

/-- **The kinds given a provider are served** at a registry: its reader of the deployment serves
each kind that the deployment gives a provider, as the vocabulary of the claim's decision
declares it, so every label of the kind that the vocabulary admits is one that the provider
serves. A kind that the decision's vocabulary does not declare is not served. -/
def kindsServed (deployments : Deployments) : Bool :=
  (scheme.decision v).any fun decision =>
    deployments.serves scheme.deployment (Deployment.codeVocabulary decision)

/-- A generated verifier says that the kinds given a provider are served: the registry reads the
deployment into a verifier only where its reader serves each of them. -/
theorem kindsServed_of_verifier {deployments : Deployments} {verify : Resolved}
    (generated : scheme.verifier v deployments = some verify) :
    scheme.kindsServed v deployments = true := by
  unfold CheckedScheme.verifier at generated
  simp only [bind, Option.bind_eq_some_iff] at generated
  obtain ⟨stage, -, hearer, -, decision, decided, verified⟩ := generated
  unfold Deployments.verifier at verified
  obtain ⟨reader, read, chosen⟩ := Option.bind_eq_some_iff.mp verified
  split at chosen
  · rename_i served
    simp only [kindsServed, decided, Option.any_some, Deployments.serves, read]
    exact served
  · cases chosen

/-- The providers of the deployment are chosen for exactly the kinds of oracle message that the
stages declare: each declared kind once, and no other. -/
def kindsProvided : Bool :=
  let chosen := scheme.deployment.providers.map (·.kind)
  decide chosen.Nodup && scheme.declaredKinds.all chosen.contains &&
    chosen.all scheme.declaredKinds.contains

/-- **What the claim's hearer needs of the source of its coins**, read off its demand at the
scheme's naturals: the most coins of one block on any path, and the coin types it draws. None
where the hearer does not stand at the naturals. -/
def needs : Option (Nat × List GroundTy) :=
  (scheme.claimStage.bind (·.demand scheme.naturals)).map fun demand =>
    (demand.widest, demand.each.map (·.1))

/-- The coins that the claim's hearer draws are permitted by the deployment: its widest block
fits the capacity of the deployment's source of coins, and every coin type that it draws is
decoded by the registry's reader of the deployment. -/
def coinsPermitted (deployments : Deployments) : Bool :=
  match scheme.needs with
  | some (widest, types) =>
    scheme.deployment.coins.capacity.all (widest ≤ ·) &&
      types.all (deployments.decodes scheme.deployment)
  | none => false

/-- The claim's stage is at the scheme's naturals and has the empty tuple as its output, so
the verdict of its verifier is how the run ends. -/
def claimShaped : Bool :=
  match scheme.claimStage with
  | some stage =>
    stage.source.signature.naturals == scheme.naturals.length &&
      (stage.source.signature.output.eval scheme.naturals [] []).same (.tuple [])
  | none => false

/-- The setup stage, where there is one, is at the scheme's naturals and runs honestly with no
input: its claim and the witnesses of its roles are the empty tuple. -/
def setupShaped : Bool :=
  match scheme.setupStage with
  | some stage =>
    let signature := stage.source.signature
    signature.naturals == scheme.naturals.length &&
      (signature.claim.eval scheme.naturals [] []).same (.tuple []) &&
      signature.roles.all fun role => (role.witness.eval scheme.naturals [] []).same (.tuple [])
  | none => true

/-- The relation is checked as code for statements, takes the claim of the claim's stage and a
witness, gives a Boolean, and asks nothing. -/
def relationShaped : Bool :=
  match scheme.claimStage, scheme.relation.signature.parameters with
  | some stage, [claim, _] =>
    scheme.relation.checked v true &&
      scheme.relation.signature.naturals == scheme.naturals.length &&
      scheme.relation.signature.interface.keys.isEmpty &&
      (claim.eval scheme.naturals [] []).same
        (stage.source.signature.claim.eval scheme.naturals [] []) &&
      (scheme.relation.signature.result.eval scheme.naturals [] []).same .bool
  | _, _ => false

/-- **Admission** of a checked scheme at a registry of deployments: one or two stages, each
checked and erasing; the providers of the deployment chosen for exactly the declared kinds of
oracle message; the
widest block of its hearer within the capacity of the deployment's source of coins, and every
coin type of it decoded by the registry's reader of the deployment; the claim's stage, the setup and
the relation of their shapes; and a verifier generated and checked. -/
def admitted (deployments : Deployments) : Bool :=
  (scheme.stages.length == 1 || scheme.stages.length == 2) &&
    scheme.stages.all (stageAdmitted v) &&
    scheme.kindsProvided && scheme.coinsPermitted deployments &&
    scheme.claimShaped && scheme.setupShaped && scheme.relationShaped v &&
    (scheme.verifier v deployments).any (·.checked v)

/-- **Admission serves the kinds given a provider**: an admitted scheme has a verifier, which the
registry gives only where its reader serves each kind that the deployment gives a provider. -/
theorem kindsServed_of_admitted {deployments : Deployments}
    (admits : scheme.admitted v deployments = true) : scheme.kindsServed v deployments = true := by
  simp only [admitted, Bool.and_eq_true] at admits
  obtain ⟨verify, generated, -⟩ := (Option.any_eq_true _ _).mp admits.2
  exact scheme.kindsServed_of_verifier v generated

/-- The entries of the scheme as a release stores them, in hand: the generated programs, its
naturals and its goals; none where the verifier or the prover is not generated. -/
def entries (deployments : Deployments) : Option (Scheme Resolved) := do
  pure ⟨← scheme.verifier v deployments, ← scheme.prover v deployments, scheme.keys v,
    scheme.naturals, scheme.goals⟩

end CheckedScheme

end

end Demonstrandum
