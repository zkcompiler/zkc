module

public import Quod.Datum.Scheme
public import Quod.Datum.Check.Code
public import Quod.Description.Role
public import Quod.Description.Demand

/-!
# A checked scheme and its generated programs

A scheme that a statement reads is its stages, one relation, a deployment and its goals. The
stages are resolved descriptions: a setup (a key generation) first where the scheme has one,
and the protocol of the claim last. The scheme lists no verifier, prover or keys: they are
generated, so the verifier that a statement reads is the one that the scheme's deployment gives
at the programs of its description.

- The verifier is the deployment's wrapper over the hearer and the decision of the claim's
  stage, the programs that projection gives at the requests for them. Its verdict is how its
  run ends: the claim's stage has the empty tuple as its output, so the verifier accepts
  exactly where it returns a value.
- The prover is the program of the claim's speaking group (its roles that are not the public
  verifier), under the deployment's sender.
- The keys are the program of the setup stage's roles together: its public output is what the
  verifier and the prover are given as their context, and the claim's stage reads it as the
  first of the pair that is its claim (the second is the statement that a player chooses), so
  the stage's code and the relation read it.

The deployment is data that the statement layer cannot write itself: how the two programs are
run as one verifier (over a line of hashed chunks, or over typed values), and how the speaking
group's program is run as one prover. It is given as functions of the programs, so a library
supplies one (the line's wrapper is such a deployment) and the scheme names it. Admission
checks the code that a deployment gives and not that the deployment wraps the programs: that
its verifier reads as the description's hearer and decision is a theorem of the deployment
(of the line's, the wrapper's equation), which a proof of a goal uses.

Admission (`CheckedScheme.admitted`) is a Boolean check of the scheme alone: one or two
stages, each checked (typed, its programs checked) and erasing (its public verifier's view has
a hearer); every kind of oracle message that a stage declares provided by the deployment;
every coin type that the claim's hearer reaches at the scheme's naturals decoded by the
deployment; the claim's stage at the scheme's naturals with the empty tuple as its output; the
setup's claim and witnesses the empty tuple; the relation checked, of the claim and a witness
to a Boolean, asking nothing; and the verifier generated. What depends on a model (that the
model's services answer the operations of the verifier, the prover and the relation, and that
the goal's error has a value) is the model's coverage of a goal
(`Demonstrandum.Statement.Registry`).
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- How the programs of a scheme's stages are deployed. -/
structure Deployment where
  /-- The verifier: the wrapper over the hearer and the decision of the claim's stage, at the
  types of the setup's public output (none without a setup) and the stage's signature; none
  where the deployment does not wrap these programs. The verifier takes a tag as bytes, the
  context, the claim and a proof, in that order. -/
  verifier : (context : List Ty) → DescriptionSignature → (hearer decision : Resolved) →
    Option Resolved
  /-- The prover: the speaking group's program under the deployment's sender; none where the
  deployment has no sender for it. The prover takes a tag as bytes, the context, the claim and
  a witness, and gives a proof. -/
  prover : (context : List Ty) → DescriptionSignature → (speaker : Resolved) → Option Resolved
  /-- The kinds of oracle messages that the deployment provides. -/
  kinds : List Key
  /-- Whether the deployment decodes a coin of a type: draws it from what it has. -/
  decodes : GroundTy → Bool

namespace Deployment

/-- The vocabulary of code in hand. -/
def codeVocabulary : Resolved → Vocabulary
  | .mk code .. => code.vocabulary

/-- The verifier of the direct deployment: of a tag, the claim and the transcript as the proof,
the decision of the claim and the transcript. -/
def directVerifier (decision : Resolved) : Resolved :=
  let signature := decision.signature
  .mk {
    vocabulary := codeVocabulary decision
    families := []
    interfaces := []
    slots := [signature]
    packages := []
    signature := ⟨signature.naturals, .bytes :: signature.parameters, signature.result,
      signature.interface⟩
    body := .mk [.call signature.result 0 ((List.range signature.naturals).map .parameter)
      [1, 0]] 0 } 0 [] [] [(decision, [])] []

/-- The prover of the direct deployment: of a tag, the claim and the witness of the one
speaking role, the transcript that the speaking role's program gives at the addresses of the
roles in order. None where the program is not of one witness and a transcript. -/
def directProver (signature : DescriptionSignature) (speaker : Resolved) : Option Resolved :=
  match speaker.signature.parameters, speaker.signature.result with
  | [claim, witness], .tuple [transcript, output, results] =>
    some (.mk {
      vocabulary := codeVocabulary speaker
      families := []
      interfaces := []
      slots := [speaker.signature]
      packages := []
      signature := ⟨signature.naturals, [.bytes, claim, witness], transcript,
        speaker.signature.interface⟩
      body := .mk [
        .call (.tuple [transcript, output, results]) 0
          ((List.range signature.naturals).map .parameter ++
            (List.range signature.roles.length).map .literal) [1, 0],
        .compute transcript (.project 0 0)] 0 } 0 [] [] [(speaker, [])] [])
  | _, _ => none

/-- The statement of a stage given a context of one public output: the stage's claim is the pair
of the output and the statement; none where it is not. -/
def statementAfter (output claim : Ty) : Option Ty :=
  match claim with
  | .tuple [given, statement] => if given = output then some statement else none
  | _ => none

/-- The verifier of the direct deployment given the public output of a setup: of a tag, the
output, the statement and the transcript as the proof, the decision of the pair of the output
and the statement, which is the stage's claim, and the transcript. -/
def directVerifierAfter (output statement : Ty) (decision : Resolved) : Resolved :=
  let signature := decision.signature
  .mk {
    vocabulary := codeVocabulary decision
    families := []
    interfaces := []
    slots := [signature]
    packages := []
    signature := ⟨signature.naturals, .bytes :: output :: statement :: signature.parameters.drop 1,
      signature.result, signature.interface⟩
    body := .mk [.compute (.tuple [output, statement]) (.tuple [2, 1]),
      .call signature.result 0 ((List.range signature.naturals).map .parameter) [0, 1]] 0 }
    0 [] [] [(decision, [])] []

/-- The prover of the direct deployment given the public output of a setup: of a tag, the
output, the statement and the witness of the one speaking role, the transcript that the
speaking role's program gives at the pair of the output and the statement, which is the stage's
claim. None where the program is not of one witness and a transcript. -/
def directProverAfter (output statement : Ty) (signature : DescriptionSignature)
    (speaker : Resolved) : Option Resolved :=
  match speaker.signature.parameters, speaker.signature.result with
  | [claim, witness], .tuple [transcript, given, results] =>
    some (.mk {
      vocabulary := codeVocabulary speaker
      families := []
      interfaces := []
      slots := [speaker.signature]
      packages := []
      signature := ⟨signature.naturals, [.bytes, output, statement, witness], transcript,
        speaker.signature.interface⟩
      body := .mk [
        .compute claim (.tuple [2, 1]),
        .call (.tuple [transcript, given, results]) 0
          ((List.range signature.naturals).map .parameter ++
            (List.range signature.roles.length).map .literal) [0, 1],
        .compute transcript (.project 0 0)] 0 } 0 [] [] [(speaker, [])] [])
  | _, _ => none

/-- **The direct deployment**: the proof is the transcript of the claim's stage, given whole.
Its verifier runs the decision on it, and does not run the hearer, which it admits only where
the hearer draws no coin (every value of the transcript is then said by the prover, so a
transcript is what a hearer could hear). Its prover is the speaking role's program, whose sends
the model's world records. After a setup, the verifier and the prover take the setup's public
output before the statement and give the stage the pair of the two as its claim, so the
stage's code reads the output. It provides no kind of oracle message and decodes no coin. -/
def direct : Deployment where
  verifier := fun context signature hearer decision =>
    if hearer.signature.interface.keys.contains Core.coin.key then none
    else match context with
      | [] => some (directVerifier decision)
      | [output] => (statementAfter output signature.claim).map fun statement =>
        directVerifierAfter output statement decision
      | _ => none
  prover := fun context signature speaker =>
    match context with
    | [] => directProver signature speaker
    | [output] => (statementAfter output signature.claim).bind fun statement =>
      directProverAfter output statement signature speaker
    | _ => none
  kinds := []
  decodes := fun _ => false

end Deployment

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

/-- The hearer of the claim's stage, as projection gives it. -/
def hearer : Option Resolved :=
  scheme.claimStage.bind (·.roleProgram? v (.hear true))

/-- The decision of the claim's stage, as projection gives it. -/
def decision : Option Resolved :=
  scheme.claimStage.bind (·.roleProgram? v .decide)

/-- The program of the claim's speaking group, as projection gives it. -/
def speaker : Option Resolved :=
  scheme.claimStage.bind fun stage =>
    stage.roleProgram? v (.live (speakers stage.source.signature))

/-- **The generated verifier**: the deployment's wrapper over the hearer and the decision of
the claim's stage. -/
def verifier : Option Resolved := do
  let stage ← scheme.claimStage
  scheme.deployment.verifier scheme.context stage.source.signature (← scheme.hearer v)
    (← scheme.decision v)

/-- **The generated prover**: the claim's speaking group under the deployment's sender. -/
def prover : Option Resolved := do
  let stage ← scheme.claimStage
  scheme.deployment.prover scheme.context stage.source.signature (← scheme.speaker v)

/-- **The generated keys**: the program of the setup stage's roles together. Its naturals are
the scheme's and then the addresses of the roles. -/
def keys : Option Resolved :=
  scheme.setupStage.bind fun stage =>
    stage.roleProgram? v (.live (List.range stage.source.signature.roles.length))

/-! ## Admission -/

/-- A stage is checked and erasing: the description, its programs and what it links are
checked, and its public verifier's view has a hearer. -/
def stageAdmitted (stage : ResolvedDescription) : Bool :=
  stage.checked v && (match stage.source.hearer with | .ok _ => true | .error _ => false)

/-- Every kind of oracle message that a stage declares is provided by the deployment. -/
def kindsProvided : Bool :=
  scheme.stages.all fun stage =>
    stage.source.vocabulary.kinds.all fun kind => scheme.deployment.kinds.contains kind.key

/-- Every coin type that the claim's hearer reaches at the scheme's naturals is decoded by the
deployment. -/
def coinsDecoded : Bool :=
  match scheme.claimStage.bind (·.demand scheme.naturals) with
  | some demand => demand.each.all fun (type, _) => scheme.deployment.decodes type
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

/-- **Admission** of a checked scheme: one or two stages, each checked and erasing; the kinds
of its oracle messages provided and the coins of its hearer decoded by the deployment; the
claim's stage, the setup and the relation of their shapes; and a verifier generated and
checked. -/
def admitted : Bool :=
  (scheme.stages.length == 1 || scheme.stages.length == 2) &&
    scheme.stages.all (stageAdmitted v) &&
    scheme.kindsProvided && scheme.coinsDecoded &&
    scheme.claimShaped && scheme.setupShaped && scheme.relationShaped v &&
    (scheme.verifier v).any (·.checked v)

/-- The entries of the scheme as a release stores them, in hand: the generated programs, its
naturals and its goals; none where the verifier or the prover is not generated. -/
def entries : Option (Scheme Resolved) := do
  pure ⟨← scheme.verifier v, ← scheme.prover v, scheme.keys v, scheme.naturals, scheme.goals⟩

end CheckedScheme

end

end Demonstrandum
