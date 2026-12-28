module

public import Quod.Datum.Goal
public import Quod.Datum.Check.Code
public import Quod.Description.Role
public import Quod.Datum.Ground

/-!
# What a deployment makes of the programs of a scheme

A scheme says its stages, its relation and its goals, and lists no verifier and no prover. A
deployment makes the two of the programs that projection gives of the stage of the claim: the
program that hears and draws, the decision, and the program of the roles that speak.

**A deployment, as the statement of a goal reads one** (`Deployment`), is what it makes of these
programs (`Programs`), and beside the two functions what is asked there of a scheme and of a model:
the most coins of one block, the kinds of oracle message that are committed to, the types of coins
that can be drawn, and whether the two programs run together over a channel. These are taken at the
deployment's word. The game of a goal takes none of them for granted: it runs the programs that the
deployment makes. A deployment is an argument of the generated programs, of admission and of the
statement of a goal, so whoever reads a statement sees which one it is made at.

**It holds nothing of a model.** Whether a coin of a primitive type can be drawn is of how many
values the type has, which a model says. So a deployment gives this as a function of these numbers,
and the coverage of a goal asks it at those of the model (`Demonstrandum.Model.covers`). The most
coins of a block and the kinds are of the deployment alone, and the admission of a scheme asks them
(`Demonstrandum.CheckedScheme.admitted`).

**Where one comes from.** An author chooses a deployment as data, by the names of units
(`Quod.Datum.DeploymentChoices`), and a catalogue that has the units gives what it makes
(`Demonstrandum.Catalogue.deployment`). Two deployments use no unit and are written here:

- `Deployment.transcript`: the proof is the transcript of the stage, given whole. The verifier runs
  the decision on it, before a setup and after one, and no coin is drawn.
- `Deployment.channel`: the verifier hears the prover as it speaks, draws its coins as it hears, and
  then decides. No proof is given.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- **The programs of a stage that a verifier is made of**: the number of their naturals, the types
of the claim, of the transcript and of the output over these, the program that hears and draws, and
the decision. -/
structure Programs where
  naturals : Nat
  claim : Ty
  transcript : Ty
  output : Ty
  hearer : Resolved
  decision : Resolved

/-- The hearer and the decision of a stage as such programs, at the naturals and the types of the
stage's signature. -/
def Programs.ofStage (signature : DescriptionSignature) (hearer decision : Resolved) :
    Programs where
  naturals := signature.naturals
  claim := signature.claim
  transcript := signature.transcript
  output := signature.output
  hearer := hearer
  decision := decision

/-- **A deployment, as the statement of a goal reads one**: what it makes of the programs of a
stage, and what is asked there of a scheme and of a model. -/
structure Deployment where
  /-- The verifier, at the types of the public output of a setup (none without a setup), of the
  programs of the claim's stage; none where the deployment makes none of these. It takes a tag as
  bytes, the context, the claim and a proof, in that order; over a channel, no proof. -/
  verifier : (context : List Ty) → Programs → Option Resolved
  /-- The prover, at the same types and the signature of the stage, of the decision and of the
  program of the roles that speak; none where the deployment makes none of these. A prover may run
  the decision, to learn what it asks. It takes a tag as bytes, the context, the claim and a
  witness, and gives a proof. -/
  prover : (context : List Ty) → DescriptionSignature → (decision speaker : Resolved) →
    Option Resolved
  /-- The most coins of one block; none where nothing bounds them. -/
  capacity : Option Nat
  /-- Whether a coin of a type can be drawn, given the number of values of each primitive type. -/
  decodes : (Key → Option Nat) → GroundTy → Bool
  /-- The kinds of oracle message that are committed to, by their keys. -/
  kinds : List Key := []
  /-- Whether the two programs run together over a channel, so that no proof is given. -/
  overChannel : Bool := false

namespace Deployment

/-- The vocabulary of code in hand. -/
def codeVocabulary : Resolved → Vocabulary
  | .mk code .. => code.vocabulary

/-- The verifier of the deployment with no coin: of a tag, the claim and the transcript as
the proof, the decision of the claim and the transcript. -/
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

/-- The prover of the deployment with no coin: of a tag, the claim and the witness of the one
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

/-- The verifier of the deployment with no coin given the public output of a setup: of a tag, the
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

/-- The prover of the deployment with no coin given the public output of a setup: of a tag, the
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

/-- The verifier over a channel: of a tag and the claim, the hearer of the claim, and then the
decision of the claim and the transcript that the hearer gives. Its operations are the
hearer's and the decision's. -/
def channelVerifier (hearer decision : Resolved) : Resolved :=
  let heard := hearer.signature
  let decided := decision.signature
  .mk {
    vocabulary := codeVocabulary decision
    families := []
    interfaces := []
    slots := [heard, decided]
    packages := []
    signature := ⟨decided.naturals, .bytes :: heard.parameters, decided.result,
      ⟨(heard.interface.keys ++ decided.interface.keys).eraseDups,
        (heard.interface.parameters ++ decided.interface.parameters).eraseDups⟩⟩
    body := .mk [
      .call heard.result 0 ((List.range heard.naturals).map .parameter) [0],
      .call decided.result 1 ((List.range decided.naturals).map .parameter) [1, 0]] 0 }
    0 [] [] [(hearer, []), (decision, [])] []

/-- **The deployment whose proof is the transcript**, given whole. Its verifier runs the decision on
the transcript, and does not run the hearer, which it admits only where the hearer draws no coin
(every value of the transcript is then said by the prover, so a transcript is what a hearer could
hear). Its prover is the speaking role's program, whose sends the model's world records. After a
setup, the verifier and the prover take the setup's public output before the statement and give the
stage the pair of the two as its claim, so the stage's code reads the output. No coin is drawn, and
nothing is committed to. -/
def transcript : Deployment where
  verifier context programs :=
    if programs.hearer.signature.interface.keys.contains Core.coin.key then none
    else match context with
      | [] => some (directVerifier programs.decision)
      | [output] => (statementAfter output programs.claim).map fun statement =>
        directVerifierAfter output statement programs.decision
      | _ => none
  prover context signature _ speaker :=
    match context with
    | [] => directProver signature speaker
    | [output] => (statementAfter output signature.claim).bind fun statement =>
      directProverAfter output statement signature speaker
    | _ => none
  capacity := some 0
  decodes _ _ := false

/-- **The deployment over a channel.** Its verifier takes no proof: of a tag and the claim, it runs
the hearer of the claim's stage, which hears, draws and gives the transcript, and then the decision
of the claim and that transcript, which runs the told checks. Its prover is the speaking group's
program, as with the transcript. Every type of coin is drawn, however many to a block, since the
channel gives uniform coins of every type. Nothing is committed to, and a scheme with a setup has no
verifier over a channel here. -/
def channel : Deployment where
  verifier context programs :=
    if context.isEmpty then some (channelVerifier programs.hearer programs.decision) else none
  prover context signature _ speaker :=
    if context.isEmpty then directProver signature speaker else none
  capacity := none
  decodes _ _ := true
  overChannel := true

end Deployment

end

end Demonstrandum
