module

public import Demonstrandum.Statement.Scheme

/-!
# The deployment over a channel

A deployment over a channel runs the verifier and the prover against each other: the verifier
hears what the prover says as the prover says it, and draws its coins as it hears, from the
model's world. So its verifier takes no proof: of a tag and the claim, it runs the hearer of
the claim's stage, which hears, draws and gives the transcript, and then the decision of the
claim and that transcript, which runs the told checks. Its prover is the speaking group's
program, as the direct deployment's. It decodes every coin type, since the channel gives
uniform coins of every type, and provides no kind of oracle message. A scheme with a setup has
no verifier over a channel here.

The template of completeness reads the run off the verifier that the deployment generates
(`CheckedScheme.channelInputs`): a verifier that takes no proof runs against the prover by the
run of two sides (`Demonstrandum.link`). The deployment's data that says the source of the
coins of a block is owed; until it is, a deployment says the channel by the verifier that it
generates.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

namespace Deployment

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

/-- **The deployment over a channel**: the verifier hears and draws as the prover speaks, and
decides on what it heard; the prover is the speaking role's program. -/
def channel : Deployment where
  verifier := fun context _ hearer decision =>
    if context.isEmpty then some (channelVerifier hearer decision) else none
  prover := fun context signature speaker =>
    if context.isEmpty then directProver signature speaker else none
  kinds := []
  decodes := fun _ => true

end Deployment

end

end Demonstrandum
