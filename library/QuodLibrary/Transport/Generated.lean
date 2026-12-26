module

public import QuodLibrary.Transport.Wrapper
public import Demonstrandum.Statement.Scheme

/-!
# The programs that a registry generates at the reader of the line

Where the reader that a registry gives for a scheme's deployment is the reader of the line
(`lineReader`), and the scheme has no setup stage, the scheme's verifier is the wrapper of the line
in hand (`generated_lineVerifier`), and its prover is the sender in hand (`generated_lineProver`),
around the programs that projection gives of its last stage. The laws are at every registry, beside
any other readers and at any sizes of ranked primitive types: they ask for no library and for no
table of the line.
-/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum

public section

variable {v : Vocabulary} (scheme : CheckedScheme) {deployments : Deployments}
  {purpose : List UInt8} {profile width capacity : Nat}
  (deployed : scheme.deployment = lineDeployment purpose profile width capacity)
  (read : deployments.reader? scheme.deployment = some (lineReader width capacity))
  (bare : scheme.setupStage = none) {stage : ResolvedDescription}
  (last : scheme.claimStage = some stage) {decision : Resolved}
  (decided : scheme.decision v = some decision)
include deployed read bare last decided

/-- **The verifier that a registry generates at the reader of the line** is the wrapper of the line
at the deployment's purpose, around the hearer and the decision, at as many naturals as the stage
has. -/
theorem generated_lineVerifier {hearer : Resolved} (heard : scheme.hearer v = some hearer) :
    scheme.verifier v deployments =
      some (lineEntry purpose profile width capacity hearer decision
        stage.source.signature.naturals [stage.source.signature.claim,
          stage.source.signature.transcript, stage.source.signature.output] []) := by
  unfold CheckedScheme.verifier Deployments.verifier
  rw [read]
  simp [last, heard, decided, deployed, CheckedScheme.context, bare, lineReader, lineDeployment]

/-- **The prover that a registry generates at the reader of the line** is the sender of the line at
the root of the verifier, around the program of the roles that speak. There is one where this
program takes the claim and one witness (`lineProver`). -/
theorem generated_lineProver {speaker : Resolved} (spoke : scheme.speaker v = some speaker) :
    scheme.prover v deployments =
      lineProver purpose profile width capacity stage.source.signature speaker := by
  unfold CheckedScheme.prover Deployments.prover
  rw [read]
  simp [last, decided, spoke, deployed, CheckedScheme.context, bare, lineReader, lineDeployment]

end

end QuodLibrary.Transport
