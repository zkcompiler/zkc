module

public import QuodLibrary.Transport.Wrapper
public import Demonstrandum.Statement.Scheme

/-!
# The programs that the deployment over the line makes of a scheme

At the deployment over the line (`lineDeployment`), a scheme with no setup stage has as its verifier
the wrapper of the line in hand (`generated_lineVerifier`), and as its prover the sender in hand
(`generated_lineProver`), around the programs that projection gives of its last stage. The laws ask
for no library and for no table of the line.
-/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum

public section

variable {v : Vocabulary} (scheme : CheckedScheme) {purpose : List UInt8}
  {profile width capacity : Nat} {sizes : Key → Option Nat}
  (bare : scheme.setupStage = none) {stage : ResolvedDescription}
  (last : scheme.claimStage = some stage) {decision : Resolved}
  (decided : scheme.decision v = some decision)
include bare last decided

/-- **The verifier that the deployment over the line makes of a scheme** is the wrapper of the line
at the deployment's purpose, around the hearer and the decision, at as many naturals as the stage
has. -/
theorem generated_lineVerifier {hearer : Resolved} (heard : scheme.hearer v = some hearer) :
    scheme.verifier v (lineDeployment purpose profile width capacity sizes) =
      some (lineEntry purpose profile width capacity hearer decision
        stage.source.signature.naturals [stage.source.signature.claim,
          stage.source.signature.transcript, stage.source.signature.output] []) := by
  simp [CheckedScheme.verifier, last, heard, decided, CheckedScheme.context, bare, lineDeployment,
    Programs.ofStage]

/-- **The prover that the deployment over the line makes of a scheme** is the sender of the line at
the root of the verifier, around the program of the roles that speak. There is one where this
program takes the claim and one witness (`lineProver`). -/
theorem generated_lineProver {speaker : Resolved} (spoke : scheme.speaker v = some speaker) :
    scheme.prover v (lineDeployment purpose profile width capacity sizes) =
      lineProver purpose profile width capacity stage.source.signature speaker := by
  simp [CheckedScheme.prover, last, decided, spoke, CheckedScheme.context, bare, lineDeployment]

end

end QuodLibrary.Transport
