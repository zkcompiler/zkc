module

public import QuodSchemes.EqualRatio.Spec
public import Quod.Datum.Equality

/-!
# The generated programs of equal ratio

Projection of the protocol gives three programs: the verifier's live program, which receives the
proof; the decision, which takes the proof out of the transcript and runs the check of a proof on
it; and the prover's program, which draws, asks and says the proof. The statement layer's reader of
the transcript reads the deployment with no coin into a wrapper over the decision, the scheme's
verifier, and one over the prover's program, the scheme's prover. The decision and the prover's
program are defined as what projection gives of the text's protocol. No program is written out:
`Code` and `Completeness` prove what the verifier and the prover do. The scheme is admitted at the
registry of the statement layer's readers, which is the registry of its assembly.
-/

namespace QuodSchemes.EqualRatio

open Demonstrandum Quod.Datum
open QuodLibrary.Arithmetic (field)
open QuodLibrary.Hash (challenge claimTy commitTy)

@[expose] public section

/-- The empty tuple. -/
abbrev unit : Ty := Core.unit

/-- A proof: the commitment and the response. -/
def proofTy : Ty := .tuple [commitTy, field]

/-! ## The programs that projection gives

The definitions are irreducible, since the elaborator would run projection wherever it opens one. A
proof computes the program with `cbv`, and decides a fact of it with the kernel. -/

/-- The decision of the scheme. -/
@[irreducible] def decision : Resolved :=
  (Proving.linked.roleProgram? vocabulary .decide).get (by decide +kernel)

/-- The program of the scheme's speaking group, the prover. -/
@[irreducible] def speaker : Resolved :=
  (Proving.linked.roleProgram? vocabulary (.live [0])).get (by decide +kernel)

/-- The generated verifier: the decision, of a tag, the claim and the transcript. -/
@[irreducible] def linkedVerify : Resolved := Deployment.directVerifier decision

/-- The generated prover: of a tag, the claim and the witness, the transcript that the prover's
program gives at the addresses of the two roles. -/
@[irreducible] def linkedProve : Resolved :=
  (Deployment.directProver Proving.description.signature speaker).get (by decide +kernel)

/-! ## The scheme's programs

They and the admission are the same at every size, which is in a goal alone
(`Demonstrandum.CheckedScheme.goals_unread`). So the kernel decides each at one size. -/

/-- **The scheme's verifier** is the one that the reader of the transcript reads the deployment with
no coin into. -/
theorem verifier_generated (size : Nat) :
    (scheme size).verifier vocabulary Deployments.transcriptAndChannel = some linkedVerify :=
  ((scheme 0).goals_unread vocabulary (scheme size).goals _).1.trans (by decide +kernel)

/-- **The scheme's prover** is the one that the reader of the transcript reads the deployment with
no coin into. -/
theorem prover_generated (size : Nat) :
    (scheme size).prover vocabulary Deployments.transcriptAndChannel = some linkedProve :=
  ((scheme 0).goals_unread vocabulary (scheme size).goals _).2.1.trans (by decide +kernel)

/-- The scheme is admitted: its one stage is typed, its verifier only hears, and it has the
shape of the games of the deployment with no coin. -/
theorem admitted (size : Nat) :
    (scheme size).admitted vocabulary Deployments.transcriptAndChannel = true :=
  ((scheme 0).goals_unread vocabulary (scheme size).goals _).2.2.1.trans (by decide +kernel)

end

end QuodSchemes.EqualRatio
