module

public import QuodLibrary.Transport.Opening.Wrapper
public import Demonstrandum.Statement.Scheme

/-!
# The programs that the deployment over the line with commitments makes of a scheme

At the deployment over the line with commitments (`committedDeployment`), a scheme with no setup
stage has as its verifier the verifier in hand at the uses (`generated_committedVerifier`), where
there is a use and the code of each serves its kind, and as its prover the sender in hand at the
uses as a prover has them (`generated_committedProver`), where also what a prover runs of each goes
with the code. Both are around the programs that projection gives of the scheme's last stage. At no
use neither program is made, of any scheme (`not_generated_of_no_use`).
-/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum

public section

/-- **At no use the deployment over the line with commitments makes neither program**, of any
scheme. -/
theorem not_generated_of_no_use (v whole : Vocabulary) (scheme : CheckedScheme)
    (purpose : List UInt8) (profile width capacity : Nat) :
    let deployment := committedDeployment whole [] purpose profile width capacity
    scheme.verifier v deployment = none ∧ scheme.prover v deployment = none := by
  simp [CheckedScheme.verifier, CheckedScheme.prover, committedDeployment]

variable {v whole : Vocabulary} (scheme : CheckedScheme) {uses : List CommittingUse}
  {purpose : List UInt8} {profile width capacity : Nat}
  (bare : scheme.setupStage = none) {stage : ResolvedDescription}
  (last : scheme.claimStage = some stage) {decision : Resolved}
  (decided : scheme.decision v = some decision) (some_ : uses ≠ [])
  (serves : ∀ use ∈ uses, use.code.serves whole use.kind = true)
include bare last decided some_ serves

/-- **The verifier that the deployment over the line with commitments makes of a scheme** is the
verifier in hand at its uses. -/
theorem generated_committedVerifier {hearer : Resolved}
    (heard : scheme.hearer v = some hearer) :
    scheme.verifier v (committedDeployment whole uses purpose profile width capacity) =
      committedVerifier whole (checkedUses uses) purpose profile width capacity
        (.ofStage stage.source.signature hearer decision) := by
  have used : uses.isEmpty = false := by simpa using some_
  simp only [CheckedScheme.verifier, last, heard, decided, CheckedScheme.context, bare,
    committedDeployment, used, List.all_eq_true.mpr serves]
  rfl

/-- **The prover that the deployment over the line with commitments makes of a scheme** is the
sender in hand at its uses as a prover has them. -/
theorem generated_committedProver
    (goes : ∀ use ∈ uses, use.committing.serves use.code whole use.kind = true)
    {speaker : Resolved} (spoke : scheme.speaker v = some speaker) :
    scheme.prover v (committedDeployment whole uses purpose profile width capacity) =
      committedProver whole uses purpose profile width capacity stage.source.signature decision
        speaker := by
  have used : uses.isEmpty = false := by simpa using some_
  have both : uses.all (fun use => use.code.serves whole use.kind &&
      use.committing.serves use.code whole use.kind) = true :=
    List.all_eq_true.mpr fun use member => by simp only [serves use member, goes use member,
      Bool.and_self]
  simp only [CheckedScheme.prover, last, decided, spoke, CheckedScheme.context, bare,
    committedDeployment, used, both]
  rfl

end

end QuodLibrary.Transport
