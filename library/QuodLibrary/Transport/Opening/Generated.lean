module

public import QuodLibrary.Transport.Opening.Wrapper
public import Demonstrandum.Statement.Scheme

/-!
# No program where the line commits to nothing

The deployment over the line with commitments (`committedDeployment`) makes the verifier in hand and
the sender in hand at the uses that it has. At no use it makes neither, of any scheme
(`not_generated_of_no_use`): where nothing is committed to, the one deployment over the line is
`lineDeployment`.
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

end

end QuodLibrary.Transport
