module

meta import QuodProofs.Application
import QuodProofs.EqualRatio
import QuodSchemes.EqualRatio.Soundness.Rule
import QuodSchemes.EqualRatio.Completeness.Rule
import QuodProofsTests.EqualRatio.Author
import QuodSchemes.EqualRatio.Algebra.HonestResponse

/-! A replacement proof and a library proof at the registered goals. -/

namespace QuodProofsTests.EqualRatio

open Lean Meta QuodProofs QuodProofs.EqualRatio QuodSchemes.EqualRatio

example : soundness := by_elab
  let plan ← derive (← proposition ``soundness) #[``UniqueChallenge, ``HonestResponse]
    #[``Soundness.of_unique_challenge, ``Completeness.of_honest_response]
  return mkApp plan.value (mkConst ``separate)

example : completeness := by_elab
  let plan ← derive (← proposition ``completeness) #[``UniqueChallenge, ``HonestResponse]
    #[``Soundness.of_unique_challenge, ``Completeness.of_honest_response]
  return mkApp plan.value (mkConst ``honest_response)

end QuodProofsTests.EqualRatio
