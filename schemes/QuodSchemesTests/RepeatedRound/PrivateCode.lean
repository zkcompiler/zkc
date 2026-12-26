module

import QuodSchemesTests.RepeatedRound.Programs
import QuodSchemesTests.Support.PrivateCode

/-! The published verifier of the repeated round over the line, and the private code of its prover
(`QuodSchemesTests.Unmoved`). -/

namespace QuodSchemesTests.RepeatedRound.PrivateCode

open QuodSchemesTests.RepeatedRound.Programs QuodSchemes.RepeatedRound

theorem unmoved : Unmoved (scheme 2 3) vocabulary assembly.deployments verifier prover := by
  decide +kernel

end QuodSchemesTests.RepeatedRound.PrivateCode
