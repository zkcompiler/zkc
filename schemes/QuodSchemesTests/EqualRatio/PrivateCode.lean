module

import QuodSchemesTests.EqualRatio.Programs
import QuodSchemesTests.Support.PrivateCode

/-! The published verifier of the proof of equal ratios by the hash of its transcript, and the
private code of its prover (`QuodSchemesTests.Unmoved`). -/

namespace QuodSchemesTests.EqualRatio.PrivateCode

open QuodSchemesTests.EqualRatio.Programs QuodSchemes.EqualRatio

theorem unmoved : Unmoved (scheme 0) vocabulary .transcriptAndChannel verifier prover := by
  decide +kernel

end QuodSchemesTests.EqualRatio.PrivateCode
