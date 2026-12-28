module

import QuodSchemesTests.EqualRatioLine.Programs
import QuodSchemesTests.Support.PrivateCode

/-! The published verifier of the proof of equal ratios over the line, and the private code of its
prover (`QuodSchemesTests.Unmoved`). -/

namespace QuodSchemesTests.EqualRatioLine.PrivateCode

open Demonstrandum QuodSchemesTests.EqualRatioLine.Programs QuodSchemes.EqualRatioLine

theorem unmoved :
    Unmoved (scheme 64 (2 ^ 255 - 19)) (vocabulary 64) (overLine 64) verifier prover := by
  decide +kernel

end QuodSchemesTests.EqualRatioLine.PrivateCode
