module

import QuodSchemesTests.EqualRatioLine.Programs
import QuodSchemesTests.Support.PrivateCode

/-! The published verifier of the proof of equal ratios over the line, and the private code of its
prover (`QuodSchemesTests.Unmoved`). -/

namespace QuodSchemesTests.EqualRatioLine.PrivateCode

open Demonstrandum QuodSchemesTests.EqualRatioLine.Programs QuodSchemes.EqualRatioLine

/-- The registry with the reader of the line at slots of 64 bytes, where every type has as many
values as there are integers modulo `2 ^ 255 - 19`. -/
def deployments : Deployments :=
  .ofReaders [QuodLibrary.Transport.lineReader 64 1] fun _ => some (2 ^ 255 - 19)

theorem unmoved :
    Unmoved (scheme 64 (2 ^ 255 - 19)) (vocabulary 64) deployments verifier prover := by
  decide +kernel

end QuodSchemesTests.EqualRatioLine.PrivateCode
