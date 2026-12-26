module

import QuodSchemesTests.Schnorr.Programs
import QuodSchemesTests.Support.PrivateCode

/-! The published verifier of the signature by the hash of its transcript, and the private code of
its prover (`QuodSchemesTests.Unmoved`). -/

namespace QuodSchemesTests.Schnorr.PrivateCode

open QuodSchemesTests.Schnorr.Programs QuodSchemes.Schnorr

theorem unmoved : Unmoved (scheme 0) vocabulary .transcriptAndChannel verifier prover := by
  decide +kernel

end QuodSchemesTests.Schnorr.PrivateCode
