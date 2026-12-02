import Zkc.Tests.Core.Deployment.Fixtures
import Zkc.Tests.Core.Deployment.WitnessFixtures
import Zkc.Tests.Core.Deployment.Witnesses
import Zkc.Tests.Core.Deployment.LineGrind
import Zkc.Tests.Core.Deployment.FunctionTerms
import Zkc.Tests.Core.Deployment.LineCarries
import Zkc.Tests.Core.Deployment.LineRetries
import Zkc.Tests.Core.Deployment.LineProperties

/-!
Kernel-checked mathematical witnesses for Core deployment, ideal random-oracle linkage,
DAG-preserving handler specialization, transport lawfulness, and retry projection.

Concrete finite-model execution regressions over `q = 11, p = 23` run natively in
`Zkc/Tests/CoreExec/` (`zkc-core-tests`, executed by `lake test`).

Submodules under `Zkc/Tests/Core/Deployment/`:
- `Fixtures`: 100% computable concrete models (`deployModel`, `primeOrderModel`), suite/layout
  functions, witness protocols (`schnorrProto`, `retrySchnorrProto`, `dagTestProgram`), and
  shared helpers (reused by both `ZkcCoreTests` and `ZkcCoreExecTests`).
- `WitnessFixtures`: slim kernel-admitted witness program (`witnessSuiteProgram`, `dagTestProgram`)
  for the audited proof modules below.
- `Witnesses`: concrete kernel-checked witness instantiations of `Statements.*`, streaming,
  derived-samples, compact, and abort-and-retry completeness, ideal RO linkage and query
  uniqueness / domain separation, and DAG specialization soundness.
- `LineGrind`, `LineProperties`: grind-line projection/blame proofs, identity and place
  injectivity witnesses, and Schnorr line-list projection/blame instantiations.
- `FunctionTerms`, `LineCarries`: layout lawfulness proofs via hand-typed function terms and
  non-vacuous transport `Carries` proofs for streaming and compact Schnorr layouts.
- `LineRetries`: retry projection and abort-recovery witnesses over `retrySchnorrProto`.
-/
