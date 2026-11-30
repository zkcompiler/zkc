import Zkc.Tests.Core.Deployment.Fixtures
import Zkc.Tests.Core.Deployment.Behavior
import Zkc.Tests.Core.Deployment.Refusals
import Zkc.Tests.Core.Deployment.Witnesses
import Zkc.Tests.Core.Deployment.LineHelpers
import Zkc.Tests.Core.Deployment.Lines
import Zkc.Tests.Core.Deployment.LineSamples
import Zkc.Tests.Core.Deployment.LineIdeal
import Zkc.Tests.Core.Deployment.LineShapes
import Zkc.Tests.Core.Deployment.LineResolution

/-!
Core deployment, ideal random-oracle, and DAG-preserving handler specialization test suite.

Split across submodules under `Zkc/Tests/Core/Deployment/`:
- `Fixtures`: concrete models (`deployModel`, `primeOrderModel`, `twoLawModel`), admitted suites,
  layouts, protocols (including depth-8 diamond DAG), declarations, and execution helpers.
- `Behavior`: canonical wire format checks, end-to-end execution, negative controls, ideal RO
  oracle execution, distribution-aware `V.LawKey` dispatch, and linear-size DAG specialization.
- `Refusals`: fail-closed declaration, session, retry, layout, and law-keyed suite refusals.
- `Lines`, `LineSamples`, `LineIdeal`, `LineShapes`: a scheme as its lines against the layers:
  proof bytes and verdicts; the derived samples and the occurrences at which they are asked;
  the ideal transcript's line in worlds that give a challenge; declarations that differ from
  the fixtures' in the one respect that a clause of the lines depends on.
- `Witnesses`: concrete kernel-checked witness instantiations of `Statements.*`, streaming,
  derived-samples, compact, and abort-and-retry completeness, ideal RO linkage and query
  uniqueness / domain separation, and DAG specialization soundness.
-/
