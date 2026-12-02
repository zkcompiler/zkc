import Zkc.Tests.Core.Deployment.Fixtures
import Zkc.Tests.Core.Deployment.Behavior
import Zkc.Tests.Core.Deployment.Refusals
import Zkc.Tests.Core.Deployment.Witnesses
import Zkc.Tests.Core.Deployment.LineHelpers
import Zkc.Tests.Core.Deployment.LineGrind
import Zkc.Tests.Core.Deployment.Lines
import Zkc.Tests.Core.Deployment.LineSamples
import Zkc.Tests.Core.Deployment.LineIdeal
import Zkc.Tests.Core.Deployment.LineShapes
import Zkc.Tests.Core.Deployment.LineResolution
import Zkc.Tests.Core.Deployment.LineLists
import Zkc.Tests.Core.Deployment.FunctionTerms
import Zkc.Tests.Core.Deployment.LineCarries
import Zkc.Tests.Core.Deployment.LineRetries
import Zkc.Tests.Core.Deployment.WhoActs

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
  the world in which the coins are asked of a service; declarations that differ from
  the fixtures' in the one respect that a clause of the lines depends on.
- `LineResolution`: what the resolution of a declaration refuses, and what its record holds.
- `LineGrind`, `LineLists`: a list of lines that is not a scheme's own: a grind's nonce as a line
  with its law (`LineGrind`), above the scheme's lines; a second teller; the keys.
- `FunctionTerms`, `LineCarries`: the fixtures' layout meets the layout's law, by the members
  of its module as terms typed by hand, and a scheme's two transports carry wires with the
  values of its runs.
- `LineRetries`: a scheme's lines above its retry, at the retried fixture: the prover with its
  retry returns from its attempts under the lines; the grind's side does not let attempts
  through.
- `WhoActs`: the rules of a typed protocol about who acts: a computation has a role, inside an
  attempt only its owner aborts, and no attempt is inside one at its own site.
- `Witnesses`: concrete kernel-checked witness instantiations of `Statements.*`, streaming,
  derived-samples, compact, and abort-and-retry completeness, ideal RO linkage and query
  uniqueness / domain separation, and DAG specialization soundness.
-/
