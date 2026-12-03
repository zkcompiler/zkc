import Zkc.Tests.Core.Deployment.Fixtures
import Zkc.Tests.Core.Deployment.WitnessFixtures
import Zkc.Tests.Core.Deployment.LineGrind
import Zkc.Tests.Core.Deployment.FunctionTerms
import Zkc.Tests.Core.Deployment.LineCarries
import Zkc.Tests.Core.Deployment.LineLeaves
import Zkc.Tests.Core.Deployment.LineRetries
import Zkc.Tests.Core.Deployment.LineProperties
import Zkc.Tests.Core.Deployment.Conformance

/-!
Kernel-checked witnesses of a scheme as its lines: the layout's law and the transports'
theorems at records, and the runs of a retried prover's attempts.

The rows that evaluate a scheme over the finite models (`q = 11, p = 23`) run natively in
`Zkc/Tests/CoreExec/` (`zkc-core-tests`, executed by `lake test`).

Submodules under `Zkc/Tests/Core/Deployment/`:
- `Fixtures`: the computable model (`deployModel`), the suite's and the
  layout's functions, protocols and declarations, shared by `ZkcCoreTests` and
  `ZkcCoreExecTests`.
- `WitnessFixtures`: the kernel-admitted program of the witness modules below.
- `LineGrind`, `LineProperties`: the grind as a line with its laws; the identity's and the
  place's injectivity; the projections of the Schnorr scheme under lists of lines.
- `FunctionTerms`, `LineCarries`: the fixtures' functions as terms typed by hand; the layout's
  law and the two transports' `Carries` at records.
- `LineLeaves`: a scheme whose message is composed of more than one leaf: its record's leaves
  and the units that its transport writes and its format reads back.
- `LineRetries`: the retried fixture's attempts under its lines, and its retried prover.
- `LineComplete`, `LineEveryPath`: a scheme is complete on a run, at seven instances and a
  control; and it is accepted where its protocol is complete on every path, at four records,
  with a record at which a coin's draws run out and the scheme is not accepted, and two
  controls.
- `Conformance`: a role's meaning conforms to its protocol's shape, and the retried attempt
  begins once with every abort inside its body, at protocols with an application, a loop, a
  choice and blocks; controls of the decisions on the shape.
-/
