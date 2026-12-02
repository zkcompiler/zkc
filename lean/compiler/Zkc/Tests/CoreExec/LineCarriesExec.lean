import Zkc.Tests.CoreExec.LineHelpers

/-!
Native end-to-end `linedProve`/`linedVerify` tie-in checks corresponding to the transport
non-vacuity witnesses in `Zkc.Tests.Core.Deployment.LineCarries` (`compact_wire_written`,
`schnorr_wire_written`) and the retry witness in `Zkc.Tests.Core.Deployment.LineRetries`
(`retried_prover_returns`).
-/

namespace Zkc.Core.Tests.CoreExec

open Zkc.Core
open Zkc.Core.Tests.Deployment

def runLineCarriesExecSuite (env : SuiteEnv) : Nat × Array String := runChecks do
  -- Compact Schnorr prover proof matches `compact_wire_written` (`[0, 5]`), verifier accepts it,
  -- and verifier rejects `[3, 4]` even though it also satisfies commitment recovery.
  expect "compact_wire_of_the_run" <|
    (env.linesOf schnorrCompactDecl).bind (fun L =>
      linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) L 7 13) == some [0, 5] &&
    (env.linesOf schnorrCompactDecl).map (fun L =>
      linedVerify deployModel 512 schnorrInputs (fixedNonceSource 0) L 13 [0, 5]) == some true &&
    (env.linesOf schnorrCompactDecl).map (fun L =>
      linedVerify deployModel 512 schnorrInputs (fixedNonceSource 0) L 13 [3, 4]) == some false

  -- Streaming Schnorr prover proof matches `schnorr_wire_written` (`[9, 10]`).
  expect "schnorr_wire_of_the_run" <|
    (env.linesOf schnorrDecl).bind (fun L =>
      linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) L 7 13) == some [9, 10]

  -- Retried Schnorr prover proof matches `retried_prover_returns` (`[9, 6]`).
  expect "retried_proof_is_the_rows" <|
    (env.linesOf retryPlainDecl).bind (fun L =>
      linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) L 7 13) == some [9, 6]

end Zkc.Core.Tests.CoreExec
