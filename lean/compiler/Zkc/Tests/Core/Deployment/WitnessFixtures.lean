import Zkc.Tests.Core.Deployment.Fixtures
import Zkc.Kernel.Normal

/-!
Kernel-admitted fixtures for the witness theorems of `ZkcCoreTests` (`LineCarries`,
`LineRetries`, `LineProperties`, `LineLeaves`, `LineComplete`, `LineEveryPath`,
`LineQuestion`).

The program `witnessSuiteProgram` holds the suite's and the layout's functions, a definition
with a recovery's signature that gives the statement's point (`fnRecoverOther`) and seven protocols (`schnorrProto`,
`retrySchnorrProto`, `pairProto`, `authoredSchnorrProto`, `blockRoundsProto`,
`blocksAppliedProto`, `coinAbortProto`). `Zkc.Kernel.Normal` and
`noncomputable` stay in the audited witness modules, out of the computable `Fixtures.lean` and
of `ZkcCoreExecTests`.
-/

namespace Zkc.Core.Tests.Deployment

open Zkc.Core

unseal Zkc.Core.fnMeaning Zkc.Core.roleMeaning Zkc.Core.protocolMeaning

set_option maxRecDepth 16000

/-- Slim program holding the suite/layout functions and the witness protocols, preserving
every key and closure identity identically. -/
def witnessSuiteProgram : NamedProgram deployVocab where
  definitions :=
    suiteAndLayoutDefs ++ [fnRecoverOther] ++
      [schnorrProto, retrySchnorrProto, pairProto, authoredSchnorrProto, blockRoundsProto,
        blocksAppliedProto, coinAbortProto]

noncomputable section

kernel_ok admittedSuite : Admitted deployVocab := admit witnessSuiteProgram noAssociation
attribute [irreducible] admittedSuite

theorem admittedSuite_ok :
    admit witnessSuiteProgram noAssociation = .ok admittedSuite :=
  admittedSuite.eq

/-- The lines of a declaration over the witness program, where it has lines. -/
def linesOf (declaration : Declaration) : Option (Lines deployVocab) :=
  (Declaration.resolve deployEncoder admittedSuite declaration).toOption.join

/-- The lines of the Schnorr scheme. -/
@[irreducible] def schnorrLines : Lines deployVocab :=
  (linesOf schnorrDecl).get (by decide +kernel)

end

end Zkc.Core.Tests.Deployment
