import Zkc.Tests.Core.Deployment.Fixtures
import Zkc.Kernel.Normal

/-!
Kernel-admitted fixtures solely for the mathematical witness theorems in `ZkcCoreTests`
(`Witnesses`, `LineCarries`, `LineRetries`, `LineProperties`).

Uses the slim 2-protocol `witnessSuiteProgram` (`schnorrProto`, `retrySchnorrProto`) plus
`dagTestProgram`, keeping `Zkc.Kernel.Normal` and `noncomputable` strictly confined to the
audited witness modules and out of computable `Fixtures.lean` and `ZkcCoreExecTests`.
-/

namespace Zkc.Core.Tests.Deployment

open Zkc.Core

unseal Zkc.Core.fnMeaning Zkc.Core.roleMeaning Zkc.Core.protocolMeaning

set_option maxRecDepth 16000

/-- Slim program holding the suite/layout functions and the two witness protocols
(`schnorrProto` and `retrySchnorrProto`), preserving every key and closure identity identically. -/
def witnessSuiteProgram : NamedProgram deployVocab where
  definitions := suiteAndLayoutDefs ++ [schnorrProto, retrySchnorrProto]

noncomputable section

kernel_ok admittedSuite : Admitted deployVocab := admit witnessSuiteProgram noAssociation
attribute [irreducible] admittedSuite

theorem admittedSuite_ok :
    admit witnessSuiteProgram noAssociation = .ok admittedSuite :=
  admittedSuite.eq

kernel_ok admittedDag : Admitted deployVocab := admit dagTestProgram noAssociation
attribute [irreducible] admittedDag

theorem admittedDag_ok :
    admit dagTestProgram noAssociation = .ok admittedDag :=
  admittedDag.eq

private theorem retrySchnorr_deploy_isSome :
    (deploy deployEncoder admittedSuite retrySchnorrDecl).toOption.isSome = true := by
  decide +kernel

def retrySchnorrDeployed : Deployed deployVocab :=
  (deploy deployEncoder admittedSuite retrySchnorrDecl).toOption.get retrySchnorr_deploy_isSome

theorem retrySchnorr_deploy_ok :
    deploy deployEncoder admittedSuite retrySchnorrDecl = .ok retrySchnorrDeployed :=
  except_toOption_get_ok _ retrySchnorr_deploy_isSome

kernel_ok dagSchnorrDeployed : Deployed deployVocab :=
  deploy deployEncoder admittedDag dagSchnorrDecl
attribute [irreducible] dagSchnorrDeployed

theorem dagSchnorr_deploy_ok :
    deploy deployEncoder admittedDag dagSchnorrDecl = .ok dagSchnorrDeployed :=
  dagSchnorrDeployed.eq

private theorem schnorrIdeal_deploy_isSome :
    (deployIdeal deployEncoder idealServiceKey admittedSuite schnorrDecl).toOption.isSome = true := by
  decide +kernel

def schnorrIdealDeployed : Deployed deployVocab :=
  (deployIdeal deployEncoder idealServiceKey admittedSuite schnorrDecl).toOption.get
    schnorrIdeal_deploy_isSome

theorem schnorrIdeal_deploy_ok :
    deployIdeal deployEncoder idealServiceKey admittedSuite schnorrDecl = .ok schnorrIdealDeployed :=
  except_toOption_get_ok _ schnorrIdeal_deploy_isSome

/-- The lines of a declaration over the witness program, where it has lines. -/
def linesOf (declaration : Declaration) : Option (Lines deployVocab) :=
  (Declaration.resolve deployEncoder admittedSuite declaration).toOption.join

/-- The lines of the Schnorr scheme. -/
@[irreducible] def schnorrLines : Lines deployVocab :=
  (linesOf schnorrDecl).get (by decide +kernel)

end

end Zkc.Core.Tests.Deployment
