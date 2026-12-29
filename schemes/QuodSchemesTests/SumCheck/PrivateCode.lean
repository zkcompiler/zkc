module

import QuodSchemesTests.SumCheck.Programs
import QuodSchemesTests.Support.PrivateCode

/-! The published verifiers of sum-check and of the tree of products over the line, and the private
code of their provers (`QuodSchemesTests.Unmoved`). -/

namespace QuodSchemesTests.SumCheck.PrivateCode

open Quod.Datum Demonstrandum QuodSchemesTests.SumCheck.Programs

/-- What the units that a text chooses for a scheme declare together, at blocks of one coin. -/
def declared (choices : DeploymentChoices) : Vocabulary :=
  ((QuodLibrary.catalogue.assembly choices 1).map (·.1)).getD ⟨[], [], [], []⟩

theorem table_unmoved : Unmoved Table.scheme (declared QuodSchemes.SumCheck.Table.choices)
    Table.deployment Table.verifier Table.prover := by
  decide +kernel

theorem tree_unmoved : Unmoved Tree.scheme (declared QuodSchemes.SumCheck.Tree.choices)
    Tree.deployment Tree.verifier Tree.prover := by
  decide +kernel

end QuodSchemesTests.SumCheck.PrivateCode
