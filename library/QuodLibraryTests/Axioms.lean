module

import QuodLibrary.Arithmetic.Datum
import QuodLibrary.Arithmetic.Spec
import QuodLibrary.Hash.Datum
import QuodLibrary.Hash.Spec
import QuodLibrary.Group.Datum
import QuodLibrary.Group.Spec
import QuodLibrary.MessageHash.Datum
import QuodLibrary.MessageHash.Spec
import QuodLibrary.Position.Datum
import QuodLibrary.Position.Law
import QuodLibrary.Position.Spec
import QuodLibrary.Transport.Datum
import QuodLibrary.Transport.Entry
import QuodLibrary.Transport.Law
import QuodLibrary.Transport.Complete
import QuodLibrary.Transport.Missing
import QuodLibrary.Transport.Line
import QuodLibrary.Transport.Sender
import QuodLibrary.Transport.Spec
import QuodLibrary.Transport.Wrapper
import QuodLibrary.Tree.Compiled
import QuodLibrary.Tree.Complete
import QuodLibrary.Tree.Datum
import QuodLibrary.Tree.Prover.Datum
import QuodLibrary.Tree.Goal
import QuodLibrary.Tree.Law
import QuodLibrary.Tree.Serving
import QuodLibrary.Tree.Spec
import QuodLibrary.Tree.Speaks
import QuodLibrary.Tree.Wrapper
import DemonstrandumTests.Support.RestsOn

/-! Check the definitions of the approved units, including their input projections.

Two holes are open in the units: the law of the tree's code at the verifier that the tree's reader
gives (`treeCodeLaw`), and the law of the prover's code at the prover and the verifier that the
tree's reader gives (`treeProverLaw`). The goal of completeness at the tree provider with no
error, at the game (`tree_never`) and at a scheme (`treeComplete`), takes a law of the prover's
code as a hypothesis and rests on no hole, nor does what an outcome of the honest run leaves
(`tree_outcome`). The goal where a slot can
miss a coin is not stated, so nothing reads what the law says of the new cells of the line. The
entry of the tree's verifier (`treeEntry`), the route from it to the
committed game of the tree provider (`treeRoute`) and the goal of a scheme deployed at the tree
provider over the line (`treeGoal`) take a law as a hypothesis and rest on no hole of the units: the
entry and the route rest on none, and the goal on the bound of the tree provider's game; the transfer of the tree provider (`treeTransfer`) rests on
no hole. The error of the deployed route of the tree provider (`treeDeployed_error`) names the
entry and the provider's theorem, and rests on the holes that they rest on; that a scheme's
generated verifier at the tree provider is the verifier in hand (`generated_providerInHand`,
`table_generated`) rests on none, nor that its generated prover is the prover in hand
(`generated_proverInHand`, `table_proved`), nor that the compiled interaction draws the coins of
the hearing at leaf payloads, every one at every seed where the slots decode them
(`treeCompiled_permits`, `treeCompiled_drawn`), and neither does the theorem that the transcript of a stage
whose hearer is checked and makes no handle itself holds only handles issued on its path
(`namesOf_recorded`), which the hole's condition on the stage's hearer is for. The goal of a
scheme deployed over the line (`goal_of_line`)
is the deployed route at the trivial provider, and rests on no hole, and neither does the goal of
completeness of a scheme deployed over the line
(`complete_of_line`); where a slot can miss a coin (`complete_of_line_missing`),
it rests on the bound of a search game whose referee wins only at a missing seed. -/

/--
info: [QuodLibrary.Transport.complete_of_line_missing, QuodLibrary.Tree.treeCodeLaw,
 QuodLibrary.Tree.treeDeployed_error, QuodLibrary.Tree.treeGoal, QuodLibrary.Tree.treeProverLaw]
-/
#guard_msgs (whitespace := lax) in
#rests_on_holes QuodLibrary

/-! What each hole of the units states, as a hash of its statement and a hash of the statement
with every declaration of the libraries that it is stated over. -/

/--
info: QuodLibrary.Tree.treeCodeLaw: 3308516808,
  stated over 2155 declarations: 11917709612696510310
QuodLibrary.Tree.treeProverLaw: 2247074209,
  stated over 2166 declarations: 16537516633141568208
-/
#guard_msgs (whitespace := lax) in
#hole_statements QuodLibrary.Tree.treeCodeLaw QuodLibrary.Tree.treeProverLaw

/-- info: [] -/
#guard_msgs in
#declared_twice QuodLibrary Demonstrandum Quod

/-! No module of the units derives an equation of the interpreter's recursion: the law of the
line package evaluates the package's bodies by the steps of the interpreter. -/

/-- info: [] -/
#guard_msgs in
#derives_equations_of Demonstrandum.evalStatement Demonstrandum.evalBody
  Demonstrandum.evalStatements Demonstrandum.evalArm Demonstrandum.meaning
  Demonstrandum.packageMeaning Demonstrandum.meanings Demonstrandum.packageMeanings
