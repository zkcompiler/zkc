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
import QuodLibrary.Provider.Compiled
import QuodLibrary.Provider.Answers
import QuodLibrary.Provider.Checks
import QuodLibrary.Provider.Compared
import QuodLibrary.Provider.Datum
import QuodLibrary.Provider.Handlers
import QuodLibrary.Provider.Hearing
import QuodLibrary.Provider.InHand
import QuodLibrary.Provider.Line
import QuodLibrary.Provider.Receipt
import QuodLibrary.Provider.Runs
import QuodLibrary.Provider.Share
import QuodLibrary.Provider.StateAsTheory
import QuodLibrary.Provider.Verdict
import QuodLibrary.Provider.Wrapper
import QuodLibrary.Transport.Datum
import QuodLibrary.Transport.Entry
import QuodLibrary.Transport.Law
import QuodLibrary.Transport.Complete
import QuodLibrary.Transport.Cells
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
import QuodLibrary.Tree.Share
import QuodLibrary.Tree.Spec
import QuodLibrary.Tree.Speaks
import QuodLibrary.Tree.Wrapper
import DemonstrandumTests.Support.RestsOn

/-! Check the definitions of the approved units, including their input projections.

Two holes are open in the units: the law of the provider's code at the verifier that the reader
gives over a commitment's code, stated once for every commitment (`providerCodeLaw`), and the law
of the prover's code at the prover and the verifier that the tree's reader gives
(`treeProverLaw`). The tree's share of the first (`treeShare`) rests on no hole, and the law at
the tree (`treeCodeLaw`) rests on the first alone. The goal of completeness at the tree provider with no
error, at the game (`tree_never`) and at a scheme (`treeComplete`), takes a law of the prover's
code as a hypothesis and rests on no hole, nor does what an outcome of the honest run leaves
(`tree_outcome`). No goal reads what the law says of the new cells of the line. The
entry of the provider's verifier (`providerEntry`), the route from it to the
committed game of the provider (`providerRoute`) and the goal of a scheme deployed at the tree
provider over the line (`treeGoal`) take a law as a hypothesis and rest on no hole: the bound of
the tree provider's game, which the goal reads, is proved; the transfer of the tree provider
(`treeTransfer`) rests on no hole. The error of the deployed route of the tree provider
(`treeDeployed_error`) names the entry and the provider's theorem, and rests on none; that a
scheme's generated verifier at the tree provider is the verifier in hand
(`generated_providerInHand`,
`table_generated`) rests on none, nor that its generated prover is the prover in hand
(`generated_proverInHand`, `table_proved`), nor that the compiled interaction draws the coins of
the hearing at leaf payloads, every one at every seed where the line's slots permit the hearing
(`treeCompiled_permits`, `treeCompiled_drawn`), and neither does the theorem that the transcript of a stage
whose hearer is checked and makes no handle itself holds only handles issued on its path
(`namesOf_recorded`), which the hole's condition on the stage's hearer is for. The goal of a
scheme deployed over the line (`goal_of_line`)
is the deployed route at the trivial provider, and rests on no hole, and neither does the goal of
completeness of a scheme deployed over the line
(`complete_of_line`), nor the cells that an honest run over the line adds (`writer_cells`). -/

/--
info: [QuodLibrary.Provider.providerCodeLaw, QuodLibrary.Tree.treeCodeLaw,
  QuodLibrary.Tree.treeProverLaw]
-/
#guard_msgs (whitespace := lax) in
#rests_on_holes QuodLibrary

/-! What each hole of the units states, as a hash of its statement and a hash of the statement
with every declaration of the libraries that it is stated over. -/

/--
info: QuodLibrary.Provider.providerCodeLaw: 1372463645,
  stated over 2092 declarations: 15127511046367317127
QuodLibrary.Tree.treeProverLaw: 1143761590,
  stated over 2265 declarations: 15474836790533357563
-/
#guard_msgs (whitespace := lax) in
#hole_statements QuodLibrary.Provider.providerCodeLaw QuodLibrary.Tree.treeProverLaw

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
