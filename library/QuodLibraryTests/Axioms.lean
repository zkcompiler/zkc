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
import QuodLibrary.Provider.Reader
import QuodLibrary.Provider.Reading
import QuodLibrary.Provider.Receipt
import QuodLibrary.Provider.Runs
import QuodLibrary.Provider.Store
import QuodLibrary.Provider.Share
import QuodLibrary.Provider.StateAsTheory
import QuodLibrary.Provider.Deciding
import QuodLibrary.Provider.Prover.Complete
import QuodLibrary.Provider.Prover.Speaks
import QuodLibrary.Provider.Prover.Datum
import QuodLibrary.Provider.Prover.Wrapper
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
import QuodLibrary.Tree.Datum
import QuodLibrary.Tree.Prover.Datum
import QuodLibrary.Tree.Goal
import QuodLibrary.Tree.Law
import QuodLibrary.Tree.Share
import QuodLibrary.Tree.Spec
import QuodLibrary.Tree.Speaks
import QuodLibrary.Tree.Wrapper
import DemonstrandumTests.Support.RestsOn

/-! Check the definitions of the approved units, including their input projections.

One hole is open in the units: the law of acceptance of the prover's code at the prover and the
verifier that the tree's reader gives (`treeProverLaw`), an instance of the law stated once for
every commitment (`ProverAccepts`). The law of the provider's code at the verifier that
the reader gives over a commitment's code is proved once for every commitment
(`providerCodeLaw`), and rests on no hole; neither do the tree's share (`treeShare`) and the
law at the tree (`treeCodeLaw`). The goal of completeness at the provider of a commitment over
a hash with no error, at the game (`proverNever`) and at a scheme (`hashedComplete`), takes a
law of acceptance as a hypothesis and rests on no hole, nor does what an outcome of the honest
run gives (`proverOutcome`). The
entry of the provider's verifier (`providerEntry`) and the goal of a scheme deployed at the tree
provider over the line (`treeGoal`) take a law as a hypothesis and rest on no hole: the bound of
the tree provider's game, which the goal reads, is proved; the transfer of the tree provider
(`treeTransfer`) rests on no hole. The error of the deployed route of the tree provider
(`treeDeployed_error`) names the entry and the provider's theorem, and rests on none; that a
scheme's generated verifier at the tree provider is the verifier in hand
(`generated_providerInHand`) rests on none, nor that its generated prover is the prover in hand
(`generated_proverInHand`), nor that the compiled interaction draws the coins of
the hearing at payloads, every one at every seed where the line's slots permit the hearing
(`hashedCompiled_permits`, `hashedCompiled_drawn`). The goal of a
scheme deployed over the line (`goal_of_line`)
is the deployed route at the trivial provider, and rests on no hole, and neither does the goal of
completeness of a scheme deployed over the line
(`complete_of_line`), nor the cells that an honest run over the line adds (`writer_cells`). -/

/--
info: [QuodLibrary.Tree.treeProverLaw]
-/
#guard_msgs (whitespace := lax) in
#rests_on_holes QuodLibrary

/-! What the hole of the units states, as a hash of its statement and a hash of the statement
with every declaration of the libraries that it is stated over. -/

/--
info: QuodLibrary.Tree.treeProverLaw: 2334608132,
  stated over 2274 declarations: 5250996200002133831
-/
#guard_msgs (whitespace := lax) in
#hole_statements QuodLibrary.Tree.treeProverLaw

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
