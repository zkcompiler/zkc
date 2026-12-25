module

import QuodLibrary.Arithmetic.Datum
import QuodLibrary.Arithmetic.Format
import QuodLibrary.Arithmetic.Spec
import QuodLibrary.Arithmetic.Spec.Presented
import QuodLibrary.Arithmetic.Spec.Residues
import QuodLibrary.Arithmetic.Unit
import QuodLibrary.Hash.Datum
import QuodLibrary.Hash.Spec
import QuodLibrary.Group.Datum
import QuodLibrary.Group.Spec
import QuodLibrary.MessageHash.Datum
import QuodLibrary.MessageHash.Spec
import QuodLibrary.Catalogue
import QuodLibrary.Catalogue.Datum
import QuodLibrary.Clear.Datum
import QuodLibrary.Clear.Law
import QuodLibrary.Commitment.Datum
import QuodLibrary.Commitment.Interfaces
import QuodLibrary.Commitment.Law
import QuodLibrary.Commitment.Presentation
import QuodLibrary.Commitment.Prover.Law
import QuodLibrary.Commitment.Reader
import QuodLibrary.Commitment.Tagged
import QuodLibrary.Flat.Datum
import QuodLibrary.Flat.Law
import QuodLibrary.HashTree.Datum
import QuodLibrary.HashTree.Check
import QuodLibrary.HashTree.Law
import QuodLibrary.HashTree.Levels
import QuodLibrary.HashTree.Loops
import QuodLibrary.HashTree.Present
import QuodLibrary.HashTree.Spec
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
import QuodLibrary.Provider.Prover.Share
import QuodLibrary.Provider.Prover.Wrapper
import QuodLibrary.Provider.Wrapper
import QuodLibrary.Transport.Datum
import QuodLibrary.Transport.Opening.Accepts
import QuodLibrary.Transport.Opening.Cell
import QuodLibrary.Transport.Opening.Datum
import QuodLibrary.Transport.Opening.Generated
import QuodLibrary.Transport.Opening.InHand
import QuodLibrary.Transport.Opening.Law
import QuodLibrary.Transport.Opening.Reads
import QuodLibrary.Transport.Opening.Sides
import QuodLibrary.Transport.Opening.Sender
import QuodLibrary.Transport.Opening.Spec
import QuodLibrary.Transport.Opening.Unsampled
import QuodLibrary.Transport.Opening.Wrapper
import QuodLibrary.Transport.Law
import QuodLibrary.Transport.Complete
import QuodLibrary.Transport.Line
import QuodLibrary.Transport.Sender
import QuodLibrary.Transport.Spec
import QuodLibrary.Transport.Unit
import QuodLibrary.Transport.Wrapper
import QuodLibrary.Tree.Compiled
import QuodLibrary.Tree.Datum
import QuodLibrary.Tree.Prover.Datum
import QuodLibrary.Tree.Prover.Kept
import QuodLibrary.Tree.Prover.Opening
import QuodLibrary.Tree.Goal
import QuodLibrary.Tree.Law
import QuodLibrary.Tree.Share
import QuodLibrary.Tree.Spec
import QuodLibrary.Tree.Wrapper
import DemonstrandumTests.Support.RestsOn

/-! Check the definitions of the approved units, including their input projections.

The command below reports every declaration of the units that rests on an open one, so what it
does not report rests on none. It reports none: no declaration of the units is open. Among what
rests on no hole are the laws of the two wrappers in hand (`verifierInHand_process`,
`senderInHand_process`), the comparison that the soundness of a scheme with commitments takes
(`reads_of_inHand`), that the verifier in hand accepts every proof that the sender in hand writes
(`accepts_of_inHand`), the laws of the three programs of the hash tree as a commitment
(`treeCheck_law`, `treeCommit_law`, `treePresent_law`), the goals of a scheme deployed over the
line (`goal_of_line`, `complete_of_line`), the law of the provider's code at the verifier
(`providerCodeLaw`), the tree's share and its law (`treeShare`, `treeCodeLaw`), the entry of the
provider's verifier (`providerEntry`), and the transfer of the tree provider and the goals of
soundness and completeness over a law of the provider's code taken as a hypothesis
(`treeTransfer`, `treeGoal`, `hashedComplete`). -/

/-- info: [] -/
#guard_msgs in
#rests_on_holes QuodLibrary

/-! The digest that the record of each unit has is that of the unit's meaning. Where a meaning
changes, the unit takes another version, or, where the change says the same in other words, the
record takes the digest that the command says. -/

#meanings_recorded QuodLibrary.catalogue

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
