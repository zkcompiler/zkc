module

import QuodLibrary.Arguments.Datum
import QuodLibrary.Arithmetic.Datum
import QuodLibrary.Arithmetic.Format
import QuodLibrary.Arithmetic.Primality
import QuodLibrary.Arithmetic.Primes
import QuodLibrary.Arithmetic.Spec
import QuodLibrary.Arithmetic.Spec.Inverses
import QuodLibrary.Arithmetic.Spec.Presented
import QuodLibrary.Arithmetic.Spec.Residues
import QuodLibrary.Arithmetic.Unit
import QuodLibrary.Arithmetic.Unsized
import QuodLibrary.Hash.Datum
import QuodLibrary.Hash.Spec
import QuodLibrary.Group.Datum
import QuodLibrary.Group.Spec
import QuodLibrary.MessageHash.Datum
import QuodLibrary.MessageHash.Spec
import QuodLibrary.PrimeGroup.Datum
import QuodLibrary.PrimeGroup.Format
import QuodLibrary.PrimeGroup.Module
import QuodLibrary.PrimeGroup.Spec
import QuodLibrary.PrimeGroup.Unit
import QuodLibrary.PrimeGroup.Unsized
import QuodLibrary.Catalogue
import QuodLibrary.Catalogue.Datum
import QuodLibrary.Catalogue.Line
import QuodLibrary.Catalogue.Placed
import QuodLibrary.Catalogue.UnitAt
import QuodLibrary.Clear.Datum
import QuodLibrary.Clear.Law
import QuodLibrary.Clear.Prover.Datum
import QuodLibrary.Clear.Proving
import QuodLibrary.Clear.Unit
import QuodLibrary.Commitment.Closed
import QuodLibrary.Commitment.Datum
import QuodLibrary.Commitment.Interfaces
import QuodLibrary.Commitment.Law
import QuodLibrary.Commitment.Presentation
import QuodLibrary.Commitment.Prover.Law
import QuodLibrary.Commitment.Reader
import QuodLibrary.Commitment.Served
import QuodLibrary.Commitment.Sides
import QuodLibrary.Commitment.Tagged
import QuodLibrary.Commitment.Together
import QuodLibrary.Digest.Datum
import QuodLibrary.Digest.Format
import QuodLibrary.Digest.Law
import QuodLibrary.Digest.Spec
import QuodLibrary.Digest.Spec.Supplied
import QuodLibrary.Digest.Supplied
import QuodLibrary.Flat.Asked
import QuodLibrary.Flat.Datum
import QuodLibrary.Flat.Law
import QuodLibrary.Flat.Programs
import QuodLibrary.Flat.Prover.Datum
import QuodLibrary.Flat.Proving
import QuodLibrary.Flat.Served
import QuodLibrary.Flat.Side
import QuodLibrary.Flat.Spec
import QuodLibrary.Flat.Unit
import QuodLibrary.HashTree.Datum
import QuodLibrary.HashTree.Answers
import QuodLibrary.HashTree.Asked
import QuodLibrary.HashTree.Check
import QuodLibrary.HashTree.Committing
import QuodLibrary.HashTree.Kept
import QuodLibrary.HashTree.Law
import QuodLibrary.HashTree.Levels
import QuodLibrary.HashTree.Loops
import QuodLibrary.HashTree.Present
import QuodLibrary.HashTree.Programs
import QuodLibrary.HashTree.Prover.Datum
import QuodLibrary.HashTree.Proving
import QuodLibrary.HashTree.Served
import QuodLibrary.HashTree.Side
import QuodLibrary.HashTree.Spec
import QuodLibrary.HashTree.Unit
import QuodLibrary.HashTree.Vector
import QuodLibrary.Provers
import QuodLibrary.Transport.Chosen
import QuodLibrary.Transport.Datum
import QuodLibrary.Transport.Installed
import QuodLibrary.Transport.Opening.Accepts
import QuodLibrary.Transport.Opening.Cell
import QuodLibrary.Transport.Opening.Datum
import QuodLibrary.Transport.Opening.Generated
import QuodLibrary.Transport.Opening.Header
import QuodLibrary.Transport.Opening.InHand
import QuodLibrary.Transport.Opening.Law
import QuodLibrary.Transport.Opening.Reads
import QuodLibrary.Transport.Opening.Shares
import QuodLibrary.Transport.Opening.Sides
import QuodLibrary.Transport.Opening.Sender
import QuodLibrary.Transport.Opening.Unsampled
import QuodLibrary.Transport.Opening.Wrapper
import QuodLibrary.Transport.Law
import QuodLibrary.Transport.Complete
import QuodLibrary.Transport.Generated
import QuodLibrary.Transport.Line
import QuodLibrary.Transport.Prover
import QuodLibrary.Transport.Proving
import QuodLibrary.Transport.Sender
import QuodLibrary.Transport.Spec
import QuodLibrary.Transport.Types
import QuodLibrary.Transport.Unit
import QuodLibrary.Transport.Wrapper
import DemonstrandumTests.Support.RestsOn

/-! Check the definitions of the units, with what each operation asks its service at.

The command below reports every declaration of the units that rests on an open one, so what it
does not report rests on none. It reports none: no declaration of the units is open. Among what
rests on no hole are the laws of the two wrappers in hand (`verifierInHand_process`,
`senderInHand_process`), the comparison that the soundness of a scheme with commitments takes
(`reads_of_inHand`), that the verifier in hand accepts every proof that the sender in hand writes
(`accepts_of_inHand`), that the test which the code of the uses gives is the check of each use, and
the two programs which a prover runs of them the commit and the present of each
(`checkShares_inHand`, `commitShares_inHand`), the laws of the three programs of the hash tree as a
commitment (`treeCheck_law`, `treeCommit_law`, `presentMeaning`), the laws of the tree at the
labels that a use serves, among uses whose kinds' keys are apart (`HashTree.Serves.side`,
`HashTree.Serves.tests`, `HashTree.Serves.honest`, `HashTree.Serves.runs_honest`), with the fixed
answers of its port at every width (`HashTree.TreeAnswers.ofPort`), the same laws of the flat hash
(`Flat.Serves.side`, `Flat.Serves.tests`, `Flat.Serves.honest`, `Flat.Serves.runs_honest`,
`Flat.Answers.ofPort`), the sides of the labels together and along a map of labels
(`Commitment.Side.cons`, `Commitment.Side.along`, `Commitment.Side.Honest.opens`,
`Commitment.Side.Honest.Runs.commits`), that a digest which is said reads back and is given by its
bytes alone (`Digest.read_write`, `Digest.write_of_read`) and is packed and unpacked by the
functions of a valid library (`Digest.packs_of_valid`), and the goals of a scheme deployed over the
line (`goal_of_line`, `complete_of_line`). -/

/-- info: [] -/
#guard_msgs in
#rests_on_holes QuodLibrary

/-! The digest that the record of each unit has is that of the unit's meaning. Where a meaning
changes, the record takes the digest that the command says; `docs/development.md` says when the
unit takes another version too. -/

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
