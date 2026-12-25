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
import QuodLibrary.Flat.Datum
import QuodLibrary.Flat.Law
import QuodLibrary.HashTree.Datum
import QuodLibrary.HashTree.Check
import QuodLibrary.HashTree.Law
import QuodLibrary.HashTree.Levels
import QuodLibrary.HashTree.Loops
import QuodLibrary.HashTree.Present
import QuodLibrary.HashTree.Port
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
import QuodLibrary.Provider.Prover.Law
import QuodLibrary.Provider.Prover.Share
import QuodLibrary.Provider.Prover.Wrapper
import QuodLibrary.Provider.Wrapper
import QuodLibrary.Transport.Datum
import QuodLibrary.Transport.Opening.Cell
import QuodLibrary.Transport.Opening.Datum
import QuodLibrary.Transport.Opening.InHand
import QuodLibrary.Transport.Opening.Law
import QuodLibrary.Transport.Opening.Reads
import QuodLibrary.Transport.Opening.Sides
import QuodLibrary.Transport.Opening.Sender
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
import QuodLibrary.Tree.Prover.Share
import QuodLibrary.Tree.Goal
import QuodLibrary.Tree.Law
import all QuodLibrary.Tree.Share
import QuodLibrary.Tree.Spec
import QuodLibrary.Tree.Speaks
import QuodLibrary.Tree.Wrapper
import DemonstrandumTests.Support.RestsOn

/-! Check the definitions of the approved units, including their input projections.

The command below reports every declaration of the units that rests on an open one, so what it
does not report rests on none. Which declarations are open, and what each owes, is said in
`docs/holes.md`. The law of the provider's code at the verifier (`providerCodeLaw`), the tree's
share and its law (`treeShare`, `treeCodeLaw`), the entry of the provider's verifier
(`providerEntry`), the transfer of the tree provider and the goals of soundness and completeness
over a law of the provider's code taken as a hypothesis (`treeTransfer`, `treeGoal`,
`hashedComplete`), and the goals of a scheme deployed over the line (`goal_of_line`,
`complete_of_line`) are not among those reported. -/

/--
info: [QuodLibrary.Provider.providerProverLaw,
 QuodLibrary.Tree.treeKeep_law,
 QuodLibrary.Tree.treeProverLaw,
 QuodLibrary.Tree.treeProverShare]
-/
#guard_msgs (whitespace := lax) in
#rests_on_holes QuodLibrary

/-! What the holes of the units state, each as a digest of its statement and a digest of the
statement with every declaration of this package that it is stated over. This module opens the
tree's share, since `treeKeep_law` is stated over a definition of it that shows its body to no other
module (`QuodLibrary.Tree.treeAsks`). -/

/--
info: QuodLibrary.Provider.providerProverLaw:
  0x748bdb156944a193ce497424f98eb52b3a9202733ea4572ab161aab39fa2e3fe,
  stated over 2210 declarations:
  0x857656460329bb5f69856c16a6fd8a85380283c31cb73b1dec21b42283cb4a94
QuodLibrary.Tree.treeKeep_law:
  0x98339387e4cbbf695d1872a6b921facf23669c7c37750f2561d84d39071f182f,
  stated over 1580 declarations:
  0xa039b1f87137e854269e0bf9429b0143a08555f09dc6309bcf2fa266651f56fc
-/
#guard_msgs (whitespace := lax) in
#hole_statements QuodLibrary.Provider.providerProverLaw QuodLibrary.Tree.treeKeep_law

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
