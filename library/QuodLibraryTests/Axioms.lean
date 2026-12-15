module

import QuodLibrary.Arithmetic.Datum
import QuodLibrary.Arithmetic.Spec
import QuodLibrary.Hash.Datum
import QuodLibrary.Hash.Spec
import QuodLibrary.Group.Datum
import QuodLibrary.Group.Spec
import QuodLibrary.MessageHash.Datum
import QuodLibrary.MessageHash.Spec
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
import QuodLibrary.Tree.Datum
import QuodLibrary.Tree.Law
import QuodLibrary.Tree.Serving
import QuodLibrary.Tree.Spec
import QuodLibrary.Tree.Wrapper
import DemonstrandumTests.Support.RestsOn

/-! Check the definitions of the approved units, including their input projections.

One hole is open in the units: the law of the tree's code at the verifier that the tree's
reader gives (`treeCodeLaw`). The goal of a scheme deployed over the line (`goal_of_line`) is
the deployed route at the trivial provider, and rests on one hole of the formal library, the
bias of a block of slots. The goal of completeness of a scheme deployed over the line
(`complete_of_line`) rests on no hole; where a slot can miss a coin
(`complete_of_line_missing`), it rests on the bound of a search game whose referee wins only at a
missing seed. -/

/--
info: [QuodLibrary.Transport.complete_of_line_missing, QuodLibrary.Transport.goal_of_line,
 QuodLibrary.Tree.treeCodeLaw]
-/
#guard_msgs (whitespace := lax) in
#rests_on_holes QuodLibrary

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
