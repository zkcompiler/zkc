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
import QuodLibrary.Transport.Line
import QuodLibrary.Transport.Sender
import QuodLibrary.Transport.Spec
import QuodLibrary.Transport.Wrapper
import QuodLibrary.Tree.Datum
import QuodLibrary.Tree.Law
import QuodLibrary.Tree.Serving
import QuodLibrary.Tree.Spec
import QuodLibrary.Tree.Wrapper
import DemonstrandumTests.Support.RestsOn

/-! Check the definitions of the approved units, including their input projections.

One hole is open in the units: the law of the sender of the line (`senderInstance_process`).
The goal of a scheme deployed over the line (`goal_of_line`) is the deployed route at the
trivial provider, and rests on two holes of the formal library: the bias of a block of slots
and the transfer of the trivial provider. -/

/--
info: [QuodLibrary.Transport.goal_of_line, QuodLibrary.Transport.senderInstance_process]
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
