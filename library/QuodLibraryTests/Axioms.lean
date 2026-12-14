module

import QuodLibrary.Arithmetic.Datum
import QuodLibrary.Arithmetic.Spec
import QuodLibrary.Hash.Datum
import QuodLibrary.Hash.Spec
import QuodLibrary.Transport.Datum
import QuodLibrary.Transport.Entry
import QuodLibrary.Transport.Law
import QuodLibrary.Transport.Line
import QuodLibrary.Transport.Spec
import DemonstrandumTests.Support.RestsOn

/-! Check the definitions of the approved units, including their input projections.

Two holes are open in the units, both of the line. The step of `coin` in the law of the line
package (`coin_step`), with the law over it (`lineSimulates`), the wrapper's equation proved
from the law (`lineInstance_process`) and its run under a world (`lineInstance_world`). The
world's answer to a cell of the line in the library's table (`lineTable_answers`), with what the
installation of the table gives over it (`lineTable_installs`). The acceptance of the line
(`lineEntry_reads`) is over both, and the goal of a scheme deployed over the line
(`goal_of_line`) is over both and over the bias of a block of slots, a hole of the formal
library. -/

/--
info: [QuodLibrary.Transport.coin_step,
 QuodLibrary.Transport.goal_of_line,
 QuodLibrary.Transport.lineEntry_reads,
 QuodLibrary.Transport.lineInstance_process,
 QuodLibrary.Transport.lineInstance_world,
 QuodLibrary.Transport.lineSimulates,
 QuodLibrary.Transport.lineTable_answers,
 QuodLibrary.Transport.lineTable_installs]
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
