module

import Demonstrandum.Security.GoalStatement
import Demonstrandum.Security.Commitment
import Demonstrandum.Security.Line
import Demonstrandum.Security.StateRestoration
import Demonstrandum.Security.Spec.Verifier
import Demonstrandum.Semantics.Instantiate
import Demonstrandum.Semantics.Exits

/-!
What each theorem of the library rests on, computed by the kernel's own account and not read
off the sources. A theorem that is proved rests on the three axioms of the library and on no
other. A theorem that is a hole, or that is stated over a hole, names `sorryAx`: when the
hole is filled, its line here changes, and a theorem that should not rest on a hole and does
is seen here.
-/

open Demonstrandum

/-! ## Proved -/

/-- info: 'Demonstrandum.holdsHandle_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms holdsHandle_encode

/-- info: 'Demonstrandum.Start.given_holdsNoHandle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Start.given_holdsNoHandle

/-- info: 'Demonstrandum.withExits_factor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withExits_factor

/-- info: 'Demonstrandum.declaration_of_key' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms declaration_of_key

/-- info: 'Demonstrandum.isCoin_coinOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isCoin_coinOf

/-- info: 'Demonstrandum.Game.within_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Game.within_mono

/-- info: 'Demonstrandum.within_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms within_counts

/-- info: 'Demonstrandum.Hearing.errorsAtMost_of_blocksAtMost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hearing.errorsAtMost_of_blocksAtMost

/-- info: 'Demonstrandum.Hearing.errorsInside_of_blocksInside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hearing.errorsInside_of_blocksInside

/-! ## Holes, and what is stated over a hole

The statement of a goal reads the games of the properties and the player that a reduction
builds, which are holes; the three bounds of the routes and the law of instantiation are
holes themselves. -/

/-- info: 'Demonstrandum.goalStatement_of_route' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms goalStatement_of_route

/-- info: 'Demonstrandum.eval_instantiate' depends on axioms: [propext, sorryAx] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_instantiate

/-- info: 'Demonstrandum.RoundByRound.stateRestoration_of_errors' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RoundByRound.stateRestoration_of_errors

/-- info: 'Demonstrandum.RoundByRound.stateRestoration' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RoundByRound.stateRestoration

/-- info: 'Demonstrandum.Package.committed_le' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Package.committed_le

/-- info: 'Demonstrandum.Line.nonInteractive_le' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Line.nonInteractive_le
