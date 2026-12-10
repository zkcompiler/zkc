module

import Demonstrandum.Security.GoalStatement
import Demonstrandum.Security.Commitment
import Demonstrandum.Security.Line
import Demonstrandum.Security.StateRestoration
import Demonstrandum.Security.Oracle
import Demonstrandum.Security.Spec.Verifier
import Demonstrandum.Semantics.Instantiate
import Demonstrandum.Semantics.Exits
import Demonstrandum.Semantics.Spec.Run
import Quod.Datum.Scheme
import Quod.Datum.Check
import Quod.Datum.Project
import DemonstrandumTests.RestsOn

/-!
What the two libraries rest on, by the kernel's own account and not read off the sources.
Every theorem under the two namespaces is asked, and every definition whose body is not
exposed: one that rests on an axiom other than the three of the library is refused, and the
ones that rest on a hole are listed here. The list is the holes themselves and what is
stated over them: the statement of a goal from a route reads the games of the properties and
the player that a reduction builds; the law of a function applied to written arguments reads
the core functions; the bound of state restoration with one error is from the bound with
the errors of the blocks. When a hole is filled the list changes, and a theorem that should
not rest on a hole and does is seen here.
-/

/--
info: [Demonstrandum.coreFunction, Demonstrandum.cost, Demonstrandum.eval_instantiate,
  Demonstrandum.goalStatement_of_route, Demonstrandum.property, Demonstrandum.solver,
  Demonstrandum.Interpretation.apply_encodeAll, Demonstrandum.Line.nonInteractive_le,
  Demonstrandum.Package.committed_le, Demonstrandum.RoundByRound.salted,
  Demonstrandum.RoundByRound.stateRestoration,
  Demonstrandum.RoundByRound.stateRestoration_of_errors, Quod.Datum.Def.check,
  Quod.Datum.Description.check, Quod.Datum.Package.check, Quod.Datum.Scheme.tag,
  Quod.Datum.Store.reach]
-/
#guard_msgs (whitespace := lax) in
#theorems_on_holes Demonstrandum Quod
