module

import Demonstrandum.Probability
import Demonstrandum.Security.BadCells
import Demonstrandum.Security.Carried
import Demonstrandum.Security.Commitment
import Demonstrandum.Security.GoalStatement
import Demonstrandum.Security.Line
import Demonstrandum.Security.Oracle
import Demonstrandum.Security.Replay
import Demonstrandum.Security.Spec.Commitment
import Demonstrandum.Security.Spec.Games
import Demonstrandum.Security.Spec.GoalStatement
import Demonstrandum.Security.Spec.Interaction
import Demonstrandum.Security.Spec.Line
import Demonstrandum.Security.Spec.Model
import Demonstrandum.Security.Spec.Oracle
import Demonstrandum.Security.Spec.Route
import Demonstrandum.Security.Spec.StateRestoration
import Demonstrandum.Security.Spec.Verifier
import Demonstrandum.Security.Spec.World
import Demonstrandum.Security.StateRestoration
import Demonstrandum.Security.TableRuns
import Demonstrandum.Semantics.Branch
import Demonstrandum.Semantics.Exits
import Demonstrandum.Semantics.Instantiate
import Demonstrandum.Semantics.Spec.Eval
import Demonstrandum.Semantics.Spec.Exits
import Demonstrandum.Semantics.Spec.Kind
import Demonstrandum.Semantics.Spec.Run
import Demonstrandum.Semantics.Spec.Signature
import Demonstrandum.Semantics.Spec.Value
import Demonstrandum.Substrate
import Quod.Datum.Bytes
import Quod.Datum.Check
import Quod.Datum.Core
import Quod.Datum.Def
import Quod.Datum.Digest
import Quod.Datum.Ground
import Quod.Datum.Key
import Quod.Datum.Link
import Quod.Datum.Project
import Quod.Datum.Protocol
import Quod.Datum.Resolved
import Quod.Datum.Scheme
import Quod.Datum.Ty
import Quod.Datum.Vocabulary
import DemonstrandumTests.RestsOn

/-!
What the two libraries rest on, by the kernel's own account and not read off the sources.
This module imports every module of the two libraries (`just check` refuses a module that
is not imported here). Every theorem and every definition that a module of a library
publishes is asked, whatever its namespace: one that rests on an axiom other than the three
of the library is refused, and the ones that rest on a hole are listed here. A private
declaration is not seen.

The list is the holes themselves and what is over them. The interpreter computes through the
core functions, so the meaning of code rests on that hole until it is filled, and so do
the law of a function applied to written arguments and the law that a call of a kind's read
is the read. The read of a kind itself rests on no hole. The games of the
properties run the meaning of a scheme's code, so they rest on the same hole and on no other.
The statement of a goal reads them and the player that a reduction builds, which is a hole,
and the theorem from a route to it with it. The route of a commitment package is a record that holds its law, which is a hole, and the
route of a package behind a line is over it. The route of a line and the bound of state
restoration rest on no hole. When a hole is filled the list changes, and a declaration that should
not rest on a hole and does is seen here.
-/

/--
info: [Demonstrandum.GoalStatement, Demonstrandum.completeness, Demonstrandum.coreFunction,
  Demonstrandum.cost, Demonstrandum.eval, Demonstrandum.evalArm, Demonstrandum.evalBody,
  Demonstrandum.evalExpression, Demonstrandum.evalPackage, Demonstrandum.evalStatement,
  Demonstrandum.evalStatement_branch_boolean, Demonstrandum.evalStatements,
  Demonstrandum.eval_instantiate, Demonstrandum.goalStatement_of_route, Demonstrandum.meaning,
  Demonstrandum.meanings, Demonstrandum.packageMeaning, Demonstrandum.packageMeanings,
  Demonstrandum.property, Demonstrandum.relates, Demonstrandum.solver, Demonstrandum.solvers,
  Demonstrandum.soundness, Demonstrandum.Interpretation.apply,
  Demonstrandum.Interpretation.apply_encodeAll, Demonstrandum.Interpretation.apply_read,
  Demonstrandum.Model.runs, Demonstrandum.Package.committed_le, Demonstrandum.Package.directRoute,
  Demonstrandum.Package.route, Demonstrandum.evalStatement.eq_def, Quod.Datum.Def.check,
  Quod.Datum.Description.check, Quod.Datum.Package.check, Quod.Datum.Scheme.tag,
  Quod.Datum.Store.reach]
-/
#guard_msgs (whitespace := lax) in
#rests_on_holes Demonstrandum Quod
