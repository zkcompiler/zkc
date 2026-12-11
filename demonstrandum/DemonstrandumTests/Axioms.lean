module

import Demonstrandum.Game
import Demonstrandum.Probability
import Demonstrandum.Security.BadCells
import Demonstrandum.Security.Carried
import Demonstrandum.Security.Commitment
import Demonstrandum.Security.Commitment.Notes
import Demonstrandum.Security.Commitment.Players
import Demonstrandum.Security.Commitment.Referee
import Demonstrandum.Security.Commitment.Replay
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
import Demonstrandum.Security.Worlds
import Demonstrandum.Semantics.Branch
import Demonstrandum.Semantics.Exits
import Demonstrandum.Semantics.Spec.Cost
import Demonstrandum.Semantics.Spec.Safe
import Demonstrandum.Semantics.Checked.Class
import Demonstrandum.Semantics.Checked.Strict
import Demonstrandum.Semantics.Checked.Expression
import Demonstrandum.Semantics.Checked.Operation
import Demonstrandum.Semantics.Checked.Body
import Demonstrandum.Semantics.Checked.Package
import Demonstrandum.Semantics.Checked
import Demonstrandum.Semantics.Reads
import Demonstrandum.Semantics.Safe
import Demonstrandum.Semantics.Spends
import Demonstrandum.Semantics.Format
import Demonstrandum.Semantics.Instantiate
import Demonstrandum.Semantics.Spec.Eval
import Demonstrandum.Semantics.Spec.Exits
import Demonstrandum.Semantics.Spec.Format
import Demonstrandum.Semantics.Spec.Kind
import Demonstrandum.Semantics.Spec.Run
import Demonstrandum.Semantics.Spec.Signature
import Demonstrandum.Semantics.Spec.Value
import Demonstrandum.Substrate
import Quod.Codec.Key
import Quod.Codec.Ty
import Quod.Datum.Bytes
import Quod.Datum.Check
import Quod.Datum.CheckCode
import Quod.Datum.CheckDescription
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
import Quod.Store.Manifest
import Quod.Store.Tag
import DemonstrandumTests.RestsOn
import DemonstrandumTests.Security.EqualRatioComplete
import DemonstrandumTests.Security.EqualRatioSound
import DemonstrandumTests.Security.SameNumberSound

/-!
What the two libraries rest on, by the kernel's own account and not read off the sources.
This module imports every module of the two libraries (`just check` refuses a module that
is not imported here). Every theorem and every definition that a module of a library
publishes is asked, whatever its namespace: one that rests on an axiom other than the three
of the library is refused, and the ones that rest on a hole are listed here. A private
declaration is not seen.

The list is the holes themselves and what is over them. The meaning of code rests on no
hole: the interpreter and the core functions are real, and so are the games of the
properties, which run the meaning of a scheme's code, the statement of a goal, which reads
them, and the theorem from a route to it. No statement of the theory is over a hole: the
route of a commitment package, the route of a package behind a line, the route of a line and
the bound of state restoration are proved. The checks of the datum, what an item of a store
reaches, the tag of a scheme and the cost of code are real, and two laws of the meaning of
code are proved: checked code never ends with a fault, and code performs within its cost. No hole is open, and the list is empty: a hole that
is added, and every declaration over it, is seen here.
-/

/--
info: []
-/
#guard_msgs (whitespace := lax) in
#rests_on_holes Demonstrandum Quod

/-! The statements of the two goals that are closed, of a scheme in code: nothing in their
modules rests on a hole, so the statements and their proofs rest on the three axioms. -/

/-- info: [] -/
#guard_msgs in
#rests_on_holes DemonstrandumTests.Security.EqualRatioSound

/-- info: [] -/
#guard_msgs in
#rests_on_holes DemonstrandumTests.Security.EqualRatioComplete

/-! The bound of the non-interactive game of a protocol with an oracle message, through a
commitment package and a line, with no assumption left: its modules rest on no hole. -/

/-- info: [] -/
#guard_msgs in
#rests_on_holes DemonstrandumTests.Security.SameNumberSound DemonstrandumTests.Security.Binding
  DemonstrandumTests.Security.SameNumber
