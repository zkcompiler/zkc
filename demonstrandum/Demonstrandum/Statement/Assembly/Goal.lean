module

public import Demonstrandum.Statement.Assembly
public import Demonstrandum.Statement.Coverage

/-!
# The statement of a goal at an assembly

`GoalStatement` is a proposition about any model, scheme and deployment. The statement of a goal at
an assembly (`Assembly.Statement`) says with it that the three belong together: the assembly is
valid, the scheme is admitted at the deployment, and the assembly's model covers the goal there.
These are decided and say nothing of security, so where the statement fails one can see whether the
assembly, the scheme or the model is at fault, or the goal is false.

**A statement names an assembly, and not the names of its units.** Two libraries of the same units
can write a value of a primitive type in two ways, each a format that reads back what it writes, and
a goal can hold at the one and fail at the other. So what is said of the names alone has no one
truth value. The deployment is a part of the statement too: the scheme is admitted, its programs are
covered and its goal is stated at the programs that the deployment makes.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- **The statement of a goal at an assembly**, at a deployment. -/
structure Assembly.Statement {v : Vocabulary} (a : Assembly v) (deployment : Deployment)
    (scheme : CheckedScheme) (position : Fin scheme.goals.length) : Prop where
  /-- The assembly is valid. -/
  valid : a.valid = true
  /-- The scheme is admitted at the deployment. -/
  admitted : scheme.admitted v deployment = true
  /-- The assembly's model covers the goal at the deployment. -/
  covered : a.model.covers deployment scheme position = true
  /-- What the goal claims holds at that model and the deployment. -/
  holds : GoalStatement deployment a.model scheme position

end

end Demonstrandum
