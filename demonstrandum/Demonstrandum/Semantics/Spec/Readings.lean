module

public import Demonstrandum.Semantics.Spec.Eval

/-!
# The two readings

`stop` and `reject` are operations. A reading is a handler of them that passes every other
operation through. The total reading has no exit: `stop` does nothing and `reject` sets the
verdict false. The strict reading, which is what runs, ends at either.

SKELETON: the types are real. HOLE(semantics.readings): the two handlers.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- How a strict run ends early: with an error, or with the verdict false. -/
inductive Exit where
  | stop
  | reject

set_option warn.sorry false in
/-- The total reading. The state is the verdict: it starts true and is only ever set false. -/
def total (I : Interpretation) : QueryImpl (signature I) (StateT Bool (Process I)) := sorry

set_option warn.sorry false in
/-- The strict reading. -/
def strict (I : Interpretation) : QueryImpl (signature I) (ExceptT Exit (Process I)) := sorry

end

end Demonstrandum
