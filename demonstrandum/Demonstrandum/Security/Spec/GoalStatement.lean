module

public import Demonstrandum.Security.Spec.World

/-!
# The statement of a goal

One function gives the proposition that a goal claims of a scheme. It takes the code in hand.
The meanings in the proposition are the interpreter's on that code, and a cost is the code's;
so a statement cannot be about a verifier other than the one it is given. What is chosen
beside the code, the world and the bound as a function of the adversary's budget, is an
argument that the claim names.

A claim is a declaration, in a module of a scheme that holds its statements and no proof: the
interpretation, the world, the bound, and the proposition as this function at them and at the
code that the loader declared for the scheme's digests. The gate checks that the declaration
is this function at that code and compares the type of the goal's theorem with it; a reader of
a release reads that module, this function and the games it names, and nothing of a proof.

SKELETON: the types are real. HOLE(security.goal): the games and the body.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- A hypothesis that a theorem may leave open: an entry of the registry. -/
structure RegistryEntry where
  name : String
  statement : Prop

set_option warn.sorry false in
/-- The proposition that `goal` claims of `scheme`, in the world `world`, with the error
`bound` at the adversary's budget. -/
@[no_expose] def GoalStatement (I : Interpretation) {handled : Operation I → Prop} (world : World I handled)
    (scheme : Scheme Resolved) (goal : Goal Resolved) (bound : Budget → ENNReal) : Prop :=
  sorry

end

end Demonstrandum
