module

public import Demonstrandum.Semantics.Spec.Eval
public import Demonstrandum.Semantics.Spec.Readings

/-!
# The run of an interaction

The programs of the roles of a description are definitions that send, receive and get coins.
Their run together is one process: a send of one is the receive of the other, and a coin of
the public verifier is what the others get.

SKELETON: the type is real. HOLE(semantics.run): the body.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

set_option warn.sorry false in
/-- The programs of the roles, each at its inputs, run together. A send of one is the receive
of the others, and a coin of the public verifier is what the others get. The result is the
results of the programs, in order.

Owed, not stated until `project` is real: the run of the programs of the roles of a description
is the program of all its roles, where each program gets the claim and its own witness and
the joint one gets the claim and all witnesses. -/
@[no_expose] def interact (I : Interpretation) (programs : List (Process I (Val I.carrier))) :
    Process I (List (Val I.carrier)) :=
  sorry

end

end Demonstrandum
