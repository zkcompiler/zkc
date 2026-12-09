module

public import Demonstrandum.Semantics.Spec.Readings

/-!
# The run of an interaction

The programs of the roles of a description are definitions that send, receive and get coins.
Their run together is one process: a send of one is the receive of the other, and a coin of
the public verifier is what the others get.

SKELETON: the types are real. HOLE(semantics.run): the body.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

set_option warn.sorry false in
/-- The programs of all roles, run together. The result is the results of the programs. -/
def interact (I : Interpretation) (programs : List (Process I (Val I.carrier))) :
    Process I (List (Val I.carrier)) :=
  sorry

end

end Demonstrandum
