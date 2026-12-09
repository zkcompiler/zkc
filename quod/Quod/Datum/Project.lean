module

public import Quod.Datum.Protocol
public import Quod.Datum.Core

/-!
# The program of a set of roles

`project description roles` is the description read at the roles of the list: a definition.
A step of a role in the list stays. A send from inside to outside becomes `send`, from outside
to inside `receive`; a coin becomes `coin` or `getCoin`; a step of a role outside is dropped.
A value is renumbered: its position in the program counts only the values that the roles hold.
At all roles nothing is dropped and a send is a binding: that program is the joint one.

SKELETON: the signature is real. HOLE(datum.project): the body. It must be real before the
skeleton converges, since the kernel evaluates it and a theorem is about it.
-/

namespace Quod.Datum

@[expose] public section

set_option warn.sorry false in
/-- The definition that the roles of `roles` run. -/
def project (description : Description) (roles : List Nat) : Def := sorry

end

end Quod.Datum
