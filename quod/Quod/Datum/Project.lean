module

public import Quod.Datum.Protocol
public import Quod.Datum.Core

/-!
# The programs of a description

A description gives three things, each by one structural function from data to data.

- `transcript`: the type of what is public on the wire, in order: a value sent publicly, the
  handle of an oracle message, a coin; the transcript of a called description; for a loop the
  sequence of the rounds' transcripts, whose item type may mention the round; for a branch
  among all roles the variant of the arms' transcripts.
- `project description roles`: the program that the roles of the list run during the
  interaction, a definition. A step of a role in the list stays. A send from inside to outside
  is `send`, from outside to inside `receive`; a coin is `coin` or `getCoin`; a step of a role
  outside is dropped, and a told check is dropped. A value is renumbered: a position of the
  program counts only what the roles hold. Its parameters are the claim and the witnesses of
  the roles; its result is the pair of the transcript and the roles' own results. At all roles
  nothing is dropped and a send is a binding: that program is the joint one.
- `decide description`: the program that decides, after the interaction, from the claim and
  the transcript: it computes the public values again, calls each told check and rejects where
  one is false, and returns the output claim. Every side runs this same program, under the
  package that answers its queries on that side.

SKELETON: the types are real. HOLE(datum.project.transcript), HOLE(datum.project),
HOLE(datum.project.decide): the bodies. `QuodTests.Datum.Thread` holds what each must return
for one description. They must be real before the skeleton converges: the kernel evaluates
them and theorems are about them.
-/

namespace Quod.Datum

@[expose] public section

set_option warn.sorry false in
/-- The type of the public transcript of a description, over the description's naturals. -/
def Description.transcript (description : Description) : Ty := sorry

set_option warn.sorry false in
/-- The definition that the roles of `roles` run during the interaction. -/
def project (description : Description) (roles : List Nat) : Def := sorry

set_option warn.sorry false in
/-- The definition that decides from the claim and the transcript. -/
def decide (description : Description) : Def := sorry

end

end Quod.Datum
