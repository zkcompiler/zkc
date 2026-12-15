module

public import Quod.Description.Hearer
public import Demonstrandum.Source.Meaning

/-!
# The hearing of a description

The public verifiers of a description hear as they run: the hearing of a group is its meaning
(`Quod.Datum.ResolvedDescription.run`) read as a hearing (`Demonstrandum.hearingOfBy`), of which
the transcript is kept (`groupHearing`), and the hearing of a description is that of the group
of its public verifiers at the claim and no witness (`publicHearing`). There is no second
account of what the verifiers hear: no datum of a hearer and no fold of it.

A heard value is a message read at the type of the step's node, and a message that does not
read is a rejection; a drawn value is a coin of the node's type; every end of the run with no
value is a rejection, so the hearing ends with the transcript, not wrapped in an option. The
verifiers compute as they hear, as every group does: a public computation that ends with no
value, at a claim of no type of the description or by a stop, is a rejection where the run
reaches it.

The walk is written once for every kind of message: where a value of a ground type is heard,
it asks a reader for the typed value that the message is, and keeps it in the universal form.
-/

namespace Demonstrandum.Source

open Quod.Datum

@[expose] public section

variable {v : Vocabulary} (I : Interpretation v) {Message : Type}

/-- The number of naturals of a linked description: the instance's, then the description's
own. -/
def naturalsOf : ResolvedDescription → Nat
  | .mk d n _ _ _ _ _ => n + d.signature.naturals

/-- The ground type of the claim of a linked description at its naturals (the instance's,
then the description's own). -/
def claimType : ResolvedDescription → List Nat → GroundTy
  | .mk d n families _ _ _ _, sizes =>
    d.signature.claim.eval (sizes.drop n) (families.map (Ty.family (sizes.take n) [] [])) []

/-- The transcript of what the run of a group ends with: the first of its three parts. A value
of another shape, which no run ends with, has the empty transcript. -/
def wireOf {carrier : Key → Type} : Val carrier → Val carrier
  | .tuple (wire :: _) => wire
  | _ => .tuple []

/-- **The hearing of a group** of a linked description at its naturals (the instance's, then
the description's own) and what the group starts with, the claim and the witnesses of its
roles: its run, where the address of each role is its position, read as a hearing; the
transcript of the run. -/
def groupHearing (read : Reader I Message) (root : ResolvedDescription) (group : List Nat)
    (sizes : List Nat) (inputs : List (Val I.carrier)) :
    Hearing Message (CoinTypeOf v) (CoinOf I) (Val I.carrier) :=
  (hearingOfBy I read (root.run I group
    (sizes ++ List.range root.source.signature.roles.length) inputs)).map wireOf

/-- **The hearing** of the public verifiers of a linked description at its naturals and a
claim: the hearing of their group at the claim and no witness. -/
def publicHearing (read : Reader I Message) (root : ResolvedDescription) (sizes : List Nat)
    (claim : Val I.carrier) : Hearing Message (CoinTypeOf v) (CoinOf I) (Val I.carrier) :=
  groupHearing I read root root.source.signature.verifiers sizes
    (claim :: root.source.signature.verifiers.map fun _ => .tuple [])

end

end Demonstrandum.Source
