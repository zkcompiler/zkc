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

The hearing of a description in hand is a large computation, which a statement about it names
and does not compute: the two definitions are irreducible, and a proof opens them by their
equations (`groupHearing_eq`, `publicHearing_eq`).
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

/-- The output claim of what the run of a group ends with: the second of its three parts. -/
def outputOf {carrier : Key → Type} : Val carrier → Val carrier
  | .tuple [_, output, _] => output
  | _ => .tuple []

/-- The results of what the run of a group ends with: the third of its three parts. -/
def resultsOf {carrier : Key → Type} : Val carrier → List (Val carrier)
  | .tuple [_, _, .tuple results] => results
  | _ => []

/-- As many values as a count, from a list: its values in order, and the empty tuple where it
has no more. -/
def padded {carrier : Key → Type} (values : List (Val carrier)) : Nat → List (Val carrier)
  | 0 => []
  | count + 1 => values.headD (.tuple []) :: padded values.tail count

/-- The results of what the run of a group ends with, as many as a count: the results of the
third part, which are that many in what a run that keeps that many ends with. -/
def resultsAt {carrier : Key → Type} (count : Nat) (packet : Val carrier) : List (Val carrier) :=
  padded (resultsOf packet) count

@[simp] theorem padded_length {carrier : Key → Type} (values : List (Val carrier)) (count : Nat) :
    (padded values count).length = count := by
  induction count generalizing values with
  | zero => rfl
  | succ count ih => simp [padded, ih]

/-- As many values as a list has are the list. -/
theorem padded_all {carrier : Key → Type} :
    (values : List (Val carrier)) → padded values values.length = values
  | [] => rfl
  | value :: rest => by simp [padded, padded_all rest]

@[simp] theorem resultsAt_length {carrier : Key → Type} (count : Nat) (packet : Val carrier) :
    (resultsAt count packet).length = count :=
  padded_length _ _

/-- **The hearing of a group** of a linked description at its naturals (the instance's, then
the description's own) and what the group starts with, the claim and the witnesses of its
roles: its run, where the address of each role is its position, read as a hearing; the
transcript of the run. -/
@[irreducible] def groupHearing (read : Reader I Message) (root : ResolvedDescription)
    (group : List Nat) (sizes : List Nat) (inputs : List (Val I.carrier)) :
    Hearing Message (CoinTypeOf v) (CoinOf I) (Val I.carrier) :=
  (hearingOfBy I read (root.run I group
    (sizes ++ List.range root.source.signature.roles.length) inputs)).map wireOf

/-- **The hearing** of the public verifiers of a linked description at its naturals and a
claim: the hearing of their group at the claim and no witness. -/
@[irreducible] def publicHearing (read : Reader I Message) (root : ResolvedDescription)
    (sizes : List Nat) (claim : Val I.carrier) :
    Hearing Message (CoinTypeOf v) (CoinOf I) (Val I.carrier) :=
  groupHearing I read root root.source.signature.verifiers sizes
    (claim :: root.source.signature.verifiers.map fun _ => .tuple [])

/-- The hearing of a group is the reading of its run, of which the transcript is kept. -/
theorem groupHearing_eq (read : Reader I Message) (root : ResolvedDescription)
    (group : List Nat) (sizes : List Nat) (inputs : List (Val I.carrier)) :
    groupHearing I read root group sizes inputs =
      (hearingOfBy I read (root.run I group
        (sizes ++ List.range root.source.signature.roles.length) inputs)).map wireOf := by
  unfold groupHearing
  rfl

/-- The hearing of a description is the hearing of the group of its public verifiers. -/
theorem publicHearing_group (read : Reader I Message) (root : ResolvedDescription)
    (sizes : List Nat) (claim : Val I.carrier) :
    publicHearing I read root sizes claim =
      groupHearing I read root root.source.signature.verifiers sizes
        (claim :: root.source.signature.verifiers.map fun _ => .tuple []) := by
  unfold publicHearing
  rfl

/-- The hearing of a description is the reading of the run of its public verifiers at the
claim and no witness, of which the transcript is kept. -/
theorem publicHearing_eq (read : Reader I Message) (root : ResolvedDescription)
    (sizes : List Nat) (claim : Val I.carrier) :
    publicHearing I read root sizes claim =
      (hearingOfBy I read (root.run I root.source.signature.verifiers
        (sizes ++ List.range root.source.signature.roles.length)
        (claim :: root.source.signature.verifiers.map fun _ => .tuple []))).map wireOf := by
  rw [publicHearing_group, groupHearing_eq]

end

end Demonstrandum.Source
