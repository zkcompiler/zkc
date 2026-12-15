module

public import Demonstrandum.Source.Decides

/-!
# The descriptions in the class

A description is in the class (`Supported`) where every description of its linked tree is typed
jointly and fits where it is linked, and the view of its public verifier, from the layout that
typing returns, erases to a hearer (`Quod.Datum.View.erase`): the verifier only hears what the
roles outside say and draws its coins, and every branch that it takes is on a value that it
holds. A call of a child at a claim that the hearer does not hold, the result of a computation
of every role, is in the class only where the child's hearer does not read its claim
(`Quod.Datum.Hears.readsClaim`), so a child heard without its claim is in the class without
it (`hearable`).

The erasure refuses, among others, the three things that a hearer cannot do: a step of the
verifier's own or a value that it says, a call where the roles of the verifier do not play
exactly the child's verifier, so the child's route is not public, and a branch on a value that
the hearer does not hold. A message of a setup role in the body is not refused: the datum has
no field that tells a setup role from a prover.

The hearing is strict: every end with no transcript is a rejection, so no statement of the
class reads an end outside it. What projection gives on the class is a statement about the
class (`coverage`) and not part of it.

SKELETON: real. Owed, below: that a description of the class projects for every group of roles,
for the decision and for its hearer, with each program checked.
-/

namespace Demonstrandum.Source

open Quod.Datum

@[expose] public section

variable {v : Vocabulary}

mutual

/-- Whether a linked description is checked jointly: as `ResolvedDescription.checked`, with
the joint typing of each description of the tree (`Description.typed`) in the place of its
check, which also checks the programs that projection gives. The vocabulary holds the
description's, the description is typed, its instance fits, and what fills its slots and
packages is checked code that makes no handle. -/
def typedTree (v : Vocabulary) : ResolvedDescription → Bool
  | .mk d n families bindings slots packages protocols =>
    v.holds d.vocabulary && passed d.typed &&
    d.fits v n families bindings slots packages protocols &&
    checkedAll v false slots && checkedPackages v false packages &&
    fillersMakeNoHandle slots && packagesMakeNoHandle packages && typedTrees v protocols

/-- Whether every linked child is checked jointly. -/
def typedTrees (v : Vocabulary) : List (ResolvedDescription × List Size) → Bool
  | [] => true
  | (child, _) :: rest => typedTree v child && typedTrees v rest

end

mutual

/-- Whether the public verifier of a linked description has a hearer, given its claim where
`claimed`: its view erases, it reads its claim only where it is given it, and every linked child
is in the class where the hearer calls it, without its claim where a call does not give it. -/
def hearable (claimed : Bool) : ResolvedDescription → Bool
  | .mk d _ _ _ _ _ protocols =>
    match d.hearer with
    | .ok steps =>
      (claimed || !Hears.readsClaim steps) && hearableChildren (Hears.calls steps) 0 protocols
    | .error _ => false

/-- Whether each linked child from a protocol slot on is in the class where a hearer's calls
reach it. -/
def hearableChildren (calls : List (Nat × Bool)) :
    Nat → List (ResolvedDescription × List Size) → Bool
  | _, [] => true
  | slot, (child, _) :: rest =>
    hearable (Hears.claimedAt calls slot) child && hearableChildren calls (slot + 1) rest

end

/-- **The class** of a linked description: it is checked jointly, and its public verifier,
given the claim, has a hearer. -/
def Supported (v : Vocabulary) (root : ResolvedDescription) : Prop :=
  typedTree v root = true ∧ hearable true root = true

instance (v : Vocabulary) (root : ResolvedDescription) : Decidable (Supported v root) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-! ## Owed -/

set_option warn.sorry false in
/-- On the class, projection gives the program of every group of roles, the decision and the
hearer, and each passes the ordinary check of code.

HOLE(source.coverage): that the projection of a jointly typed description succeeds and gives
code that checks: an induction over the layout relating the typing context of each node to the
scope of the code of each view (`Quod.Datum.CodeScope`), with the types of the statements that
the folds of the code emit. -/
theorem coverage {root : ResolvedDescription} (supported : Supported v root) :
    (∀ group : List Nat, (∀ role ∈ group, role < root.source.signature.roles.length) →
      (root.program? v (.live group)).isSome = true) ∧
    (root.program? v .decide).isSome = true ∧ (root.program? v (.hear true)).isSome = true := by
  sorry

end

end Demonstrandum.Source
