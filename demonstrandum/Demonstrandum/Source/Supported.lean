module

public import Demonstrandum.Source.Decides

/-!
# The descriptions in the class

A description is in the class (`Supported`) where every description of its linked tree is typed
jointly and fits where it is linked, and the public verifiers of every description of the tree
only hear (`Quod.Datum.ResolvedDescription.passive`): they hear what the roles outside say, draw
their coins and compute in public, and every call of theirs is a call of the child's public
verifiers.

The test refuses, among others, the two things that a group that only hears cannot do: a step
of the verifier's own or a value that it says, and a call where the roles of the verifier do
not play exactly the child's verifier, so the child's route is not public. A message of a setup
role in the body is not refused: the datum has no field that tells a setup role from a prover.

The hearing is strict: every end with no transcript is a rejection, so no statement of the
class reads an end outside it. What projection gives on the class is a statement about the
class (`coverage`) and not part of it.

SKELETON: real. Owed, below: that a description of the class projects for every group of roles
and for the decision, with each program checked, and has a hearer.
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

/-- **The class** of a linked description: it is checked jointly, and the public verifiers of
every description of its tree only hear. -/
def Supported (v : Vocabulary) (root : ResolvedDescription) : Prop :=
  typedTree v root = true ∧ root.passive = true

instance (v : Vocabulary) (root : ResolvedDescription) : Decidable (Supported v root) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-! ## Owed -/

set_option warn.sorry false in
/-- On the class, projection gives the program of every group of roles and the decision, each
passes the ordinary check of code, and the description has a hearer.

HOLE(source.coverage): that the projection of a jointly typed description succeeds and gives
code that checks: an induction over the layout relating the typing context of each node to the
scope of the code of each view (`Quod.Datum.CodeScope`), with the types of the statements that
the folds of the code emit. -/
theorem coverage {root : ResolvedDescription} (supported : Supported v root) :
    (∀ group : List Nat, (∀ role ∈ group, role < root.source.signature.roles.length) →
      (root.program? v (.live group)).isSome = true) ∧
    (root.program? v .decide).isSome = true ∧ (root.hearer? v).isSome = true := by
  sorry

end

end Demonstrandum.Source
