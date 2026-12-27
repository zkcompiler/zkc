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

A linked description that is checked, whose public verifiers only hear, is in the class
(`Supported.of_checked`): the check of a description has its joint typing.

The hearing is strict: every end with no transcript is a rejection, so no statement of the
class reads an end outside it. What projection gives on the class is a statement about the
class and not part of it.

SKELETON: real. Owed and not stated, since no goal reads it yet: that a description of the class
projects for every group of roles and for the decision, with each program checked, and has a
hearer. The tests run projection at descriptions of the class.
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

mutual

/-- A linked description that is checked is checked jointly: the check of each description of its
tree has the joint typing. -/
theorem typedTree_of_checked :
    ∀ root : ResolvedDescription, root.checked v = true → typedTree v root = true
  | .mk d n families bindings slots packages protocols, valid => by
    have typed : passed d.typed = true := by
      rw [show d.typed = .ok () from ResolvedDescription.typed_of_checked valid]
      rfl
    simp only [ResolvedDescription.checked, Bool.and_eq_true] at valid
    obtain ⟨⟨⟨⟨⟨⟨⟨holds, -⟩, fits⟩, filled⟩, packed⟩, quiet⟩, quietPackages⟩, children⟩ := valid
    simp only [typedTree, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨holds, typed⟩, fits⟩, filled⟩, packed⟩, quiet⟩, quietPackages⟩,
      typedTrees_of_checked protocols children⟩

/-- Linked children that are checked are checked jointly. -/
theorem typedTrees_of_checked :
    ∀ protocols : List (ResolvedDescription × List Size),
      checkedProtocols v protocols = true → typedTrees v protocols = true
  | [], _ => rfl
  | (child, _) :: rest, valid => by
    simp only [checkedProtocols, Bool.and_eq_true] at valid
    simp only [typedTrees, Bool.and_eq_true]
    exact ⟨typedTree_of_checked child valid.1, typedTrees_of_checked rest valid.2⟩

end

/-- **A checked description whose public verifiers only hear is in the class**: what the check of a
linked description decides, with the test of only hearing, is the class. A stage that the admission
of a scheme takes is such a description. -/
theorem Supported.of_checked {root : ResolvedDescription} (checked : root.checked v = true)
    (passive : root.passive = true) : Supported v root :=
  ⟨typedTree_of_checked root checked, passive⟩

end

end Demonstrandum.Source
