module

public import QuodLibrary.HashTree.Served
public import Demonstrandum.Bridge.World.Worlds
import QuodLibrary.Digest.Supplied

/-!
# What the laws of the tree's code ask of a library and of fixed functions

A library that holds the tree's unit at the key of a use packs and unpacks the digests that are said
by the two functions that the unit declares (`packs_of_valid`).

The laws are stated at fixed functions whose answers at the two hashes are the answers of the
theory's hash (`TreeAnswers`). This module gives that premise at every width of a digest. The tree's
port asks a leaf at its bytes and a node at its two digests (`treePort_leaf`, `treePort_node`). So
fixed functions that answer an operation of the two hashes by the port, as
`QuodLibrary.Commitment.portAnswers` does, are the theory's answers moved along the equation of the
digests' types (`ofPort`).

SKELETON: real.
-/

@[expose] public section

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibrary.Digest (D Packs digestType digestIs)

variable {v : Vocabulary} (I : Interpretation v) {use : Key} {width : Nat}
  (leafFound : v.operationInScope? (leafHash use width).key = some (leafHash use width))
  (nodeFound : v.operationInScope? (nodeHash use width).key = some (nodeHash use width))

/-- **A valid library that holds the tree's unit at the key of a use packs and unpacks its digests**
by the two functions that the unit declares there. -/
theorem packs_of_valid (library : Library v)
    (valid : Ownership.valid v library.declarations = true)
    (held : Digest width = library.carrier (names use).type)
    (supplied : entry library.carrier use width held ∈ library.units) :
    Packs library.interpretation (names use) width :=
  Digest.packs_of_valid library valid supplied (by decide +kernel) held fun _ => rfl

/-- The answers moved along an equation of types, at a leaf. -/
theorem answersAlong_leaf {Leaf A B : Type} (same : A = B)
    (answers : QueryImpl (TreeHash Leaf B) Id) (leaf : Leaf) :
    answersAlong same answers (.inl leaf) = cast same.symm (answers (.inl leaf)) := by
  subst same
  rfl

/-- The answers moved along an equation of types, at a node. -/
theorem answersAlong_node {Leaf A B : Type} (same : A = B)
    (answers : QueryImpl (TreeHash Leaf B) Id) (left right : A) :
    answersAlong same answers (.inr (left, right)) =
      cast same.symm (answers (.inr (cast same left, cast same right))) := by
  subst same
  rfl

/-- The keys of the tree's two hashes. -/
abbrev hashKeys (use : Key) (width : Nat) : List OperationKey :=
  [(leafHash use width).key, (nodeHash use width).key]

/-- The hash of a leaf is an operation of the tree's port. -/
theorem leaf_within (leafAdmitted : admits v (leafHash use width) [] [] = true)
    (bytes : ByteArray) : within (hashKeys use width) (leafAt I leafAdmitted bytes) = true := by
  simp only [within, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq]
  exact .inl rfl

/-- The hash of a node is an operation of the tree's port. -/
theorem node_within (nodeAdmitted : admits v (nodeHash use width) [] [] = true)
    (left right : D I width) :
    within (hashKeys use width) (nodeAt I nodeAdmitted left right) = true := by
  simp only [within, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq]
  exact .inr rfl

/-- The tree's port asks the hash of a leaf at its bytes. -/
theorem treePort_leaf (leafAdmitted : admits v (leafHash use width) [] [] = true)
    (bytes : ByteArray) :
    ((treePort I leafFound nodeFound).project
      ⟨leafAt I leafAdmitted bytes, leaf_within I leafAdmitted bytes⟩).val =
        .inl bytes.data.toList := by
  have own : within [(leafHash use width).key] (leafAt I leafAdmitted bytes) = true := by
    simp only [within, List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq]
    rfl
  unfold treePort Ideal.Port.join
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true own)]
  rfl

/-- The tree's port asks the hash of a node at its two digests. -/
theorem treePort_node (nodeAdmitted : admits v (nodeHash use width) [] [] = true)
    (left right : D I width) :
    ((treePort I leafFound nodeFound).project
      ⟨nodeAt I nodeAdmitted left right, node_within I nodeAdmitted left right⟩).val =
        .inr (cast (digestIs I width) left, cast (digestIs I width) right) := by
  have other : ¬ within [(leafHash use width).key] (nodeAt I nodeAdmitted left right) = true := by
    simp only [within, List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq]
    exact fun same => keys_apart use width same.symm
  unfold treePort Ideal.Port.join
  dsimp only
  rw [dite_eq_right_of_eq_false (eq_false other)]
  rfl

/-- No key of the two hashes is of the interaction. -/
theorem hashKeys_plain (use : Key) (width : Nat) :
    ∀ key ∈ hashKeys use width, Core.isInteraction key = false := by
  intro key inside
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl
  · exact leaf_plain use width
  · exact node_plain use width

/-- **Fixed functions that answer the two hashes by the port are the theory's answers**, at an
installation of the tree. -/
theorem TreeAnswers.ofPort (install : TreeInstallation I use width)
    {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}
    (answers : QueryImpl (TreeHash (List UInt8) (Digest width)) Id)
    (ported : ∀ (operation : Operation I) (inside : within (hashKeys use width) operation = true),
      fixed operation =
        some (cast ((treePort I leafFound nodeFound).project ⟨operation, inside⟩).property
          (answers ((treePort I leafFound nodeFound).project ⟨operation, inside⟩).val))) :
    TreeAnswers I use width (digestType width) fixed (answersAlong (digestIs I width) answers) where
  type := rfl
  leaf bytes := by
    have asked := treePort_leaf I leafFound nodeFound install.leafAdmitted bytes
    have given := ported _ (leaf_within I install.leafAdmitted bytes)
    generalize (treePort I leafFound nodeFound).project
      ⟨leafAt I install.leafAdmitted bytes, leaf_within I install.leafAdmitted bytes⟩ = projected
      at asked given
    obtain ⟨input, same⟩ := projected
    dsimp only at asked given
    subst asked
    unfold askAt
    rw [ofValues_leaf install]
    dsimp only
    rw [simulateQ_map, simulateQ_perform]
    change encode I.carrier _ <$> fixed (leafAt I install.leafAdmitted bytes) = _
    rw [given, answersAlong_leaf]
    rfl
  node left right := by
    have asked := treePort_node I leafFound nodeFound install.nodeAdmitted left right
    have given := ported _ (node_within I install.nodeAdmitted left right)
    generalize (treePort I leafFound nodeFound).project
      ⟨nodeAt I install.nodeAdmitted left right, node_within I install.nodeAdmitted left right⟩ =
        projected at asked given
    obtain ⟨input, same⟩ := projected
    dsimp only at asked given
    subst asked
    unfold askAt
    rw [ofValues_node install]
    dsimp only
    rw [simulateQ_map, simulateQ_perform]
    change encode I.carrier _ <$> fixed (nodeAt I install.nodeAdmitted left right) = _
    rw [given, answersAlong_node]
    rfl

/-- The fixed functions of answers of the tree's hash are the theory's answers. -/
theorem portAnswers_same (install : TreeInstallation I use width)
    (answers : QueryImpl (TreeHash (List UInt8) (Digest width)) Id) :
    TreeAnswers I use width (digestType width)
      (portAnswers I (treePort I leafFound nodeFound) answers)
      (answersAlong (digestIs I width) answers) :=
  TreeAnswers.ofPort I leafFound nodeFound install answers fun _ inside =>
    dite_eq_left_of_eq_true (eq_true inside)

end QuodLibrary.HashTree
