module

public import QuodLibrary.HashTree.Served
public import Demonstrandum.Bridge.World.Worlds

/-!
# Fixed functions that answer the tree's hashes as the theory's

The laws of the tree's code are stated at fixed functions whose answers at the two hashes are the
answers of the theory's hash (`TreeAnswers`). This module gives that premise at every width of a
digest. The tree's port asks a leaf at its bytes and a node at its two digests (`treePort_leaf`,
`treePort_node`; the second where the keys of the two hashes are apart). So fixed functions that
answer an operation of the two hashes by the port, as `portAnswers` does, are the theory's answers
moved along the equation of the digests' types (`ofPort`).

SKELETON: real.
-/

@[expose] public section

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment

variable {v : Vocabulary} (I : Interpretation v) {use : Key} {width : Nat}
  (leafFound : v.operationInScope? (leafHash use width).key = some (leafHash use width))
  (nodeFound : v.operationInScope? (nodeHash use width).key = some (nodeHash use width))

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

/-- The tree's port asks the hash of a node at its two digests, where the keys of the two hashes
are apart. -/
theorem treePort_node (nodeAdmitted : admits v (nodeHash use width) [] [] = true)
    (apart : (leafHash use width).key ≠ (nodeHash use width).key) (left right : D I width) :
    ((treePort I leafFound nodeFound).project
      ⟨nodeAt I nodeAdmitted left right, node_within I nodeAdmitted left right⟩).val =
        .inr (cast (digestIs I width) left, cast (digestIs I width) right) := by
  have other : ¬ within [(leafHash use width).key] (nodeAt I nodeAdmitted left right) = true := by
    simp only [within, List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq]
    exact fun same => apart same.symm
  unfold treePort Ideal.Port.join
  dsimp only
  rw [dite_eq_right_of_eq_false (eq_false other)]
  rfl

/-- The fixed functions of answers of the tree's hash: an operation of the two hashes has the
answer at what the port asks, and no other operation has one. -/
def portAnswers (answers : QueryImpl (TreeHash (List UInt8) (Digest width)) Id)
    (operation : Operation I) : Option (El I.carrier operation.reply) :=
  if inside : within (hashKeys use width) operation = true then
    let asked := (treePort I leafFound nodeFound).project ⟨operation, inside⟩
    some (cast asked.property (answers asked.val))
  else none

/-- Those fixed functions give nothing at an operation of the interaction. -/
theorem portAnswers_quiet (answers : QueryImpl (TreeHash (List UInt8) (Digest width)) Id)
    (operation : Operation I) (is : Core.isInteraction operation.declaration.key = true)
    (outside : ∀ key ∈ hashKeys use width, Core.isInteraction key = false) :
    portAnswers I leafFound nodeFound answers operation = none := by
  unfold portAnswers
  refine dite_eq_right_of_eq_false (eq_false fun inside => ?_)
  rw [within, List.contains_iff_mem] at inside
  rw [outside _ inside] at is
  cases is

/-- **Fixed functions that answer the two hashes by the port are the theory's answers**, at an
installation of the tree and keys of the two hashes that are apart. -/
theorem TreeAnswers.ofPort (install : TreeInstallation I use width)
    (apart : (leafHash use width).key ≠ (nodeHash use width).key)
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
    have asked := treePort_node I leafFound nodeFound install.nodeAdmitted apart left right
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
    (apart : (leafHash use width).key ≠ (nodeHash use width).key)
    (answers : QueryImpl (TreeHash (List UInt8) (Digest width)) Id) :
    TreeAnswers I use width (digestType width) (portAnswers I leafFound nodeFound answers)
      (answersAlong (digestIs I width) answers) :=
  TreeAnswers.ofPort I leafFound nodeFound install apart answers fun _ inside =>
    dite_eq_left_of_eq_true (eq_true inside)

end QuodLibrary.HashTree
