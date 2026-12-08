import ZkcFormal.Tree
import ZkcFormalTests.Committed.Instance

/-!
The extraction bound of the tree module at an instance that meets its hypotheses together: a
hash of two values below `2 ^ 128` to one, trees of two leaves under one configuration, and the
library's bound for three nodes a checkpoint. The requests that a reader's checks are (`opened`,
`ack`) stay arguments: the bound does not depend on them, and no reader is here.
-/

namespace ZkcFormalTests.Tree
open Zkc.Core OracleComp OracleSpec BinaryTree InductiveMerkleTree MerkleTreeMultiExtractability
open ZkcFormal.Committed ZkcFormal.Tree
open scoped ENNReal

abbrev Digest : Type := Fin (2 ^ 128)

abbrev Query : Type := Digest × Digest

noncomputable local instance : UniformAnswerMeasure (Query →ₒ Digest) :=
  UniformAnswerMeasure.ofFiniteNonempty (Query →ₒ Digest)

/-- A hash of two values to one, without addresses. -/
def model : MerkleTreeExtractability.NodeQueryModel Query Unit Digest where
  view := { address := fun _ => (), input := id }
  mkQuery _ input := input
  address_mkQuery := by intros; rfl
  input_mkQuery := by intros; rfl

/-- One configuration: a tree of two leaves. -/
def config : Configuration Unit Unit where
  skeleton _ := .internal .leaf .leaf
  addressKey _ _ := ()

theorem nodes : ∀ tag, config.nodeBudget tag ≤ 3 := by
  intro tag
  cases tag
  decide

/-- **The tree module over this hash extracts** with the library's bound: `C` checkpoints of at
most three nodes, `Qh` queries of the adversary and `Qh` of the verifier, over `2 ^ 128`
answers. -/
theorem twoLeaves_extracts
    (opened : (service : Key) → (ins : List Committed.V.Ty) → HList Committed.M.Val ins →
      Option (TreeOpening Digest config))
    (ack : (τ : Committed.V.Ty) → Option (Committed.M.Val τ)) :
    (treeCommitment Committed.M model config 0 opened ack).Extracts fun C Qh =>
      (multiCheckpointROMErrorNumerator (C * 3) C Qh Qh : ℝ≥0∞) *
        (Nat.card Digest : ℝ≥0∞)⁻¹ :=
  treeCommitment_extracts model config 0 opened ack 3 nodes

end ZkcFormalTests.Tree
