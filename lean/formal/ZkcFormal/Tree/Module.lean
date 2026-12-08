module

public import ZkcFormal.Committed.HashOnly
public import VCVio.CryptoFoundations.MerkleTree.MultiExtractability.StrongBound

@[expose] public section

/-!
The commitment module of a hash tree, on the library's objects.

A token is a configuration (which gives the tree's shape and the address of each of its nodes)
and a root. An opening is the library's batch opening under a token: a choice of leaves, their
values and the labels of the pruned subtrees. Its check is the library's batch verifier, one
hash query a visited node. The table of a token is the list of its leaves in order; the
extractor reads it from a hash log by the library's extractor, a leaf that the log does not
give being filled (`treeCommitment`). An opening that is accepted and disagrees with the
extracted table disagrees with the library's extracted opening, where a leaf that the log does
not give counts (`extractedOpening_ne_of_not_agrees`).

The leaves are values of the hash's range. Rows that are hashed into leaves are not here.
-/

namespace ZkcFormal.Tree
open Zkc.Core OracleComp OracleSpec BinaryTree InductiveMerkleTree MerkleTreeMultiExtractability
open ZkcFormal.Committed

section Leaves
variable {α : Type}

/-- The leaves of a tree, in order. -/
def leavesToList : {s : Skeleton} → LeafData α s → List α
  | _, .leaf a => [a]
  | _, .internal l r => leavesToList l ++ leavesToList r

/-- The leaves of a shape read from a list in order, a leaf that the list does not reach being
filled; and the rest of the list. -/
def leavesOfList (fill : α) : (s : Skeleton) → List α → LeafData α s × List α
  | .leaf, as => (.leaf (as.headD fill), as.tail)
  | .internal l r, as =>
      let left := leavesOfList fill l as
      let right := leavesOfList fill r left.2
      (.internal left.1 right.1, right.2)

theorem leavesOfList_toList (fill : α) {s : Skeleton} (leaves : LeafData α s) (rest : List α) :
    leavesOfList fill s (leavesToList leaves ++ rest) = (leaves, rest) := by
  induction leaves generalizing rest with
  | leaf a => rfl
  | internal l r ihl ihr =>
    simp only [leavesToList, leavesOfList, List.append_assoc, ihl, ihr]

/-- Selected values are compared leaf by leaf. -/
instance decEqSelected [DecidableEq α] :
    {s : Skeleton} → (sel : LeafData Bool s) → DecidableEq (SelectedValues α sel)
  | _, .leaf true => inferInstanceAs (DecidableEq α)
  | _, .leaf false => inferInstanceAs (DecidableEq PUnit)
  | _, .internal l r =>
      @instDecidableEqProd (SelectedValues α l) (SelectedValues α r) (decEqSelected l)
        (decEqSelected r)

end Leaves

section Module
variable {V : Vocabulary} (M : Model V) {Cfg Query Address Y : Type}
  [DecidableEq Cfg] [DecidableEq Query] [DecidableEq Address] [DecidableEq Y] [SampleableType Y]

/-- **An opening of a hash tree**: a token (a configuration and a root) and the library's batch
opening for the configuration's shape. -/
structure TreeOpening (Y : Type) (config : Configuration Cfg Address) where
  tag : Cfg
  root : Y
  batch : BatchOpening Y (config.skeleton tag)

/-- A hash log of the committed game, as the library's extractor reads one. -/
def asLog (log : List (Query × Y)) : MerkleTreeExtractor.QueryLog Query Y :=
  log.map fun e => ⟨e.1, e.2⟩

/-- The leaves that the library's extractor gives for a token from a hash log, a leaf that the
log does not give being filled. -/
def extractLeaves (model : MerkleTreeExtractability.NodeQueryModel Query Address Y)
    (config : Configuration Cfg Address) (fill : Y) (log : List (Query × Y)) (tag : Cfg)
    (root : Y) : LeafData Y (config.skeleton tag) :=
  (MerkleTreeExtractor.tree model.view (config.skeleton tag) (config.addressKey tag)
    (asLog log) root).toLeafData.map (·.getD fill)

/-- **The commitment module of a hash tree.** `opened` and `ack` say which requests of a reader
are its checks, and are the instance's. Its fields are the library's objects and are read
through the definition. -/
@[reducible] noncomputable def treeCommitment
    (model : MerkleTreeExtractability.NodeQueryModel Query Address Y)
    (config : Configuration Cfg Address) (fill : Y)
    (opened : (service : Key) → (ins : List V.Ty) → HList M.Val ins →
      Option (TreeOpening Y config))
    (ack : (τ : V.Ty) → Option (M.Val τ)) : Commitment M where
  Cfg := Cfg
  Digest := Y
  decCfg := inferInstance
  decDigest := inferInstance
  Table := List Y
  decTable := inferInstance
  Opening := TreeOpening Y config
  names o := (o.tag, o.root)
  agrees o table :=
    decide (selectedValues (leavesOfList fill (config.skeleton o.tag) table).1 o.batch.selector =
      o.batch.values)
  opened := opened
  ack := ack
  Query := Query
  Reply := Y
  decQuery := inferInstance
  sampleReply := inferInstance
  check o :=
    MerkleTreeBatchExtractability.verifyOpening model (config.addressKey o.tag) o.root o.batch
  extract log tag root := leavesToList (extractLeaves model config fill log tag root)

variable {M}

/-- **An opening that disagrees with the extracted table disagrees with the library's extracted
opening** at a checkpoint of its root and of the same log. -/
theorem extractedOpening_ne_of_not_agrees
    (model : MerkleTreeExtractability.NodeQueryModel Query Address Y)
    (config : Configuration Cfg Address) (fill : Y)
    (opened : (service : Key) → (ins : List V.Ty) → HList M.Val ins →
      Option (TreeOpening Y config))
    (ack : (τ : V.Ty) → Option (M.Val τ)) (o : TreeOpening Y config) (log : List (Query × Y))
    (differs : (treeCommitment M model config fill opened ack).agrees o
      ((treeCommitment M model config fill opened ack).extract log o.tag o.root) = false) :
    Checkpoint.extractedOpening model.view
        ({ root := o.root, cumulativeLog := asLog log } : Checkpoint Query Y config o.tag)
        o.batch ≠ o.batch.map some := by
  intro same
  have values : selectedValues (MerkleTreeExtractor.tree model.view (config.skeleton o.tag)
      (config.addressKey o.tag) (asLog log) o.root).toLeafData o.batch.selector =
        o.batch.values.map some := by
    have := congrArg (fun opening => (⟨opening.selector, opening.values⟩ :
      (sel : LeafData Bool (config.skeleton o.tag)) × SelectedValues (Option Y) sel)) same
    exact eq_of_heq (Sigma.mk.inj this).2
  have agree : (treeCommitment M model config fill opened ack).agrees o
      ((treeCommitment M model config fill opened ack).extract log o.tag o.root) = true := by
    change decide (selectedValues (leavesOfList fill (config.skeleton o.tag)
      (leavesToList (extractLeaves model config fill log o.tag o.root))).1 o.batch.selector =
        o.batch.values) = true
    have whole := leavesOfList_toList fill (extractLeaves model config fill log o.tag o.root) []
    rw [List.append_nil] at whole
    rw [whole, decide_eq_true_eq, extractLeaves, ← SelectedValues.map_selectedValues, values,
      SelectedValues.map_comp]
    exact SelectedValues.map_id _
  rw [agree] at differs
  exact Bool.noConfusion differs

end Module

end ZkcFormal.Tree
