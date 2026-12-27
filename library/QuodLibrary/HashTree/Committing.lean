module

public import QuodLibrary.HashTree.Side
public import QuodLibrary.HashTree.Kept
public import Demonstrandum.Theory.Opening.Prover

/-!
# The prover of the tree at the code's types, at the labels that its use serves

One use of the tree among the uses of a deployment. **The theory's prover of the tree at the types
of the code** (`prover`) commits a payload by the root of its tree, keeps the tree, and presents
the siblings of a position, the leaf's first. **It is the honest prover of the use's side**
(`honest`): at every answers of the hash, its occurrence meets the side's condition.

SKELETON: real.
-/

@[expose] public section

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibrary.Digest (digestIs)
open scoped Classical

variable {v : Vocabulary} {I : Interpretation v} {uses : List Use} {use : Use} {key : Key}
  {profile width : Nat} {types : List TypeDecl} {layout : HashTree.Layout}

namespace Serves

variable (serves : Serves I use key profile width types layout)

/-- The vector of a payload at a served label. -/
def vector (label : Served uses use) (payload : PayloadOf I label.val) :
    (serves.shape I uses).Vector (Reply (I := I) use) label :=
  cast (congrArg (El I.carrier)
    (payload_type (serves.found label) serves.shaped label.facts.2.1)) payload

/-- A digest of the unit as a commitment at a served label. -/
def comOf (label : Served uses use) (digest : Digest width) : ComOf I (groundsOf uses) label.val :=
  cast (congrArg (El I.carrier) (serves.com_type label)).symm
    (serves.packs.say (cast (digestIs I width).symm digest))

/-- The siblings of a place, from the root down, as the evidence of the code at a served label:
the leaf's first, and the digest of zeros where the list has no item. -/
def evidenceOf (label : Served uses use) (siblings : List (Digest width)) :
    EvidenceOf I (groundsOf uses) label.val :=
  cast (congrArg (El I.carrier) (serves.evidence_type label)).symm
    (siblingsAt serves.packs (siblings.reverse.map (cast (digestIs I width).symm)))

/-- The presentation's commitment of a digest as a commitment is the digest. -/
theorem com_comOf (label : Served uses use) (digest : Digest width) :
    (serves.presented uses).com label (serves.comOf label digest) = digest :=
  (congrArg (cast (digestIs I width)) ((congrArg serves.packs.hear (cast_back _ _ _)).trans
    (serves.packs.hear_say _))).trans (cast_back _ _ digest)

/-- The presentation's evidence of siblings as many as the depth, as evidence, is the siblings. -/
theorem evidence_evidenceOf (label : Served uses use) {siblings : List (Digest width)}
    (long : siblings.length = depthAt layout label.val) :
    (serves.presented uses).evidence label (serves.evidenceOf label siblings) = siblings := by
  have turned : (siblings.reverse.map (cast (digestIs I width).symm)).length =
      depthAt layout label.val := by
    rw [List.length_map, List.length_reverse, long]
  have levels : serves.levels label (serves.evidenceOf label siblings) = fun level =>
      (siblings.reverse.map (cast (digestIs I width).symm))[level.val]?.getD
        (fallback I width) := funext fun level =>
    (congrArg serves.packs.hear (congrFun (cast_back _ _ _) level)).trans
      (serves.packs.hear_say _)
  change (List.ofFn fun level => cast (digestIs I width)
    (serves.levels label (serves.evidenceOf label siblings) level)).reverse = siblings
  rw [levels]
  change (List.ofFn (cast (digestIs I width) ∘ fun level : Fin (depthAt layout label.val) =>
    (siblings.reverse.map (cast (digestIs I width).symm))[level.val]?.getD
      (fallback I width))).reverse = siblings
  rw [← List.map_ofFn, ofFn_getD (fallback I width) _ turned, List.map_map]
  have back : cast (digestIs I width) ∘ cast (digestIs I width).symm = id :=
    funext fun digest => cast_back _ _ digest
  rw [back, List.map_id, List.reverse_reverse]

variable (uses) in
/-- **The theory's prover of the tree at the types of the code**: it commits a payload by the root
of its tree, keeps the tree, and presents the siblings of a position. -/
noncomputable def prover : ProverAt I (groundsOf uses) (fun label : Served uses use => label.val)
    (TreeHash (List UInt8) (Digest width)) where
  Kept label := DigestTree (Digest width) (depthAt layout label.val)
  commit label payload :=
    (fun made => (serves.comOf label made.1, made.2)) <$>
      (Opening.Tree.prover (Digest width) (serves.encoding uses)
        (serves.shape I uses)).commit label (serves.vector label payload.val)
  present label _ kept place :=
    pure (serves.evidenceOf label
      (kept.siblings ((serves.presented uses).position label place).val))

/-- The leaves of the tree of a payload. -/
noncomputable abbrev leaves (label : Served uses use) (payload : PayloadOf I label.val) :
    Fin (2 ^ depthAt layout label.val) → List UInt8 :=
  Opening.Tree.padded (serves.encoding uses) (serves.shape I uses) label
    (serves.vector label payload)

/-- The tree of a payload at answers of the tree's hash. -/
noncomputable def built (answers : QueryImpl (TreeHash (List UInt8) (Digest width)) Id)
    (label : Served uses use) (payload : PayloadOf I label.val) :
    DigestTree (Digest width) (depthAt layout label.val) :=
  (simulateQ answers (buildTree (depthAt layout label.val) (serves.leaves label payload))).run

/-- At answers of the hash, the prover commits a payload by the root of its tree and keeps the
tree. -/
theorem committed_built (answers : QueryImpl (TreeHash (List UInt8) (Digest width)) Id)
    (label : Served uses use) (payload : SentOf I (groundsOf uses) label.val) :
    (simulateQ answers ((serves.prover uses).commit label payload)).run =
      (serves.comOf label (serves.built answers label payload.val).digest,
        serves.built answers label payload.val) := by
  change (simulateQ answers ((fun made => (serves.comOf label made.1, made.2)) <$>
    ((fun tree : DigestTree (Digest width) _ => (tree.digest, tree)) <$>
      buildTree (depthAt layout label.val) (serves.leaves label payload.val)))).run = _
  rw [simulateQ_map, simulateQ_map]
  rfl

/-- **The prover's occurrence meets the condition of the use's side**: at every answers of the
hash, the theory's path at its evidence recomputes its commitment. -/
theorem prover_honest (counted : Key)
    (answers : QueryImpl (TreeHash (List UInt8) (Digest width)) Id) (label : Served uses use)
    (payload : SentOf I (groundsOf uses) label.val) (place : QueryPosition I label.val) :
    (serves.side uses counted).valid answers
      (honestAt (serves.prover uses) answers label payload place) := by
  refine (serves.valid_iff counted answers label _ place _ _).mpr ?_
  have made := serves.committed_built answers label payload
  let tree := serves.built answers label payload.val
  let index := (serves.presented uses).position label place
  have inside : index.val < 2 ^ depthAt layout label.val :=
    index.isLt.trans_le (serves.fits label)
  have path : (tree.siblings index.val).length = depthAt layout label.val ∧
      (simulateQ answers (pathRoot (serves.leaves label payload.val
        ⟨index.val, inside⟩) (tree.siblings index.val) index.val)).run = tree.digest :=
    pathRoot_buildTree answers (depthAt layout label.val)
      (serves.leaves label payload.val) index.val inside
  have leaf : serves.leaves label payload.val ⟨index.val, inside⟩ =
      (serves.encoding uses).put label
        ((serves.presented uses).reply label (I.read label.val payload.val place)) := by
    refine (dite_eq_left_of_eq_true (eq_true index.isLt)).trans (congrArg _ ?_)
    have reads := (serves.presented uses).reads label (serves.vector label payload.val) place
    rw [show (serves.presented uses).back label (serves.vector label payload.val) = payload.val
      from cast_back _ _ _] at reads
    exact reads.symm
  change (simulateQ answers (pathRoot
    ((serves.encoding uses).put label
      ((serves.presented uses).reply label (I.read label.val payload.val place)))
    ((serves.presented uses).evidence label
      (serves.evidenceOf label ((simulateQ answers
        ((serves.prover uses).commit label payload)).run.2.siblings index.val)))
    index.val)).run =
      (serves.presented uses).com label
        (simulateQ answers ((serves.prover uses).commit label payload)).run.1
  rw [made]
  change (simulateQ answers (pathRoot _
    ((serves.presented uses).evidence label
      (serves.evidenceOf label (tree.siblings index.val))) index.val)).run =
        (serves.presented uses).com label (serves.comOf label tree.digest)
  rw [serves.com_comOf, serves.evidence_evidenceOf label path.1, ← leaf]
  exact path.2

end Serves

end QuodLibrary.HashTree
