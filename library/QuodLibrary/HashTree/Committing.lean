module

public import QuodLibrary.HashTree.Across
public import QuodLibrary.HashTree.Kept
public import Demonstrandum.Theory.Opening.Prover

/-!
# The prover of the tree at the code's types, at every label

One use of the tree among the uses, and no other use. **The theory's prover of the tree at the
types of the code** (`prover`) commits a payload by the root of its tree, keeps the tree, and
presents the siblings of a position, the leaf's first. **It opens the rules of the commitment**
(`opens`): at every answers of the hashes, the check passes at its openings.

SKELETON: real.
-/

@[expose] public section

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open scoped Classical

variable {v : Vocabulary} {I : Interpretation v} {uses : List Use} {use : Use} {key : Key}
  {profile width : Nat} {types : List TypeDecl} {layout : HashTree.Layout}

/-- Where the use is alone, a label that a commitment serves is served by the use. -/
theorem Alone.served (alone : Alone uses use) {label : OracleLabel}
    (serves : (groundsOf uses).serves label = true) : useAt? uses label = some use := by
  obtain ⟨other, found⟩ := Option.isSome_iff_exists.mp serves
  exact found.trans (congrArg some (alone _ _ found))

namespace Serves

variable (serves : Serves I use key profile width types layout) (alone : Alone uses use)

/-- The vector of a payload at a served label. -/
def vector (label : Served uses use) (payload : PayloadOf I label.val) :
    (serves.shape I uses).Vector (Reply (I := I) use) label :=
  cast (congrArg (El I.carrier)
    (payload_type (serves.found label) serves.shaped label.facts.2.1)) payload

/-- A digest of the unit as a commitment at a served label. -/
def comOf (label : Served uses use) (digest : Digest width) : ComOf I (groundsOf uses) label.val :=
  cast (congrArg (El I.carrier) (serves.com_type label)).symm (cast (digestIs I width).symm digest)

/-- The siblings of a place, from the root down, as the evidence of the code at a served label:
the leaf's first, and the digest of zeros where the list has no item. -/
def evidenceOf (label : Served uses use) (siblings : List (Digest width)) :
    EvidenceOf I (groundsOf uses) label.val :=
  cast (congrArg (El I.carrier) (serves.evidence_type label)).symm
    (siblingsAt (siblings.reverse.map (cast (digestIs I width).symm)))

/-- The presentation's commitment of a digest as a commitment is the digest. -/
theorem com_comOf (label : Served uses use) (digest : Digest width) :
    (serves.presented uses).com label (serves.comOf label digest) = digest := by
  change cast (digestIs I width) (cast _ (cast _ (cast _ digest))) = digest
  rw [cast_back, cast_back]

/-- The presentation's evidence of siblings as many as the depth, as evidence, is the siblings. -/
theorem evidence_evidenceOf (label : Served uses use) {siblings : List (Digest width)}
    (long : siblings.length = depthAt layout label.val) :
    (serves.presented uses).evidence label (serves.evidenceOf label siblings) = siblings := by
  have turned : (siblings.reverse.map (cast (digestIs I width).symm)).length =
      depthAt layout label.val := by
    rw [List.length_map, List.length_reverse, long]
  have levels : serves.levels label (serves.evidenceOf label siblings) =
      siblingsAt (siblings.reverse.map (cast (digestIs I width).symm)) := cast_back _ _ _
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

include alone in
/-- **The theory's prover of the tree at the types of the code**: it commits a payload by the root
of its tree, keeps the tree, and presents the siblings of a position. -/
noncomputable def prover : Opening.Prover (Family width) (ComOf I (groundsOf uses))
    (SentOf I (groundsOf uses)) (QueryPosition I) (EvidenceOf I (groundsOf uses)) where
  Kept label := DigestTree (Digest width) (depthAt layout label)
  commit label payload :=
    let served : Served uses use := ⟨label, alone.served payload.property⟩
    (fun made => (serves.comOf served made.1, made.2)) <$>
      liftComp ((Opening.Tree.prover (Digest width) (serves.encoding uses)
        (serves.shape I uses)).commit served (serves.vector served payload.val)) (Family width)
  present label payload kept place :=
    let served : Served uses use := ⟨label, alone.served payload.property⟩
    pure (serves.evidenceOf served
      (kept.siblings ((serves.presented uses).position served place).val))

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

/-- At answers of the hashes, the prover commits a payload by the root of its tree and keeps the
tree. -/
theorem committed_built (answers : QueryImpl (Family width) Id) (label : OracleLabel)
    (payload : SentOf I (groundsOf uses) label) :
    let served : Served uses use := ⟨label, alone.served payload.property⟩
    (simulateQ answers ((serves.prover alone).commit label payload)).run =
      (serves.comOf served (serves.built (treeAnswers answers) served payload.val).digest,
        serves.built (treeAnswers answers) served payload.val) := by
  intro served
  change (simulateQ answers ((fun made => (serves.comOf served made.1, made.2)) <$>
    liftComp ((fun tree : DigestTree (Digest width) _ => (tree.digest, tree)) <$>
      buildTree (depthAt layout label) (serves.leaves served payload.val)) (Family width))).run = _
  rw [simulateQ_map, simulateQ_liftComp_restrict, simulateQ_map]
  rfl

/-- **The prover opens the rules of the commitment**: at every answers of the hashes, the check
passes at its openings. -/
theorem opens :
    Opening.Opens (sentRules I (groundsOf_only I uses) (serves.rules alone))
      (serves.prover alone) := by
  intro answers items issued
  refine (serves.separate alone answers items).mpr fun occurrence member => ?_
  obtain ⟨label, payload, place, rfl⟩ := issued occurrence member
  let served : Served uses use := ⟨label, alone.served payload.property⟩
  refine (serves.valid_iff alone answers served _ place _ _).mpr ?_
  have made := serves.committed_built alone answers label payload
  let tree := serves.built (treeAnswers answers) served payload.val
  let index := (serves.presented uses).position served place
  have inside : index.val < 2 ^ depthAt layout label := index.isLt.trans_le (serves.fits served)
  have path : (tree.siblings index.val).length = depthAt layout label ∧
      (simulateQ (treeAnswers answers) (pathRoot (serves.leaves served payload.val
        ⟨index.val, inside⟩) (tree.siblings index.val) index.val)).run = tree.digest :=
    pathRoot_buildTree (treeAnswers answers) (depthAt layout label)
      (serves.leaves served payload.val) index.val inside
  have leaf : serves.leaves served payload.val ⟨index.val, inside⟩ =
      (serves.encoding uses).put served
        ((serves.presented uses).reply served (I.read label payload.val place)) := by
    refine (dite_eq_left_of_eq_true (eq_true index.isLt)).trans (congrArg _ ?_)
    have reads := (serves.presented uses).reads served (serves.vector served payload.val) place
    rw [show (serves.presented uses).back served (serves.vector served payload.val) = payload.val
      from cast_back _ _ _] at reads
    exact reads.symm
  change (simulateQ (treeAnswers answers) (pathRoot
    ((serves.encoding uses).put served
      ((serves.presented uses).reply served (I.read label payload.val place)))
    ((serves.presented uses).evidence served
      (serves.evidenceOf served ((simulateQ answers
        ((serves.prover alone).commit label payload)).run.2.siblings index.val)))
    index.val)).run =
      (serves.presented uses).com served
        (simulateQ answers ((serves.prover alone).commit label payload)).run.1
  rw [made]
  change (simulateQ (treeAnswers answers) (pathRoot _
    ((serves.presented uses).evidence served
      (serves.evidenceOf served (tree.siblings index.val))) index.val)).run =
        (serves.presented uses).com served (serves.comOf served tree.digest)
  rw [serves.com_comOf, serves.evidence_evidenceOf served path.1, ← leaf]
  exact path.2

end Serves

end QuodLibrary.HashTree
