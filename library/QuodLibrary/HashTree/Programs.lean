module

public import QuodLibrary.HashTree.Committing
public import QuodLibrary.HashTree.Law

/-!
# The two programs of the tree are the theory's prover, at the labels that a use serves

One use of the tree among the uses of a deployment. A tree moved along an equation of the types
of its digests has its root, its rows and its siblings moved (`treeAlong`), and the tree built under
answers moved is the tree moved (`buildTree_along`).

Where a prover runs the tree's two programs of the use (`QuodLibrary.HashTree.committing`), the use
has two programs at a label that it serves (`Serves.committing`, `presenting`): the commit under
the tree's hashes, which keeps its rows, and the siblings of a position read off the rows. They are
the programs that the code gives there (`programs_commit`, `programs_present`). At fixed functions
whose answers are the theory's, the programs that the code gives are the theory's prover of the
tree at those labels, with the tree kept as its rows (`keptAs`, `honest`, `runs_honest`).

SKELETON: real.
-/

@[expose] public section

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibrary.Digest (D Packs digestType digestIs)

/-! ## A tree along an equation of the types of its digests -/

/-- A tree of digests of one type, along an equation of types, as a tree of the other. -/
def treeAlong {A B : Type} (same : A = B) {depth : Nat} (tree : DigestTree A depth) :
    DigestTree B depth :=
  cast (congrArg (fun T => DigestTree T depth) same) tree

/-- The root of a tree moved is the root, moved. -/
theorem digest_along {A B : Type} (same : A = B) {depth : Nat} (tree : DigestTree A depth) :
    (treeAlong same tree).digest = cast same tree.digest := by
  subst same
  rfl

/-- The siblings of a place in a tree moved are the siblings, moved. -/
theorem siblings_along {A B : Type} (same : A = B) {depth : Nat} (tree : DigestTree A depth)
    (place : Nat) :
    (treeAlong same tree).siblings place = (tree.siblings place).map (cast same) := by
  subst same
  exact (List.map_id _).symm

/-- The tree built under answers moved along an equation of types is the tree built under the
answers, moved back. -/
theorem buildTree_along {Leaf A B : Type} (same : A = B)
    (answers : QueryImpl (TreeHash Leaf B) Id) (depth : Nat) (leaves : Fin (2 ^ depth) → Leaf) :
    (simulateQ (answersAlong same answers) (buildTree depth leaves)).run =
      treeAlong same.symm (simulateQ answers (buildTree depth leaves)).run := by
  subst same
  rfl

/-! ## The present of the tree at rows -/

/-- **The meaning of the tree's present at complete rows is the siblings read off the rows**, as
they are said, at a kind that the tree serves, sizes in scope and an index below the length. -/
theorem presentAt {v : Vocabulary} {I : Interpretation v} {hashes : Key} {width : Nat}
    {types : List TypeDecl} {kind : KindDecl} {s : Layout} {ns : List Nat}
    (packs : Packs I (names hashes) width) (scope : Scoped s ns)
    (shaped : shape? kind = some s) (holds : v.holds (space hashes width types) = true)
    (counted : ns.length = kind.statics.naturals) (profile : Nat) (payload : Value I)
    (rows : List (List (D I width))) (complete : Complete (s.depth.eval ns []) rows) (index : Nat)
    (inside : index < s.length.eval ns []) :
    meaning I (committing hashes profile width types kind s).present ns
      [.tuple [], payload, writtenRows I rows, .nat index] =
      pure (packs.sequence (select (fallback I width) rows index)) := by
  dsimp only [committing]
  rw [interpret holds counted _ rfl]
  exact presentBody packs scope shaped (fallback I width) payload rows complete index inside

variable {v : Vocabulary} {I : Interpretation v} {uses : List Use} {use : Use} {key : Key}
  {profile width : Nat} {types : List TypeDecl} {layout : HashTree.Layout}

namespace Serves

variable (serves : Serves I use key profile width types layout)
  (holds : v.holds (space key width types) = true) {runs : Use → CommittingCode}
  (ran : runs use = HashTree.committing key profile width types use.kind layout)

/-! ## The values of the code at a served label -/

/-- The items of a payload at a served label, as a list. -/
def items (label : Served uses use) (payload : PayloadOf I label.val) :
    List (El I.carrier (itemType use.kind label.val)) :=
  List.ofFn (show Fin (lengthAt layout label.val) → El I.carrier (itemType use.kind label.val) from
    serves.vector label payload)

/-- A payload at a served label is written as the list of its items is. -/
theorem written_items (label : Served uses use) (payload : PayloadOf I label.val) :
    encode I.carrier (label.val.payload v) payload = sequence I (serves.items label payload) := by
  refine (encode_cast (carrier := I.carrier)
    (payload_type (serves.found label) serves.shaped label.facts.2.1) payload).symm.trans ?_
  simp only [sequence, items, encode, ← List.toArray_ofFn]
  refine Eq.trans ?_ (congrArg (fun items : List (Val I.carrier) => Val.sequence items.toArray)
    (List.map_ofFn (f := show Fin (lengthAt layout label.val) →
      El I.carrier (itemType use.kind label.val) from serves.vector label payload)
      (g := encode I.carrier (itemType use.kind label.val))).symm)
  rfl

/-- The leaves that the commit hashes are those of the theory's tree of the payload. -/
theorem leaves_same (label : Served uses use) (payload : PayloadOf I label.val) :
    leavesOf I profile (serves.items label payload) (depthAt layout label.val) =
      serves.leaves label payload := by
  funext place
  unfold leavesOf
  by_cases inside : place.val < lengthAt layout label.val
  · rw [show (serves.items label payload)[place.val]? =
        some (serves.vector label payload ⟨place.val, inside⟩) from
      List.getElem?_ofFn.trans (dite_eq_left_of_eq_true (eq_true inside))]
    exact (show serves.leaves label payload place = (serves.encoding uses).put label
      (serves.vector label payload ⟨place.val, inside⟩) from
        dite_eq_left_of_eq_true (eq_true inside)).symm
  · rw [show (serves.items label payload)[place.val]? = none from
      List.getElem?_eq_none (by rw [items, List.length_ofFn]; omega)]
    exact (show serves.leaves label payload place = [] from
      dite_eq_right_of_eq_false (eq_false inside)).symm

include ran in
/-- What is kept at a served label: the digests of each level but the root, the leaves' first, a
level at `after` levels below the last kept one with two to `after + 1` digests. -/
theorem kept_type (label : Served uses use) : keptOf uses runs label.val =
    .sequence (depthAt layout label.val) fun level =>
      .sequence (2 ^ (depthAt layout label.val - level.val - 1 + 1)) fun _ => digestType width := by
  simp only [keptOf, label.property, ran]
  change (GroundTy.sequence _ _) = _
  congr 1
  funext level
  refine sequence_congr ?_ fun position => QuodLibrary.Digest.digest_eval width _ _ _
  rw [Size.eval_two, Size.eval_add, Size.eval_index, Size.eval_literal]
  rfl

/-- A digest of the carrier as a commitment at a served label. -/
def comAt (label : Served uses use) (digest : D I width) : ComOf I (groundsOf uses) label.val :=
  cast (congrArg (El I.carrier) (serves.com_type label)).symm (serves.packs.say digest)

/-- Rows as what the code keeps at a served label. -/
def keptAt (label : Served uses use) (rows : Rows I width (depthAt layout label.val)) :
    KeptOf I (keptOf uses runs) label.val :=
  cast (congrArg (El I.carrier) (kept_type ran label)).symm rows

/-- What the code keeps at a served label, as rows. -/
def rowsAt (label : Served uses use) (kept : KeptOf I (keptOf uses runs) label.val) :
    Rows I width (depthAt layout label.val) :=
  cast (congrArg (El I.carrier) (kept_type ran label)) kept

/-- Digests of the carrier, the leaf's first, as the evidence of the code at a served label. -/
def evidenceAt (label : Served uses use) (siblings : List (D I width)) :
    EvidenceOf I (groundsOf uses) label.val :=
  cast (congrArg (El I.carrier) (serves.evidence_type label)).symm
    (siblingsAt serves.packs siblings)

/-! ## The two programs of the use -/

/-- **The commit of the use at a served label**: under the tree's hashes, with its rows kept. -/
noncomputable def committing (label : Served uses use) (payload : PayloadOf I label.val) :
    Process I (ComOf I (groundsOf uses) label.val × KeptOf I (keptOf uses runs) label.val) :=
  (fun made => (serves.comAt label made.1, keptAt ran label (keptRows made.2))) <$>
    commitPath (installed holds) profile layout label.val.naturals (serves.items label payload)

/-- **The present of the use at a served label**: the siblings of a position, read off the rows
that are kept. -/
noncomputable def presenting (label : Served uses use)
    (kept : KeptOf I (keptOf uses runs) label.val) (place : QueryPosition I label.val) :
    Process I (EvidenceOf I (groundsOf uses) label.val) :=
  pure (serves.evidenceAt label (select (fallback I width)
    (listed (rowsAt ran label kept)) ((serves.presented uses).position label place).val))

/-- **The commit that the code gives at a served label is the use's**, at any values of the
setups, where the keys of the kinds are apart. -/
theorem programs_commit (setups : SetupsOf I uses) (apart : (uses.map (·.kind.key)).Nodup)
    {setup : Val I.carrier} (inside : (use, setup) ∈ withSetups I setups)
    (label : Served uses use) (payload : SentOf I (groundsOf uses) label.val) :
    (programsOf I setups runs).commit label.val payload =
      serves.committing holds ran label payload.val := by
  have unit := serves.setup_unit setups inside
  subst unit
  refine programsOf_commit setups runs apart inside payload label.facts.1.symm ?_
  change meaning I (runs use).commit label.val.naturals
    [.tuple [], encode I.carrier (label.val.payload v) payload.val] = _
  rw [ran, serves.written_items label payload.val]
  refine (commitMeaning (serves.scope label) serves.shaped holds serves.packs label.facts.2.2
    profile (serves.items label payload.val) List.length_ofFn).trans ?_
  refine Eq.trans ?_ (Functor.map_map _ _ _).symm
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  refine after_commit (installed holds) profile serves.shaped label.val.naturals
    (serves.items label payload.val) List.length_ofFn fun made complete => congrArg pure ?_
  have comIs : encode I.carrier ((groundsOf uses).com label.val) (serves.comAt label made.1) =
      serves.packs.written made.1 :=
    encode_cast (serves.com_type label).symm (serves.packs.say made.1)
  have keptIs : encode I.carrier (keptOf uses runs label.val)
      (keptAt ran label (keptRows made.2)) = writtenRows I made.2 :=
    (encode_cast (kept_type ran label).symm (keptRows made.2)).trans
      ((written_listed _).symm.trans (congrArg (writtenRows I) (listed_rows complete)))
  change Val.tuple [serves.packs.written made.1, writtenRows I made.2] =
    Val.tuple [encode I.carrier ((groundsOf uses).com label.val) (serves.comAt label made.1),
      encode I.carrier (keptOf uses runs label.val)
        (keptAt ran label (keptRows made.2))]
  rw [comIs, keptIs]

include holds in
/-- **The present that the code gives at a served label is the use's**, at any values of the
setups, where the keys of the kinds are apart. -/
theorem programs_present (setups : SetupsOf I uses) (apart : (uses.map (·.kind.key)).Nodup)
    {setup : Val I.carrier} (inside : (use, setup) ∈ withSetups I setups)
    (label : Served uses use) (payload : SentOf I (groundsOf uses) label.val)
    (kept : KeptOf I (keptOf uses runs) label.val) (index : QueryPosition I label.val) :
    (programsOf I setups runs).present label.val payload kept index =
      serves.presenting ran label kept index := by
  have unit := serves.setup_unit setups inside
  subst unit
  refine programsOf_present setups runs apart inside payload kept index label.facts.1.symm ?_
  let place := (serves.presented uses).position label index
  have keptIs : encode I.carrier (keptOf uses runs label.val) kept =
      writtenRows I (listed (rowsAt ran label kept)) :=
    (encode_cast (kept_type ran label) kept).symm.trans (written_listed _).symm
  have indexIs : encode I.carrier (label.val.index v) index.val = .nat place.val :=
    (encode_cast (carrier := I.carrier)
      (index_type (serves.found label) serves.shaped label.facts.2.1) index.val).symm
  have long : (select (fallback I width) (listed (rowsAt ran label kept)) place.val).length =
      depthAt layout label.val :=
    (select_length _ _ _).trans (listed_complete _).length
  change meaning I (runs use).present label.val.naturals
    [.tuple [], encode I.carrier (label.val.payload v) payload.val,
      encode I.carrier (keptOf uses runs label.val) kept,
      encode I.carrier (label.val.index v) index.val] =
    encode I.carrier ((groundsOf uses).evidence label.val) <$> pure (serves.evidenceAt label
      (select (fallback I width) (listed (rowsAt ran label kept)) place.val))
  rw [ran, keptIs, indexIs, map_pure]
  refine (presentAt serves.packs (serves.scope label) serves.shaped holds label.facts.2.2 profile _
    _ (listed_complete _) place.val place.isLt).trans (congrArg pure ?_)
  exact (written_siblings serves.packs long).symm.trans
    (encode_cast (serves.evidence_type label).symm _).symm

/-! ## The programs are the prover -/

/-- The tree that the prover keeps, in the type of the code: its rows, at the digests of the
carrier. -/
def keptAs (label : Served uses use) (_served : (groundsOf uses).serves label.val = true)
    (tree : (serves.prover uses).Kept label) : KeptOf I (keptOf uses runs) label.val :=
  keptAt ran label (keptRows (rowsOf (treeAlong (digestIs I width).symm
    (show DigestTree (Digest width) (depthAt layout label.val) from tree))))

variable (uses) in
/-- **The honest prover of the use's side**: the theory's prover of the tree, with the tree kept
as its rows. -/
noncomputable def honest (counted : Key) :
    (serves.side uses counted).Honest (keptOf uses runs) where
  prover := serves.prover uses
  keptAs := serves.keptAs ran
  honest := serves.prover_honest counted

include holds in
/-- **The programs that the code gives run the prover at the labels that the use serves**, with
the tree kept as its rows: at any values of the setups, keys of the kinds apart, and fixed
functions whose answers are the theory's. -/
theorem runs_honest (counted : Key) (setups : SetupsOf I uses)
    (apart : (uses.map (·.kind.key)).Nodup) {setup : Val I.carrier}
    (inside : (use, setup) ∈ withSetups I setups)
    (answers : QueryImpl (TreeHash (List UInt8) (Digest width)) Id)
    {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}
    (same : TreeAnswers I key width (digestType width) fixed
      (answersAlong (digestIs I width) answers)) :
    (serves.honest uses ran counted).Runs (programsOf I setups runs) fixed answers where
  commit label payload := by
    rw [serves.programs_commit holds ran setups apart inside label payload]
    have tree : (simulateQ (answersAlong (digestIs I width) answers)
        (buildTree (depthAt layout label.val) (leavesOf I profile (serves.items label payload.val)
          (depthAt layout label.val)))).run =
        treeAlong (digestIs I width).symm (serves.built answers label payload.val) := by
      rw [serves.leaves_same label payload.val]
      exact buildTree_along _ _ _ _
    have run := fixed_commit same (installed holds) profile serves.shaped label.val.naturals
      (serves.items label payload.val) List.length_ofFn
    rw [tree] at run
    change _ = some ((simulateQ answers ((serves.prover uses).commit label payload)).run.1,
      serves.keptAs ran label payload.property
        (simulateQ answers ((serves.prover uses).commit label payload)).run.2)
    rw [serves.committed_built answers label payload]
    refine (simulateQ_map _ _ _).trans ((congrArg (_ <$> ·) run).trans (congrArg some ?_))
    exact congrArg (fun digest => (serves.comAt label digest, _)) (digest_along _ _)
  present label payload kept index := by
    rw [serves.programs_present holds ran setups apart inside label payload]
    let place := (serves.presented uses).position label index
    have inside : place.val < 2 ^ depthAt layout label.val :=
      place.isLt.trans_le (serves.fits label)
    let tree : DigestTree (Digest width) (depthAt layout label.val) := kept
    refine congrArg some ?_
    change serves.evidenceAt label (select (fallback I width)
      (listed (rowsAt ran label (keptAt ran label (keptRows (rowsOf
        (treeAlong (digestIs I width).symm tree)))))) place.val) =
      serves.evidenceAt label ((tree.siblings place.val).reverse.map
        (cast (digestIs I width).symm))
    rw [show rowsAt ran label (keptAt ran label (keptRows (rowsOf
        (treeAlong (digestIs I width).symm tree)))) = keptRows (rowsOf
        (treeAlong (digestIs I width).symm tree)) from cast_back _ _ _,
      listed_rows (complete _), selects (fallback I width) _ place.val inside, siblings_along,
      List.map_reverse]

end Serves

end QuodLibrary.HashTree
