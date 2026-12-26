module

public import QuodLibrary.HashTree.Committing
public import QuodLibrary.HashTree.Law

/-!
# The two programs of the tree are the theory's prover, at every label

One use of the tree among the uses, and no other use. A tree moved along an equation of the types
of its digests has its root, its rows and its siblings moved (`treeAlong`), and the tree built under
answers moved is the tree moved (`buildTree_along`).

The use has two programs (`programs`): the commit under the tree's hashes, which keeps its rows, and
the siblings of a position read off the rows. The code of the use runs them (`shares`), so they are
the programs that the code gives. At fixed functions whose answers are the theory's, the two
programs are the theory's prover of the tree, with the tree kept as its rows (`keptAs`, `commits`).

SKELETON: real.
-/

@[expose] public section

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment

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

/-- **The meaning of the tree's present at complete rows is the siblings read off the rows**, at a
kind that the tree serves, sizes in scope and an index below the length. -/
theorem presentAt {v : Vocabulary} {I : Interpretation v} {hashes : Key} {width : Nat}
    {types : List TypeDecl} {kind : KindDecl} {s : Layout} {ns : List Nat} (scope : Scoped s ns)
    (shaped : shape? kind = some s) (holds : v.holds (space hashes width types) = true)
    (counted : ns.length = kind.statics.naturals) (profile : Nat) (payload : Value I)
    (rows : List (List (D I width))) (complete : Complete (s.depth.eval ns []) rows) (index : Nat)
    (inside : index < s.length.eval ns []) :
    meaning I (code hashes profile width types kind s).present ns
      [.tuple [], payload, writtenRows I rows, .nat index] =
      pure (sequence I (select (fallback I width) rows index)) := by
  dsimp only [code]
  rw [interpret holds counted _ rfl]
  exact presentBody scope shaped (fallback I width) payload rows complete index inside

variable {v : Vocabulary} {I : Interpretation v} {uses : List Use} {use : Use} {key : Key}
  {profile width : Nat} {types : List TypeDecl} {layout : HashTree.Layout}

namespace Serves

variable (serves : Serves I use key profile width types layout) (alone : Alone uses use)
  (holds : v.holds (space key width types) = true)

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

/-- A digest of the carrier as a commitment at a served label. -/
def comAt (label : Served uses use) (digest : D I width) : ComOf I (groundsOf uses) label.val :=
  cast (congrArg (El I.carrier) (serves.com_type label)).symm digest

/-- Rows as what the code keeps at a served label. -/
def keptAt (label : Served uses use) (rows : Rows I width (depthAt layout label.val)) :
    KeptOf I (groundsOf uses) label.val :=
  cast (congrArg (El I.carrier) (serves.kept_type label)).symm rows

/-- What the code keeps at a served label, as rows. -/
def rowsAt (label : Served uses use) (kept : KeptOf I (groundsOf uses) label.val) :
    Rows I width (depthAt layout label.val) :=
  cast (congrArg (El I.carrier) (serves.kept_type label)) kept

/-- Digests of the carrier, the leaf's first, as the evidence of the code at a served label. -/
def evidenceAt (label : Served uses use) (siblings : List (D I width)) :
    EvidenceOf I (groundsOf uses) label.val :=
  cast (congrArg (El I.carrier) (serves.evidence_type label)).symm (siblingsAt siblings)

/-! ## The two programs of the use -/

include alone in
/-- **The two programs of the use**: the commit under the tree's hashes, with its rows kept, and the
siblings of a position read off the rows. -/
noncomputable def programs : Programs I (groundsOf uses) where
  commit label payload :=
    let served : Served uses use := ⟨label, alone.served payload.property⟩
    (fun made => (serves.comAt served made.1, serves.keptAt served (keptRows made.2))) <$>
      commitPath (installed holds) profile layout label.naturals
        (serves.items served payload.val)
  present label payload kept place :=
    let served : Served uses use := ⟨label, alone.served payload.property⟩
    pure (serves.evidenceAt served (select (fallback I width)
      (listed (serves.rowsAt served kept)) ((serves.presented uses).position served place).val))

/-- **The code of the use runs the two programs**, at any values of the setups, where the keys of
the kinds are apart and the sizes of every served label are in scope. -/
theorem shares (setups : SetupsOf I uses) (apart : (uses.map (·.kind.key)).Nodup)
    {setup : Val I.carrier} (inside : (use, setup) ∈ withSetups I setups)
    (scope : ∀ label : Served uses use, Scoped layout label.val.naturals) :
    ∀ entry ∈ withSetups I setups,
      CommitShare I (groundsOf uses) (serves.programs alone holds) entry.1 entry.2 := by
  intro entry member
  have own : ∀ {label : OracleLabel}, (groundsOf uses).serves label = true →
      label.kind = entry.1.kind.key → entry = (use, .tuple []) := by
    intro label served kind
    have mine : label.kind = use.kind.key :=
      (Served.facts ⟨label, alone.served served⟩).1.symm
    have unit := serves.setup_unit setups inside
    subst unit
    exact Option.some.inj ((entryAt?_eq setups apart member kind).symm.trans
      (entryAt?_eq setups apart inside mine))
  constructor
  · intro label payload kind
    obtain rfl := own payload.property kind
    let served : Served uses use := ⟨label, alone.served payload.property⟩
    change meaning I use.code.commit label.naturals
      [.tuple [], encode I.carrier (label.payload v) payload.val] = _
    rw [serves.coded, serves.written_items served payload.val]
    refine (commitMeaning (scope served) serves.shaped holds served.facts.2.2 profile
      (serves.items served payload.val) List.length_ofFn).trans ?_
    refine Eq.trans ?_ (Functor.map_map _ _ _).symm
    rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
    refine after_commit (installed holds) profile serves.shaped label.naturals
      (serves.items served payload.val) List.length_ofFn fun made complete => congrArg pure ?_
    have comIs : encode I.carrier ((groundsOf uses).com label) (serves.comAt served made.1) =
        encode I.carrier (digestType width) made.1 :=
      encode_cast (serves.com_type served).symm made.1
    have keptIs : encode I.carrier ((groundsOf uses).kept label)
        (serves.keptAt served (keptRows made.2)) = writtenRows I made.2 :=
      (encode_cast (serves.kept_type served).symm (keptRows made.2)).trans
        ((written_listed _).symm.trans (congrArg (writtenRows I) (listed_rows complete)))
    change Val.tuple [encode I.carrier (digestType width) made.1, writtenRows I made.2] =
      Val.tuple [encode I.carrier ((groundsOf uses).com label) (serves.comAt served made.1),
        encode I.carrier ((groundsOf uses).kept label) (serves.keptAt served (keptRows made.2))]
    rw [comIs, keptIs]
  · intro label payload kept index kind
    obtain rfl := own payload.property kind
    let served : Served uses use := ⟨label, alone.served payload.property⟩
    let place := (serves.presented uses).position served index
    have keptIs : encode I.carrier ((groundsOf uses).kept label) kept =
        writtenRows I (listed (serves.rowsAt served kept)) :=
      (encode_cast (serves.kept_type served) kept).symm.trans (written_listed _).symm
    have indexIs : encode I.carrier (label.index v) index.val = .nat place.val :=
      (encode_cast (carrier := I.carrier)
        (index_type (serves.found served) serves.shaped served.facts.2.1) index.val).symm
    have long : (select (fallback I width) (listed (serves.rowsAt served kept)) place.val).length =
        depthAt layout label :=
      (select_length _ _ _).trans (listed_complete _).length
    change meaning I use.code.present label.naturals
      [.tuple [], encode I.carrier (label.payload v) payload.val,
        encode I.carrier ((groundsOf uses).kept label) kept,
        encode I.carrier (label.index v) index.val] =
      encode I.carrier ((groundsOf uses).evidence label) <$> pure (serves.evidenceAt served
        (select (fallback I width) (listed (serves.rowsAt served kept)) place.val))
    rw [serves.coded, keptIs, indexIs, map_pure]
    refine (presentAt (scope served) serves.shaped holds served.facts.2.2 profile _ _
      (listed_complete _) place.val place.isLt).trans (congrArg pure ?_)
    exact (written_siblings long).trans (encode_cast (serves.evidence_type served).symm _).symm

/-! ## The programs are the prover -/

include alone in
/-- The tree that the prover keeps, in the type of the code: its rows, at the digests of the
carrier. -/
def keptAs (label : OracleLabel) (served : (groundsOf uses).serves label = true)
    (tree : (serves.prover alone).Kept label) : KeptOf I (groundsOf uses) label :=
  serves.keptAt ⟨label, alone.served served⟩ (keptRows (rowsOf (treeAlong (digestIs I width).symm
    (show DigestTree (Digest width) (depthAt layout label) from tree))))

/-- **The two programs of the use are the prover**, with the tree kept as its rows, at fixed
functions whose answers are the theory's and that give nothing at an operation of the
interaction. -/
theorem commits_programs (answers : QueryImpl (Family width) Id)
    {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}
    (same : TreeAnswers I key width (digestType width) fixed
      (answersAlong (digestIs I width) (treeAnswers answers)))
    (quiet : ∀ operation, Core.isInteraction operation.declaration.key = true →
      fixed operation = none) :
    Commits I (groundsOf uses) (serves.programs alone holds) (serves.prover alone)
      (serves.keptAs alone) fixed answers where
  quiet := quiet
  commit label payload := by
    let served : Served uses use := ⟨label, alone.served payload.property⟩
    have tree : (simulateQ (answersAlong (digestIs I width) (treeAnswers answers))
        (buildTree (depthAt layout label) (leavesOf I profile (serves.items served payload.val)
          (depthAt layout label)))).run =
        treeAlong (digestIs I width).symm
          (serves.built (treeAnswers answers) served payload.val) := by
      rw [serves.leaves_same served payload.val]
      exact buildTree_along _ _ _ _
    have run := fixed_commit same (installed holds) profile serves.shaped label.naturals
      (serves.items served payload.val) List.length_ofFn
    rw [tree] at run
    rw [serves.committed_built alone answers label payload]
    refine (simulateQ_map _ _ _).trans ((congrArg (_ <$> ·) run).trans (congrArg some ?_))
    exact congrArg (fun digest => (serves.comAt served digest, _)) (digest_along _ _)
  present label payload kept index := by
    let served : Served uses use := ⟨label, alone.served payload.property⟩
    let place := (serves.presented uses).position served index
    have inside : place.val < 2 ^ depthAt layout label := place.isLt.trans_le (serves.fits served)
    let tree : DigestTree (Digest width) (depthAt layout label) := kept
    refine congrArg some ?_
    change serves.evidenceAt served (select (fallback I width)
      (listed (serves.rowsAt served (serves.keptAt served (keptRows (rowsOf
        (treeAlong (digestIs I width).symm tree)))))) place.val) =
      serves.evidenceAt served ((tree.siblings place.val).reverse.map
        (cast (digestIs I width).symm))
    rw [show serves.rowsAt served (serves.keptAt served (keptRows (rowsOf
        (treeAlong (digestIs I width).symm tree)))) = keptRows (rowsOf
        (treeAlong (digestIs I width).symm tree)) from cast_back _ _ _,
      listed_rows (complete _), selects (fallback I width) _ place.val inside, siblings_along,
      List.map_reverse]

include holds in
/-- **The programs that the code gives are the prover**, with the tree kept as its rows: at any
values of the setups, keys of the kinds apart, sizes of every served label in scope, and fixed
functions whose answers are the theory's and that give nothing at an operation of the
interaction. -/
theorem commits (setups : SetupsOf I uses) (apart : (uses.map (·.kind.key)).Nodup)
    {setup : Val I.carrier} (inside : (use, setup) ∈ withSetups I setups)
    (scope : ∀ label : Served uses use, Scoped layout label.val.naturals)
    (answers : QueryImpl (Family width) Id)
    {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}
    (same : TreeAnswers I key width (digestType width) fixed
      (answersAlong (digestIs I width) (treeAnswers answers)))
    (quiet : ∀ operation, Core.isInteraction operation.declaration.key = true →
      fixed operation = none) :
    Commits I (groundsOf uses) (programsOf I setups) (serves.prover alone) (serves.keptAs alone)
      fixed answers := by
  rw [programsOf_of_shares setups apart (serves.shares alone holds setups apart inside scope)]
  exact serves.commits_programs alone holds answers same quiet

end Serves

end QuodLibrary.HashTree
