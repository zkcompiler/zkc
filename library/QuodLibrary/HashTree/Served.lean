module

public import QuodLibrary.HashTree.Vector
public import QuodLibrary.HashTree.Law
public import QuodLibrary.Commitment.Sides
public import QuodLibrary.Commitment.Served
public import Demonstrandum.Bridge.Opening.Shares

/-!
# The tree at the labels that a use serves

A use of the tree serves every label of its kind, at each list of naturals of the kind's count
(`QuodLibrary.Commitment.Served`). The theory's tree over these labels (`hash`) has the length and
the depth of the layout at the label's naturals, the items of the kind's answer type for replies,
and their bytes in the format of the profile for leaves. Its rules are presented at the types of
code (`presented`): a commitment is the digest that is said, a position the index, a reply the
answer, the evidence the siblings that are said, turned round, and a vector the payload, each moved
along the equation of its type.

What is asked of the use is `Serves`: its kind is declared with the tree's shape, its code is the
tree's, the two functions of a digest pack and unpack it, and the formats read back. That the
answer has a value and is data at every list of naturals is the check of the vocabulary (`valued`,
`data`), and so is that the sizes of the layout are in scope at the naturals of a served label
(`Serves.scope`).

SKELETON: real.
-/

@[expose] public section

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibrary.Digest (D Packs digestType digest_eval digestIs)

variable {v : Vocabulary} (I : Interpretation v)

/-- **What the tree at the code's types asks of a use**, at the key of its hashes, a profile, the
bytes of a digest, the primitive types of its item and a layout. -/
structure Serves (use : Use) (key : Key) (profile width : Nat) (types : List TypeDecl)
    (layout : Layout) : Prop where
  /-- The kind is declared. -/
  declared : v.kind? use.kind.key = some use.kind
  /-- The kind has the shape of a vector, at the layout. -/
  shaped : shape? use.kind = some layout
  /-- The code is the tree's. -/
  coded : use.code = code key profile width types use.kind layout
  /-- The functions of a digest that is said pack one and unpack it. -/
  packs : Packs I (names key) width
  /-- The formats of the primitive types read back what they write at the profile. -/
  readsBack : I.formats.readsBack profile

variable {I} {uses : List Use} {use : Use} {key : Key} {profile width : Nat}
  {types : List TypeDecl} {layout : Layout}

/-- Two types of sequences are one where their lengths are equal and their items are, place by
place. -/
theorem sequence_congr {first second : Nat} (same : first = second) {left : Fin first → GroundTy}
    {right : Fin second → GroundTy}
    (each : ∀ position : Fin first, left position = right (Fin.cast same position)) :
    GroundTy.sequence first left = GroundTy.sequence second right := by
  subst same
  exact congrArg _ (funext each)

/-- Answers of the tree's hashes at one type of digests, along an equation of types, as answers at
the other. -/
def answersAlong {Leaf A B : Type} (same : A = B) (answers : QueryImpl (TreeHash Leaf B) Id) :
    QueryImpl (TreeHash Leaf A) Id :=
  cast (congrArg (fun T => QueryImpl (TreeHash Leaf T) Id) same.symm) answers

/-- The root of a path at the answers moved along an equation of types is the root at the answers,
of the siblings moved. -/
theorem pathRoot_along {Leaf A B : Type} (same : A = B) (answers : QueryImpl (TreeHash Leaf B) Id)
    (leaf : Leaf) (siblings : List A) (position : Nat) :
    cast same (simulateQ (answersAlong same answers) (pathRoot leaf siblings position)).run =
      (simulateQ answers (pathRoot leaf (siblings.map (cast same)) position)).run := by
  subst same
  rw [show (cast rfl : A → A) = id from rfl, List.map_id]
  rfl

namespace Serves

variable (serves : Serves I use key profile width types layout) (label : Served uses use)
include serves

/-- The kind of a served label is the use's. -/
theorem found : v.kind? label.val.kind = some use.kind := by
  rw [← label.facts.1]
  exact serves.declared

/-- A commitment at a served label is a digest as it is said. -/
theorem com_type : (groundsOf uses).com label.val = .primitive (names key).type := by
  simp only [groundsOf, label.property, serves.coded]
  rfl

/-- The evidence at a served label is a digest as it is said for each level of the tree. -/
theorem evidence_type : (groundsOf uses).evidence label.val =
    .sequence (depthAt layout label.val) fun _ => .primitive (names key).type := by
  simp only [groundsOf, label.property, serves.coded]
  rfl

/-- What is kept at a served label: the digests of each level but the root, the leaves' first, a
level at `after` levels below the last kept one with two to `after + 1` digests. -/
theorem kept_type : (groundsOf uses).kept label.val =
    .sequence (depthAt layout label.val) fun level =>
      .sequence (2 ^ (depthAt layout label.val - level.val - 1 + 1)) fun _ => digestType width := by
  simp only [groundsOf, label.property, serves.coded]
  change (GroundTy.sequence _ _) = _
  congr 1
  funext level
  refine sequence_congr ?_ fun position => digest_eval width _ _ _
  rw [Size.eval_two, Size.eval_add, Size.eval_index, Size.eval_literal]
  rfl

/-- **The sizes of the layout are in scope at a served label**: the check of the vocabulary asks
it of the kind's index, whose bound is the layout's length, and a served label has as many naturals
as the kind. -/
theorem scope : Scoped layout label.val.naturals := by
  have rule := holds_of_firstRefused _ I.checked
    (v.kinds.all fun kind => [kind.payload, kind.index, kind.answer].all
        (v.forms kind.statics.naturals kind.statics.signature.families 0),
      v.refusal (v.kinds.flatMap fun kind =>
        Ty.mentionsAll [kind.payload, kind.index, kind.answer]) "kind")
    (by simp [Vocabulary.formRules])
  have forms := List.all_eq_true.mp rule use.kind (List.mem_of_find?_eq_some serves.declared)
  have index := Vocabulary.wellScoped_of_forms
    (List.all_eq_true.mp forms use.kind.index (by simp))
  rw [(parts serves.shaped).2.1, Ty.wellScoped, ← label.facts.2.2] at index
  exact Scoped.of_length (layout_of_shape serves.shaped) index

/-- The length at a served label is within two to the depth. -/
theorem fits : lengthAt layout label.val ≤ 2 ^ depthAt layout label.val :=
  (Nat.le_add_right _ _).trans_eq (sum serves.shaped label.val.naturals)

omit label in
/-- The answer of the kind has a value at every list of naturals: the check of the vocabulary
asks it of the written type, and the kind has no parameter of types. -/
theorem valued (naturals : List Nat) : (use.kind.answer.eval naturals [] []).hasValue = true := by
  have rule := holds_of_firstRefused _ I.checked
    (v.kinds.all fun kind => kind.answer.inhabited fun position =>
      kind.statics.types[position]?.isSome, .type "answer")
    (by simp [Vocabulary.formRules])
  have answer := List.all_eq_true.mp rule use.kind (List.mem_of_find?_eq_some serves.declared)
  refine hasValue_eval _ naturals [] (fun position has => ?_) _ _ answer
  simp [(parts serves.shaped).2.2.2.2] at has

omit label in
/-- The answer of the kind is data at every list of naturals. -/
theorem data (naturals : List Nat) : (use.kind.answer.eval naturals [] []).isData = true := by
  have kind := Vocabulary.isData_of_check I.checked serves.declared
  simp only [KindDecl.isData, Bool.and_eq_true] at kind
  refine isData_eval _ naturals [] (fun position has => ?_) _ _ kind.2
  simp [(parts serves.shaped).2.2.2.2] at has

/-- The answer at a served label has a value. -/
theorem item_valued : (itemType use.kind label.val).hasValue = true :=
  serves.valued _

variable (I uses) in
/-- The layout of the theory's tree over the served labels. -/
def shape : Opening.Tree.Layout (Served uses use) :=
  ⟨fun label => lengthAt layout label.val, fun label => depthAt layout label.val, serves.fits⟩

/-- The reply of the theory's tree at a served label: an item of the vector. -/
abbrev Reply (use : Use) (label : Served uses use) : Type :=
  El I.carrier (itemType use.kind label.val)

open Classical in
variable (uses) in
/-- An item as the bytes of a leaf, written in its format at the profile; bytes that read as no
item are read as some item. -/
noncomputable def encoding : Opening.Encoding (Reply (I := I) (uses := uses) use) (List UInt8) where
  put label value := writeValue I.formats profile (itemType use.kind label.val) value
  get label bytes :=
    ((readValue I.formats profile (itemType use.kind label.val) bytes).map Prod.fst).getD
      (Classical.choice (nonempty_of_hasValue I _ (serves.item_valued label)))
  roundtrip label value := by
    have read := readValue_writeValue I.formats profile serves.readsBack
      (itemType use.kind label.val) (serves.data _) value []
    rw [List.append_nil] at read
    rw [read]
    rfl

variable (uses) in
/-- The theory's tree over the served labels. -/
noncomputable abbrev hash :=
  Opening.Tree.hash (Digest width) (serves.encoding uses) (serves.shape I uses)

/-- A commitment at a served label, as a digest of the carrier. -/
def root (com : ComOf I (groundsOf uses) label.val) : D I width :=
  serves.packs.hear (cast (congrArg (El I.carrier) (serves.com_type label)) com)

/-- What is said at each level by the evidence at a served label, the leaf's first. -/
def saidAt (proof : EvidenceOf I (groundsOf uses) label.val) :
    Fin (depthAt layout label.val) → I.carrier (names key).type :=
  cast (congrArg (El I.carrier) (serves.evidence_type label)) proof

/-- The evidence at a served label, as a digest of the carrier at each level, the leaf's first. -/
def levels (proof : EvidenceOf I (groundsOf uses) label.val) :
    Fin (depthAt layout label.val) → D I width :=
  fun level => serves.packs.hear (serves.saidAt label proof level)

/-- A commitment at a served label is written as its digest is said. -/
theorem written_com (com : ComOf I (groundsOf uses) label.val) :
    encode I.carrier ((groundsOf uses).com label.val) com =
      serves.packs.written (serves.root label com) :=
  (encode_cast (carrier := I.carrier) (serves.com_type label) com).symm.trans
    (serves.packs.written_hear _).symm

/-- The evidence at a served label is written as its digests are said. -/
theorem written_evidence (proof : EvidenceOf I (groundsOf uses) label.val) :
    encode I.carrier ((groundsOf uses).evidence label.val) proof =
      serves.packs.sequence (List.ofFn (serves.levels label proof)) := by
  refine (encode_cast (carrier := I.carrier) (serves.evidence_type label) proof).symm.trans
    (Eq.trans ?_ (serves.packs.sequence_ofFn _))
  exact congrArg (encode I.carrier (.sequence (depthAt layout label.val) fun _ =>
    .primitive (names key).type)) (funext fun _ => (serves.packs.say_hear _).symm)

omit label in
variable (uses) in
/-- **The rules of the theory's tree at the types of code**, over the served labels: a commitment
is the digest, a position the index, a reply the answer, the evidence the siblings turned round,
and a vector the payload. -/
noncomputable def presented :
    Presentation (L := Served uses use) (C := fun label => ComOf I (groundsOf uses) label.val)
      (E := fun label => EvidenceOf I (groundsOf uses) label.val)
      (serves.hash uses).rules (fun label => I.read label.val) where
  label := id
  com label com := cast (digestIs I width) (serves.root label com)
  position label place := cast (congrArg (El I.carrier)
    (index_type (serves.found label) serves.shaped label.facts.2.1)) place.val
  reply label answer := cast (congrArg (El I.carrier)
    (answer_type (serves.found label) label.facts.2.1)) answer
  evidence label proof :=
    (List.ofFn fun level => cast (digestIs I width) (serves.levels label proof level)).reverse
  back label vector := cast (congrArg (El I.carrier)
    (payload_type (serves.found label) serves.shaped label.facts.2.1).symm) vector
  apart := by
    rintro ⟨first, left⟩ ⟨second, right⟩ same
    obtain ⟨labels, values⟩ := Sigma.mk.inj_iff.mp same
    obtain rfl : first = second := labels
    exact congrArg _ ((cast_inj _).mp (serves.packs.hear_injective
      ((cast_inj _).mp (eq_of_heq values))))
  replies label := fun _ _ same => (cast_inj _).mp same
  reads label vector place := by
    rw [read_item I (serves.found label) serves.shaped label.facts.2.1, cast_back]
    exact congrFun (cast_back _ _ (show El I.carrier (.sequence (lengthAt layout label.val)
      fun _ => itemType use.kind label.val) from vector)) _

omit label in
/-- The setup of the tree's code is the empty tuple. -/
theorem setup_unit (setups : SetupsOf I uses) {setup : Val I.carrier}
    (inside : (use, setup) ∈ withSetups I setups) : setup = .tuple [] :=
  Demonstrandum.Opening.setup_unit setups inside (by rw [serves.coded]; rfl)

/-- **The test that the code gives settles to whether the theory's path recomputes the root**, at
a served label: at the commitment, the position, the answer and the evidence as the presentation
gives them to the theory's tree, and at fixed functions whose answers are the theory's. -/
theorem test_settled (setups : SetupsOf I uses)
    (apart : (uses.map (·.kind.key)).Nodup) {setup : Val I.carrier}
    (inside : (use, setup) ∈ withSetups I setups)
    (holds : v.holds (space key width types) = true)
    {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}
    {answers : QueryImpl (TreeHash (List UInt8) (Digest width)) Id}
    (same : TreeAnswers I key width (digestType width) fixed
      (answersAlong (digestIs I width) answers))
    (com : ComOf I (groundsOf uses) label.val) (place : QueryPosition I label.val)
    (answer : AnswerOf I label.val) (proof : EvidenceOf I (groundsOf uses) label.val) :
    simulateQ (settling I fixed) (testOf I setups ⟨label.val, com, place, answer, proof⟩) =
      pure (decide ((simulateQ answers
        (pathRoot ((serves.encoding uses).put label ((serves.presented uses).reply label answer))
          ((serves.presented uses).evidence label proof)
          ((serves.presented uses).position label place).val)).run =
        (serves.presented uses).com label com)) := by
  have kind : label.val.kind = use.kind.key := label.facts.1.symm
  have unit := serves.setup_unit setups inside
  subst unit
  simp only [testOf, entryAt?_eq setups apart inside kind]
  have placeAt := encode_cast (carrier := I.carrier)
    (index_type (serves.found label) serves.shaped label.facts.2.1) place.val
  have answerAt := encode_cast (carrier := I.carrier)
    (answer_type (serves.found label) label.facts.2.1) answer
  rw [serves.written_com label com, ← placeAt, ← answerAt, serves.written_evidence label proof,
    serves.coded]
  have run := checkMeaning (I := I) (use := key) (types := types) (serves.scope label)
    serves.shaped holds serves.packs
    label.facts.2.2 profile (serves.root label com)
    ((serves.presented uses).position label place).val
    ((serves.presented uses).position label place).isLt
    ((serves.presented uses).reply label answer)
    (List.ofFn (serves.levels label proof)) List.length_ofFn
  have bounded : encode I.carrier (.bounded (lengthAt layout label.val))
      ((serves.presented uses).position label place) =
        .nat ((serves.presented uses).position label place).val := rfl
  change simulateQ _ (meaning I _ _ [_, serves.packs.written (serves.root label com),
    encode I.carrier (.bounded (lengthAt layout label.val))
      ((serves.presented uses).position label place),
    encode I.carrier _ ((serves.presented uses).reply label answer), _] >>= _) = _
  rw [bounded]
  refine (congrArg (fun process => simulateQ (settling I fixed) (process >>= _)) run).trans ?_
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
  have read : ∀ bit : Bool, orEnd (inScope (decode I.carrier .bool (.bool bit))) =
      (pure bit : Process I Bool) := fun _ => rfl
  refine (congrArg (simulateQ (settling I fixed)) ((bind_congr read).trans (bind_pure _))).trans ?_
  refine (checkPath_settled same _ profile _ _ _ _).trans (congrArg pure ?_)
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  refine (@decide_eq_true_iff _ (El.decEq I.carrier I.equal (digestType width) _ _)).trans ?_
  have moved := pathRoot_along (digestIs I width) answers
    ((serves.encoding uses).put label ((serves.presented uses).reply label answer))
    (List.ofFn (serves.levels label proof)).reverse
    ((serves.presented uses).position label place).val
  rw [List.map_reverse, List.map_ofFn] at moved
  exact ⟨fun equal => moved.symm.trans (congrArg (cast (digestIs I width)) equal),
    fun equal => (cast_inj (digestIs I width)).mp (moved.trans equal)⟩

end Serves

end QuodLibrary.HashTree
