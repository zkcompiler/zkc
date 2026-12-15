module

public import Demonstrandum.Theory.Provider.TreeServing
public import Demonstrandum.Semantics.Spec.Kind
public import Demonstrandum.Semantics.Value
public import Mathlib.Data.Nat.Log
import Demonstrandum.Semantics.Kind
import Demonstrandum.Semantics.Checked.HandleValues

/-!
# The serving of a kind of oracle message whose payload is a vector

The provider of a binary hash tree serves the labels of a kind whose payload is a vector of
items of the kind's answer type and whose read is the item at a position, the core function
`sequence.item` (`OracleLabel.readsItems`), as a codeword is (`vectorServing`). The type of an
item is read from the label: it is the label's answer type, so the labels of one kind at two
types of item are served by one tree provider, each at its own type. A leaf holds an item of
every ground type through a form of leaves (`LeafFormat`); the universal values are one
(`LeafFormat.universal`).

At a served label, the depth of the tree is the least depth whose tree holds the length of the
sequence, with no cap; a query reads the leaf at the natural that its position is; a leaf is
read back at the label's answer type. A vector of leaves is the payload of its items at the
answer type, and a payload is the vector of the items that the kind reads at each position. The
kind's own read is what makes both laws of a serving hold (`OracleLabel.readsItems_read`): the
meaning of `sequence.item` on the universal forms of the payload and of the position.

The leaf at a position past the vector is the leaf of the item at the vector's last position,
which the payload gives, so the leaves of a payload are what code can compute from it; a vector
of length nothing has no item, and some answer stands in for its one leaf (`someAnswer`). A leaf
that holds no item of the answer type is read as some answer: no payload gives such a leaf. A
label that is not admitted, of a kind that the vocabulary does not declare or of another read
or shape, is not served: no tree is committed there, and a label whose payloads are none needs
no payload of a tree.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-! ## Leaves that hold items of every type -/

variable (I) in
/-- **A form of leaves that holds an item of every ground type**: the leaf of an item, and the
item of a leaf at a type, where it holds one. -/
structure LeafFormat (Leaf : Type) where
  write : (type : GroundTy) → El I.carrier type → Leaf
  read : (type : GroundTy) → Leaf → Option (El I.carrier type)
  read_write : ∀ type item, read type (write type item) = some item

variable (I) in
/-- The universal values as leaves. -/
def LeafFormat.universal : LeafFormat I (Val I.carrier) where
  write := encode I.carrier
  read := decode I.carrier
  read_write := decode_encode I.carrier

/-! ## The answers of a label -/

/-- The answer of an admitted query has a value: the query of its kind is admitted at the
label, so its reply type has one. -/
theorem answer_hasValue {label : OracleLabel} (admitted : label.admitted vocabulary = true) :
    (label.answer vocabulary).hasValue = true := by
  unfold OracleLabel.admitted at admitted
  unfold OracleLabel.answer typeAt
  cases found : vocabulary.kind? label.kind with
  | none => rw [found] at admitted; cases admitted
  | some kind =>
    rw [found] at admitted
    exact (readable_of_admits admitted).has

/-- Some answer at an admitted label. -/
noncomputable def someAnswer {label : OracleLabel} (admitted : label.admitted vocabulary = true) :
    AnswerOf I label :=
  Classical.choice (nonempty_of_hasValue I _ (answer_hasValue admitted))

/-! ## The kinds that read an item of a sequence -/

/-- The length of a type where it is a sequence, and zero at another type. -/
def sequenceLength : GroundTy → Nat
  | .sequence length _ => length
  | _ => 0

/-- Whether a label's kind reads an item of a vector: the label is admitted, the read of its
kind is the core function `sequence.item`, and its payload is a sequence of items of its
answer type. -/
def OracleLabel.readsItems (vocabulary : Vocabulary) (label : OracleLabel) : Bool :=
  label.admitted vocabulary &&
    (vocabulary.kind? label.kind).any (fun kind => kind.read == Core.sequenceItem.key) &&
    match label.payload vocabulary with
    | .sequence length item =>
      everyPosition length fun position => item position == label.answer vocabulary
    | _ => false

/-- The core function `sequence.item` on universal values gives the item of a sequence at a
natural. -/
theorem apply_sequenceItem (statics : Statics) (first second result : Val I.carrier)
    (applied : I.apply Core.sequenceItem.key statics [first, second] = .ok result) :
    ∃ items position, first = .sequence items ∧ second = .nat position ∧
      items[position]? = some result := by
  have typed : I.typed? Core.sequenceItem.key = some ⟨Core.sequenceItem, sequenceItem I.carrier⟩ :=
    rfl
  unfold Interpretation.apply at applied
  rw [typed] at applied
  dsimp only at applied
  unfold FunctionMeaning.call at applied
  split at applied
  · rename_i fits
    dsimp only at applied
    generalize statics.declared Core.sequenceItem.statics fits = inputs at applied
    cases decoded : decodeAll I.carrier _ [first, second] with
    | none => rw [decoded] at applied; cases applied
    | some arguments =>
      rw [decoded] at applied
      have back := Provenance.reencodeAll _ _ _ decoded
      obtain ⟨items, index, ⟨⟩⟩ := arguments
      simp only [inScope, Except.bind, FunctionMeaning.finish, sequenceItem, FunctionMeaning.total,
        inDomain, Except.map, Except.ok.injEq] at applied
      simp only [Core.sequenceItem, Ty.evalAll, Ty.eval, encodeAll, List.cons.injEq] at back
      obtain ⟨hfirst, hsecond, -⟩ := back
      refine ⟨_, index.val, hfirst.symm, hsecond.symm, ?_⟩
      subst applied
      simp only [Array.getElem?_ofFn]
      split
      · rfl
      · exact absurd index.isLt ‹_›
  · cases applied

/-- A value of a sequence type is a sequence of as many items as its length. -/
theorem size_of_encode : (type : GroundTy) → (value : El I.carrier type) →
    (items : Array (Val I.carrier)) → encode I.carrier type value = .sequence items →
      items.size = sequenceLength type
  | .bool, _, _, encoded => by cases encoded
  | .nat, _, _, encoded => by cases encoded
  | .bounded _, _, _, encoded => by cases encoded
  | .bytes, _, _, encoded => by cases encoded
  | .primitive _, _, _, encoded => by cases encoded
  | .sequence _ _, _, _, encoded => by
    simp only [encode, Val.sequence.injEq] at encoded
    subst encoded
    simp [sequenceLength]
  | .tuple _, _, _, encoded => by cases encoded
  | .variant _, _, _, encoded => by cases encoded
  | .handle _ _ _, _, _, encoded => by cases encoded

/-- A sequence of the universal forms of items of one type reads at a sequence type of that
item type. -/
theorem decode_items_isSome {type answer : GroundTy}
    (shape : ∃ item, type = .sequence (sequenceLength type) item ∧
      ∀ position, item position = answer)
    (value : Fin (sequenceLength type) → El I.carrier answer) :
    (decode I.carrier type
      (.sequence (Array.ofFn fun position => encode I.carrier answer (value position)))).isSome =
      true := by
  obtain ⟨item, shape, same⟩ := shape
  cases type with
  | sequence length item' =>
    cases shape
    change (if size : (Array.ofFn fun position => encode I.carrier answer (value position)).size =
        length then collect length (fun position => decode I.carrier (item' position)
          ((Array.ofFn fun position => encode I.carrier answer (value position))[position.val]'(by
            omega))) else none).isSome = true
    split
    · rw [collect_isSome]
      intro position
      simp only [Array.getElem_ofFn]
      rw [same position, decode_encode]
      rfl
    · rename_i size
      exact absurd (Array.size_ofFn ..) size
  | bool | nat | bounded _ | bytes | primitive _ | tuple _ | variant _ | handle _ _ _ =>
    exact GroundTy.noConfusion shape

/-- Two values of a type with one universal form are one. -/
theorem encode_injective (type : GroundTy) {first second : El I.carrier type}
    (same : encode I.carrier type first = encode I.carrier type second) : first = second :=
  Option.some.inj ((decode_encode I.carrier type first).symm.trans
    (same ▸ decode_encode I.carrier type second))

section ReadsItems

variable {label : OracleLabel} (shaped : label.readsItems vocabulary = true)
include shaped

/-- A label whose kind reads items is admitted. -/
theorem OracleLabel.readsItems_admitted : label.admitted vocabulary = true := by
  unfold OracleLabel.readsItems at shaped
  simp only [Bool.and_eq_true] at shaped
  exact shaped.1.1

/-- The payload of a label whose kind reads items is a sequence of items of its answer type. -/
theorem OracleLabel.readsItems_payload : ∃ item,
    label.payload vocabulary = .sequence (sequenceLength (label.payload vocabulary)) item ∧
      ∀ position, item position = label.answer vocabulary := by
  unfold OracleLabel.readsItems at shaped
  simp only [Bool.and_eq_true] at shaped
  obtain ⟨-, shape⟩ := shaped
  revert shape
  cases label.payload vocabulary with
  | sequence length item =>
    intro shape
    exact ⟨item, rfl, fun position => beq_iff_eq.mp (everyPosition_eq_true.mp shape position)⟩
  | _ => intro shape; cases shape

/-- **The read of a kind that reads items.** At a label whose kind reads items, a payload is a
sequence of items, a position is a natural, and the read is the item there. -/
theorem OracleLabel.readsItems_read (payload : PayloadOf I label)
    (position : QueryPosition I label) :
    ∃ items index, encode I.carrier _ payload = .sequence items ∧
      encode I.carrier _ position.val = .nat index ∧
      items[index]? = some (encode I.carrier _ (I.read label payload position)) := by
  unfold OracleLabel.readsItems at shaped
  simp only [Bool.and_eq_true] at shaped
  obtain ⟨⟨-, reads⟩, -⟩ := shaped
  cases found : vocabulary.kind? label.kind with
  | none => rw [found] at reads; cases reads
  | some kind =>
    rw [found] at reads
    have key : kind.read = Core.sequenceItem.key := beq_iff_eq.mp reads
    have applied := I.apply_label label kind found payload position
    rw [key] at applied
    exact apply_sequenceItem _ _ _ _ applied

/-- The natural of a position at a label whose kind reads items is below the length of its
sequence. -/
theorem OracleLabel.readsItems_index (payload : PayloadOf I label)
    (position : QueryPosition I label) {index : Nat}
    (natural : encode I.carrier _ position.val = .nat index) :
    index < sequenceLength (label.payload vocabulary) := by
  obtain ⟨items, other, sequence, natural', found⟩ := label.readsItems_read shaped payload position
  rw [natural, Val.nat.injEq] at natural'
  subst natural'
  rw [← size_of_encode _ payload items sequence]
  exact (Array.getElem?_eq_some_iff.mp found).1

/-- The payload whose item at each position of the sequence is a given answer. -/
noncomputable def OracleLabel.itemPayload (value : Fin (sequenceLength (label.payload vocabulary)) →
    AnswerOf I label) : PayloadOf I label :=
  (decode I.carrier (label.payload vocabulary)
    (.sequence (Array.ofFn fun position => encode I.carrier _ (value position)))).get
    (decode_items_isSome (label.readsItems_payload shaped) value)

/-- The universal form of the payload of given items is the sequence of their forms. -/
theorem OracleLabel.encode_itemPayload
    (value : Fin (sequenceLength (label.payload vocabulary)) → AnswerOf I label) :
    encode I.carrier _ (label.itemPayload shaped value) =
      .sequence (Array.ofFn fun position => encode I.carrier _ (value position)) :=
  Provenance.reencode _ _ _ (Option.some_get _).symm

end ReadsItems

/-! ## The serving -/

variable {Leaf : Type}

/-- The labels of a kind whose kind reads items. -/
def servesItems (vocabulary : Vocabulary) (kind : Key) (label : OracleLabel) : Bool :=
  label.kind == kind && label.readsItems vocabulary

/-- A served label's kind reads items. -/
theorem readsItems_of_servesItems {kind : Key} {label : OracleLabel}
    (served : servesItems vocabulary kind label = true) : label.readsItems vocabulary = true := by
  unfold servesItems at served
  simp only [Bool.and_eq_true] at served
  exact served.2

/-- The depth of the tree of a label: the least depth whose tree holds the length of the
label's sequence. -/
def vectorDepth (vocabulary : Vocabulary) (label : OracleLabel) : Nat :=
  Nat.clog 2 (sequenceLength (label.payload vocabulary))

/-- The tree of a label holds as many leaves as its sequence. -/
theorem sequenceLength_le (label : OracleLabel) :
    sequenceLength (label.payload vocabulary) ≤ 2 ^ vectorDepth vocabulary label :=
  Nat.le_pow_clog Nat.one_lt_two _

variable (I) in
/-- The position of the vector that a position of a label reads: the natural that the position
is, and zero past the vector. -/
def vectorIndex (label : OracleLabel) (position : QueryPosition I label) :
    Fin (2 ^ vectorDepth vocabulary label) :=
  match encode I.carrier _ position.val with
  | .nat value =>
    if inside : value < 2 ^ vectorDepth vocabulary label then ⟨value, inside⟩
    else ⟨0, Nat.two_pow_pos _⟩
  | _ => ⟨0, Nat.two_pow_pos _⟩

/-- The position of the vector that a position reads is the natural that it is, where it is
one below the length of the sequence. -/
theorem vectorIndex_of_nat {label : OracleLabel} (position : QueryPosition I label) {index : Nat}
    (natural : encode I.carrier _ position.val = .nat index)
    (below : index < sequenceLength (label.payload vocabulary)) :
    (vectorIndex I label position).val = index := by
  unfold vectorIndex
  split
  · rename_i value same
    rw [natural, Val.nat.injEq] at same
    subst same
    simp only [Nat.lt_of_lt_of_le below (sequenceLength_le label), dite_true]
  · rename_i other
    exact absurd natural (other index)

variable (I) in
/-- **The serving of a kind whose payload is a vector**, over leaves that hold items of every
type: the labels of the kind whose kind reads items; the depth of a label is that of its
length; a query reads the leaf at the natural that its position is, read back at the label's
answer type; the payload of a vector is the sequence of the items its leaves hold at that type;
and the vector of a payload holds at each position the item that the kind reads there, and past
the length the item at the last position. -/
noncomputable def vectorServing (format : LeafFormat I Leaf) (kind : Key) :
    TreeServing OracleLabel (QueryPosition I) (AnswerOf I) (PayloadOf I) I.read Leaf where
  serves := servesItems vocabulary kind
  layout :=
    { depth := fun label => vectorDepth vocabulary label.1
      index := fun label position => vectorIndex I label.1 position
      reply := fun label position leaf =>
        (format.read (label.1.answer vocabulary) leaf).getD (someAnswer position.property) }
  payload := fun label leaves =>
    label.1.itemPayload (readsItems_of_servesItems label.2) fun position =>
      (format.read (label.1.answer vocabulary)
        (leaves ⟨position.val, Nat.lt_of_lt_of_le position.isLt (sequenceLength_le label.1)⟩)).getD
        (someAnswer (OracleLabel.readsItems_admitted (readsItems_of_servesItems label.2)))
  reads := fun label leaves position => by
    have shaped := readsItems_of_servesItems label.2
    obtain ⟨items, index, sequence, natural, found⟩ :=
      label.1.readsItems_read shaped (label.1.itemPayload shaped _) position
    rw [OracleLabel.encode_itemPayload, Val.sequence.injEq] at sequence
    subst sequence
    have below : index < sequenceLength (label.1.payload vocabulary) := by
      have inside := (Array.getElem?_eq_some_iff.mp found).1
      rwa [Array.size_ofFn] at inside
    simp only [Array.getElem?_ofFn, below, dite_true, Option.some.injEq] at found
    rw [← encode_injective _ found]
    have at_index : vectorIndex I label.1 position = ⟨index,
        Nat.lt_of_lt_of_le below (sequenceLength_le label.1)⟩ :=
      Fin.ext (vectorIndex_of_nat position natural below)
    simp only [at_index]
  leaves := fun label held position =>
    format.write (label.1.answer vocabulary)
      (match decode I.carrier (label.1.index vocabulary)
          (.nat (min position.val (sequenceLength (label.1.payload vocabulary) - 1))) with
        | some found =>
          I.read label.1 held
            ⟨found, OracleLabel.readsItems_admitted (readsItems_of_servesItems label.2)⟩
        | none => someAnswer (OracleLabel.readsItems_admitted (readsItems_of_servesItems label.2)))
  answers := fun label held position => by
    have shaped := readsItems_of_servesItems label.2
    obtain ⟨items, index, -, natural, -⟩ := label.1.readsItems_read shaped held position
    have below := label.1.readsItems_index shaped held position natural
    have at_index : (vectorIndex I label.1 position).val = index :=
      vectorIndex_of_nat position natural below
    have decoded :
        decode I.carrier (label.1.index vocabulary) (.nat index) = some position.val := by
      rw [← natural, decode_encode]
    have kept : min index (sequenceLength (label.1.payload vocabulary) - 1) = index :=
      Nat.min_eq_left (by omega)
    simp only [at_index, kept, decoded, format.read_write, Option.getD_some]

end

end Demonstrandum
