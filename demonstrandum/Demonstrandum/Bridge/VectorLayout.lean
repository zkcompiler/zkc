module

public import Demonstrandum.Theory.Provider.Tree
public import Demonstrandum.Semantics.Spec.Kind
public import Demonstrandum.Semantics.Value
public import Mathlib.Data.Nat.Log

/-!
# The layout of a kind of oracle message whose payload is a vector

The provider of a binary hash tree commits to vectors of leaves, and its layout says, at each
label, the depth of its tree, the position of the vector that a query reads and the reply of
a leaf there (`TreeLayout`). A kind of oracle message whose payload is a vector of a length,
as a codeword is, gives that layout (`vectorLayout`): the length of a label of the kind is its
first natural, and the depth of its tree is the least depth whose tree holds that many leaves,
with no cap; the position is read from the query's position, which is a natural below the
length; and a leaf, an item of a ground type, is read back at the type of the label's answer.
A label of another kind has the length zero.

A leaf that is no answer of the label, and a position that is no natural, are not read from a
payload of the kind; some value stands in there (`anyAnswer`, the position zero).
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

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

/-- Some answer of an admitted query. -/
noncomputable def anyAnswer {label : OracleLabel} (position : QueryPosition I label) :
    AnswerOf I label :=
  Classical.choice (nonempty_of_hasValue I _ (answer_hasValue position.property))

/-- The length of a label of a kind whose payload is a vector: its first natural at the kind,
and zero at any other kind. -/
def vectorLength (kind : Key) (label : OracleLabel) : Nat :=
  if label.kind = kind then label.naturals.headD 0 else 0

/-- The depth of the tree of a label of a kind whose payload is a vector: the least depth whose
tree holds as many leaves as the label's length. -/
def vectorDepth (kind : Key) (label : OracleLabel) : Nat :=
  Nat.clog 2 (vectorLength kind label)

/-- The tree of a label holds as many leaves as its length. -/
theorem vectorLength_le (kind : Key) (label : OracleLabel) :
    vectorLength kind label ≤ 2 ^ vectorDepth kind label :=
  Nat.le_pow_clog Nat.one_lt_two _

variable (I) in
/-- **The layout of a kind whose payload is a vector**, over trees whose leaves are items of a
ground type: the depth of a label is that of its length, a query reads the leaf at the natural
of its position, and a leaf is read back at the type of the label's answer. -/
noncomputable def vectorLayout (kind : Key) (item : GroundTy) :
    TreeLayout OracleLabel (QueryPosition I) (AnswerOf I) (El I.carrier item) where
  depth := vectorDepth kind
  index := fun label position =>
    match encode I.carrier _ position.val with
    | .nat value =>
      if inside : value < 2 ^ vectorDepth kind label then ⟨value, inside⟩
      else ⟨0, Nat.two_pow_pos _⟩
    | _ => ⟨0, Nat.two_pow_pos _⟩
  reply := fun label position leaf =>
    (decode I.carrier (label.answer vocabulary) (encode I.carrier item leaf)).getD
      (anyAnswer position)

/-- A leaf whose type is the answer's own is read back as itself. -/
theorem vectorLayout_reply (kind : Key) {label : OracleLabel} (position : QueryPosition I label)
    (leaf : El I.carrier (label.answer vocabulary)) :
    (vectorLayout I kind (label.answer vocabulary)).reply label position leaf = leaf := by
  change (decode I.carrier _ (encode I.carrier _ leaf)).getD _ = leaf
  rw [decode_encode]
  rfl

end

end Demonstrandum
