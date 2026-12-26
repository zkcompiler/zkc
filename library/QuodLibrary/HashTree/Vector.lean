module

public import QuodLibrary.HashTree.Check
public import Demonstrandum.Semantics.Kind
import Demonstrandum.Semantics.Types.Instantiate
import Demonstrandum.Semantics.Types.SizeScope

/-!
# The vector at a label that the tree serves

The tree serves a kind whose payload is a sequence of its answers, at a length with a layout
(`shape?`). At a label of such a kind, with the label's naturals for the kind's, the three types of
the kind are those of a vector: the payload is a sequence of the length of one ground type, the
index a position below the length, the answer the item (`payload_type`, `index_type`,
`answer_type`). The interpretation's read of the label is the item of the payload at the position
(`read_item`), each value moved along the equation of its type. The layout of a kind's shape is
the layout of its length (`layout_of_shape`), and the sizes of a layout are in scope where its
length is (`Scoped.of_length`).

SKELETON: real.
-/

@[expose] public section

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum

variable {v : Vocabulary} (I : Interpretation v)

/-- **What the shape of a kind says of its parts**: the payload is a sequence of the answer at the
layout's length, the index a position below it, the read the item of a sequence, and the kind has no
type parameter. -/
theorem parts {kind : KindDecl} {layout : Layout} (shaped : shape? kind = some layout) :
    kind.payload = .sequence (kind.answer.lift 2 0) layout.length ∧
      kind.index = .bounded layout.length ∧ kind.read = Core.sequenceItem.key ∧
      kind.readArgs = ⟨[layout.length], [kind.answer]⟩ ∧ kind.statics.types = [] := by
  unfold shape? at shaped
  split at shaped
  · rename_i item length payload
    split at shaped
    · rename_i all
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at all
      obtain ⟨⟨⟨⟨types, item⟩, index⟩, read⟩, args⟩ := all
      have lengthIs : layout.length = length := by
        unfold layout? at shaped
        split at shaped
        · split at shaped
          · cases shaped
          · cases shaped; rfl
        · cases shaped
      subst lengthIs
      exact ⟨by rw [payload, item], index, read, args, types⟩
    · cases shaped
  · cases shaped

/-- The layout of a kind with the tree's shape is the layout of its length. -/
theorem layout_of_shape {kind : KindDecl} {layout : Layout} (shaped : shape? kind = some layout) :
    layout? layout.length = some layout := by
  have payload := (parts shaped).1
  unfold shape? at shaped
  split at shaped
  · rename_i item length written
    split at shaped
    · rw [written] at payload
      rw [← (Ty.sequence.inj payload).2]
      exact shaped
    · cases shaped
  · cases shaped

/-- **The sizes of a layout are in scope where its length is**: the depth and the leaves past the
length are sums, products and powers of two of the length's exponent and of literals. -/
theorem Scoped.of_length {length : Size} {layout : Layout} (found : layout? length = some layout)
    {naturals : List Nat} (inScope : length.wellScoped naturals.length 0 = true) :
    Scoped layout naturals := by
  unfold layout? at found
  split at found
  · rename_i coefficient exponent
    split at found
    · cases found
    · cases found
      have exponentScoped : exponent.wellScoped naturals.length 0 = true := by
        rw [Size.wellScoped, Term.wellScopedAll, Term.wellScoped] at inScope
        simp only [Bool.and_eq_true] at inScope
        exact inScope.1.2
      exact ⟨inScope,
        Size.wellScoped_add _ _ (Size.wellScoped_literal _ _ _) exponentScoped,
        Size.wellScoped_mul _ _ (Size.wellScoped_literal _ _ _)
          (Size.wellScoped_two _ exponentScoped)⟩
  · cases found

variable {label : OracleLabel} {kind : KindDecl} {layout : Layout}

/-- The length of the vector at a label. -/
abbrev lengthAt (layout : Layout) (label : OracleLabel) : Nat :=
  layout.length.eval label.naturals []

/-- The depth of the tree at a label. -/
abbrev depthAt (layout : Layout) (label : OracleLabel) : Nat :=
  layout.depth.eval label.naturals []

/-- The ground type of an item of the vector at a label. -/
abbrev itemType (kind : KindDecl) (label : OracleLabel) : GroundTy :=
  kind.answer.eval label.naturals [] []

/-- The answer at a label of the kind, at no type, is the item. -/
theorem answer_type (found : v.kind? label.kind = some kind) (types : label.types = []) :
    label.answer v = itemType kind label := by
  simp only [OracleLabel.answer, typeAt, found, OracleLabel.statics, Statics.ofTypes, types,
    List.map_nil]

/-- The index at a label of a kind that the tree serves is a position below the length. -/
theorem index_type (found : v.kind? label.kind = some kind) (shaped : shape? kind = some layout)
    (types : label.types = []) : label.index v = .bounded (lengthAt layout label) := by
  simp only [OracleLabel.index, typeAt, found, (parts shaped).2.1, OracleLabel.statics,
    Statics.ofTypes, types, List.map_nil, Ty.eval]

/-- The payload at a label of a kind that the tree serves is a sequence of the length of items of
one ground type. -/
theorem payload_type (found : v.kind? label.kind = some kind)
    (shaped : shape? kind = some layout) (types : label.types = []) :
    label.payload v = .sequence (lengthAt layout label) fun _ => itemType kind label := by
  simp only [OracleLabel.payload, typeAt, found, (parts shaped).1, OracleLabel.statics,
    Statics.ofTypes, types, List.map_nil, Ty.eval]
  congr 1
  funext position
  exact Ty.eval_lift label.naturals [] 2 [position.val, _] [] rfl kind.answer 0 [] rfl

/-- **The read of a label that the tree serves is the item of the vector at the position.** -/
theorem read_item (found : v.kind? label.kind = some kind) (shaped : shape? kind = some layout)
    (types : label.types = []) (payload : PayloadOf I label) (place : QueryPosition I label) :
    I.read label payload place = cast (congrArg (El I.carrier) (answer_type found types).symm)
      (itemAt (cast (congrArg (El I.carrier) (payload_type found shaped types)) payload)
        (cast (congrArg (El I.carrier) (index_type found shaped types)) place.val)) := by
  have applied := I.apply_label label kind found payload place
  have reader : label.statics.reader kind =
      ⟨[lengthAt layout label], [Ty.family label.naturals [] [] kind.answer]⟩ := by
    simp only [Statics.reader, (parts shaped).2.2.2.1, OracleLabel.statics, Statics.ofTypes, types,
      List.map_nil, List.map_cons]
  rw [reader, (parts shaped).2.2.1] at applied
  have payloadIs := payload_type found shaped types
  have indexIs := index_type found shaped types
  have answerIs := answer_type (v := v) found types
  rw [← encode_cast payloadIs payload, ← encode_cast indexIs place.val] at applied
  have item : I.apply Core.sequenceItem.key
      ⟨[lengthAt layout label], [Ty.family label.naturals [] [] kind.answer]⟩
      [encode I.carrier (.sequence (lengthAt layout label) fun _ => itemType kind label)
        (cast (congrArg (El I.carrier) payloadIs) payload),
        .nat (cast (congrArg (El I.carrier) indexIs) place.val : Fin (lengthAt layout label)).val] =
      .ok (encode I.carrier (itemType kind label)
        (itemAt (cast (congrArg (El I.carrier) payloadIs) payload)
          (cast (congrArg (El I.carrier) indexIs) place.val))) :=
    apply_sequenceItem_family I (Ty.family label.naturals [] [] kind.answer)
      (lengthAt layout label) (cast (congrArg (El I.carrier) payloadIs) payload)
      (cast (congrArg (El I.carrier) indexIs) place.val)
  have same : encode I.carrier (.bounded (lengthAt layout label))
      (cast (congrArg (El I.carrier) indexIs) place.val) =
      .nat (cast (congrArg (El I.carrier) indexIs) place.val : Fin (lengthAt layout label)).val :=
    rfl
  rw [same] at applied
  have written := Except.ok.inj (applied.symm.trans item)
  rw [← encode_cast answerIs (I.read label payload place)] at written
  have decoded := congrArg (decode I.carrier (itemType kind label)) written
  simp only [decode_encode] at decoded
  rw [← Option.some.inj decoded]
  simp

end QuodLibrary.HashTree
