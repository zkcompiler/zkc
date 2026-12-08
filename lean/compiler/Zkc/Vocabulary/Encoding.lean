module

public import Zkc.Core.Scheme.Identity
public import Zkc.Vocabulary.Project

@[expose] public section

/-!
The keys of a package's vocabulary as lists of naturals: the encoder of its keys
(`Bindings.encoder`) that the identity of a scheme over the package reads, and that no two keys
of one kind have one encoding (`Bindings.encoder_injective`).

A key is written as the tag of its constructor followed by its fields, each in its own
encoding. A natural is its LEB128 bytes, an optional value is written as the core writes one
(`encodeOption`), the type of a law as the core writes a type (`encodeTy`), a string as the
number and the values of its UTF-8 bytes, which are a function of its characters alone
(`encodeList`), and the static arguments of a project's primitive as a chain: a `1` before each
argument and a `0` after the last. Every encoding here is prefix-free (`Zkc.Core.PrefixFree`): no
encoding is the beginning of another one, so the fields written one after another are read back
one at a time, and an encoding names its key.
-/

namespace Zkc.Vocabulary

open Zkc.Core (PrefixFree VocabEncoder encodeNat encodeList encodeOption encodeTy
  encodeNat_prefixFree encodeList_prefixFree encodeOption_prefixFree encodeTy_prefixFree)

/-! ## Tags -/

/-- A value written as one tag is prefix-free when distinct values have distinct tags. -/
theorem tag_prefixFree {A : Type} (tag : A → Nat) (distinct : ∀ a b, tag a = tag b → a = b) :
    PrefixFree (fun a => [tag a]) := by
  intro a b r₁ r₂ same
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at same
  exact ⟨distinct a b same.1, same.2⟩

/-- The tag of a field. -/
def Field.tag : Field → Nat
  | .koalaBear => 0
  | .koalaBear4 => 1
  | .bls12381Fr => 2

theorem Field.tag_injective : ∀ a b : Field, a.tag = b.tag → a = b := by
  intro a b; cases a <;> cases b <;> decide

/-- The tag of a group. -/
def CurveGroup.tag : CurveGroup → Nat
  | .g1 => 0
  | .g2 => 1
  | .gt => 2

theorem CurveGroup.tag_injective : ∀ a b : CurveGroup, a.tag = b.tag → a = b := by
  intro a b; cases a <;> cases b <;> decide

/-- The tag of the elements that a row of a field is at. -/
def Among.tag : Among → Nat
  | .all => 0
  | .nonzero => 1

theorem Among.tag_injective : ∀ a b : Among, a.tag = b.tag → a = b := by
  intro a b; cases a <;> cases b <;> decide

/-- The tag of a row of a field. -/
def FieldRow.tag : FieldRow → Nat
  | .add => 0
  | .sub => 1
  | .mul => 2
  | .neg => 3
  | .inverse => 4
  | .pow => 5
  | .equal => 6
  | .isNonzero => 7
  | .nonzero => 8
  | .fromNonzero => 9
  | .fromNat => 10
  | .toNat => 11
  | .components => 12
  | .fromComponents => 13
  | .embed => 14
  | .coefficients => 15
  | .fromCoefficients => 16
  | .root => 17
  | .toBytes => 18

theorem FieldRow.tag_injective : ∀ a b : FieldRow, a.tag = b.tag → a = b := by
  intro a b; cases a <;> cases b <;> decide

/-- The tag of a row of a group. -/
def GroupRow.tag : GroupRow → Nat
  | .zero => 0
  | .add => 1
  | .sub => 2
  | .neg => 3
  | .scale => 4
  | .equal => 5
  | .generator => 6

theorem GroupRow.tag_injective : ∀ a b : GroupRow, a.tag = b.tag → a = b := by
  intro a b; cases a <;> cases b <;> decide

/-- The tag of a row of collections. -/
def SeqRow.tag : SeqRow → Nat
  | .add => 0
  | .sub => 1
  | .scale => 2
  | .sum => 3
  | .product => 4
  | .inner => 5
  | .equal => 6

theorem SeqRow.tag_injective : ∀ a b : SeqRow, a.tag = b.tag → a = b := by
  intro a b; cases a <;> cases b <;> decide

/-! ## The standard keys -/

/-- The encoding of a nominal type: its tag, then the tag of its field or group. -/
def TypeKey.encode : TypeKey → List Nat
  | .field f => [0, f.tag]
  | .nonzero f => [1, f.tag]
  | .group g => [2, g.tag]

/-- The encoding of the type that a row of the group family is at. -/
def Atom.encode : Atom → List Nat
  | .field f => [0, f.tag]
  | .group g => [1, g.tag]

/-- The encoding of the element that a row of collections is at. -/
def Element.encode : Element → List Nat
  | .atom a => 0 :: a.encode
  | .sized item size => 1 :: (item.encode ++ encodeNat size)

/-- The encoding of a hash, with the number of bytes that an extendable one gives. -/
def Hash.encode : Hash → List Nat
  | .sha256 => [0]
  | .keccak256 => [1]
  | .shake128 count => 2 :: encodeNat count
  | .shake256 count => 3 :: encodeNat count

/-- The encoding of a row: its family's tag, then the row, and what it is at. -/
def RowKey.encode : RowKey → List Nat
  | .field row f among => [0, row.tag, f.tag, among.tag]
  | .group row a => 1 :: row.tag :: a.encode
  | .seq row item size => 2 :: row.tag :: (item.encode ++ encodeOption encodeNat size)
  | .hash h => 3 :: h.encode
  | .pair => [4]

/-- The nominal types of the standard vocabulary, with no row and no law: what the core's
encoding of a type (`encodeTy`) reads of a vocabulary is its nominal types. -/
@[reducible] def nominalTypes : Core.Vocabulary where
  TypeKey := TypeKey
  RowKey := Empty
  LawKey := Empty
  row _ := none
  law _ := none
  literal _ _ := false
  decided key := nomatch key

/-- The encoder of the nominal types of the standard vocabulary. -/
def nominalTypesEncoder : VocabEncoder nominalTypes where
  typeKey := TypeKey.encode
  rowKey key := nomatch key
  lawKey key := nomatch key

/-- The encoding of a law: its tag, then the core's encoding of the type that it is uniform
on. -/
def LawKey.encode : LawKey → List Nat
  | .uniform type => 0 :: encodeTy nominalTypesEncoder type

/-! ## Prefix-freedom of the standard keys -/

theorem TypeKey.encode_prefixFree : PrefixFree TypeKey.encode := by
  intro a b r₁ r₂ same
  cases a <;> cases b <;>
    simp only [TypeKey.encode, List.cons_append, List.nil_append, List.cons.injEq,
      reduceCtorEq, Nat.reduceEqDiff, false_and, true_and] at same
  · exact ⟨congrArg _ (Field.tag_injective _ _ same.1), same.2⟩
  · exact ⟨congrArg _ (Field.tag_injective _ _ same.1), same.2⟩
  · exact ⟨congrArg _ (CurveGroup.tag_injective _ _ same.1), same.2⟩

theorem TypeKey.encode_injective : ∀ a b : TypeKey, a.encode = b.encode → a = b :=
  fun a b same => (TypeKey.encode_prefixFree a b [] [] (by rw [same])).1

theorem Atom.encode_prefixFree : PrefixFree Atom.encode := by
  intro a b r₁ r₂ same
  cases a <;> cases b <;>
    simp only [Atom.encode, List.cons_append, List.nil_append, List.cons.injEq,
      reduceCtorEq, false_and, true_and] at same
  · exact ⟨congrArg _ (Field.tag_injective _ _ same.1), same.2⟩
  · exact ⟨congrArg _ (CurveGroup.tag_injective _ _ same.1), same.2⟩

theorem Element.encode_prefixFree : PrefixFree Element.encode
  | .atom a₁, .atom a₂, r₁, r₂, same => by
      simp only [Element.encode, List.cons_append, List.cons.injEq, true_and] at same
      obtain ⟨atoms, rest⟩ := Atom.encode_prefixFree a₁ a₂ r₁ r₂ same
      exact ⟨congrArg _ atoms, rest⟩
  | .sized i₁ s₁, .sized i₂ s₂, r₁, r₂, same => by
      simp only [Element.encode, List.cons_append, List.append_assoc, List.cons.injEq,
        true_and] at same
      obtain ⟨items, same⟩ := Element.encode_prefixFree i₁ i₂ _ _ same
      obtain ⟨sizes, rest⟩ := encodeNat_prefixFree s₁ s₂ r₁ r₂ same
      exact ⟨by rw [items, sizes], rest⟩
  | .atom _, .sized _ _, _, _, same | .sized _ _, .atom _, _, _, same => by
      simp only [Element.encode, List.cons_append, List.cons.injEq] at same
      cases same.1

theorem Hash.encode_prefixFree : PrefixFree Hash.encode := by
  intro a b r₁ r₂ same
  cases a <;> cases b <;>
    simp only [Hash.encode, List.cons_append, List.nil_append, List.cons.injEq,
      reduceCtorEq, Nat.reduceEqDiff, false_and, true_and] at same
  · exact ⟨rfl, same⟩
  · exact ⟨rfl, same⟩
  · obtain ⟨counts, rest⟩ := encodeNat_prefixFree _ _ r₁ r₂ same
    exact ⟨congrArg _ counts, rest⟩
  · obtain ⟨counts, rest⟩ := encodeNat_prefixFree _ _ r₁ r₂ same
    exact ⟨congrArg _ counts, rest⟩

theorem RowKey.encode_prefixFree : PrefixFree RowKey.encode := by
  intro a b r₁ r₂ same
  cases a <;> cases b <;>
    simp only [RowKey.encode, List.cons_append, List.nil_append, List.append_assoc,
      List.cons.injEq, reduceCtorEq, Nat.reduceEqDiff, false_and, true_and] at same
  · obtain ⟨rows, fields, amongs, rest⟩ := same
    exact ⟨by rw [FieldRow.tag_injective _ _ rows, Field.tag_injective _ _ fields,
      Among.tag_injective _ _ amongs], rest⟩
  · obtain ⟨rows, same⟩ := same
    obtain ⟨atoms, rest⟩ := Atom.encode_prefixFree _ _ r₁ r₂ same
    exact ⟨by rw [GroupRow.tag_injective _ _ rows, atoms], rest⟩
  · obtain ⟨rows, same⟩ := same
    obtain ⟨items, same⟩ := Element.encode_prefixFree _ _ _ _ same
    obtain ⟨sizes, rest⟩ := encodeOption_prefixFree encodeNat_prefixFree _ _ r₁ r₂ same
    exact ⟨by rw [SeqRow.tag_injective _ _ rows, items, sizes], rest⟩
  · obtain ⟨hashes, rest⟩ := Hash.encode_prefixFree _ _ r₁ r₂ same
    exact ⟨congrArg _ hashes, rest⟩
  · exact ⟨rfl, same⟩

theorem nominalTypesEncoder_injective : nominalTypesEncoder.Injective :=
  ⟨TypeKey.encode_injective, (fun key => nomatch key), (fun key => nomatch key)⟩

theorem LawKey.encode_prefixFree : PrefixFree LawKey.encode := by
  intro ⟨t₁⟩ ⟨t₂⟩ r₁ r₂ same
  simp only [LawKey.encode, List.cons_append, List.cons.injEq, true_and] at same
  obtain ⟨types, rest⟩ :=
    encodeTy_prefixFree nominalTypesEncoder nominalTypesEncoder_injective t₁ t₂ r₁ r₂ same
  exact ⟨congrArg _ types, rest⟩

/-! ## Strings -/

/-- The encoding of a string: the number of its UTF-8 bytes, then each byte's value. -/
def encodeString (s : String) : List Nat :=
  encodeList (fun byte : UInt8 => [byte.toNat]) s.toByteArray.data.toList

theorem encodeString_prefixFree : PrefixFree encodeString := by
  intro ⟨⟨⟨bytes₁⟩⟩, valid₁⟩ ⟨⟨⟨bytes₂⟩⟩, valid₂⟩ r₁ r₂ same
  obtain ⟨bytes, rest⟩ := encodeList_prefixFree
    (tag_prefixFree UInt8.toNat fun _ _ values => UInt8.toNat_inj.mp values) bytes₁ bytes₂ r₁ r₂
    same
  subst bytes
  exact ⟨rfl, rest⟩

/-! ## A project's keys -/

namespace Project

/-- The encoding of the head of a source type: its tag, then its fields. -/
def TypeHead.encode : TypeHead → List Nat
  | .bool => [0]
  | .nat => [1]
  | .rational => [2]
  | .index bound => 3 :: encodeNat bound
  | .nonzero => [4]
  | .seq size => 5 :: encodeOption encodeNat size
  | .tuple => [6]
  | .nominal row => 7 :: encodeString row
  | .record inst => 8 :: encodeNat inst
  | .variant inst => 9 :: encodeNat inst
  | .specification inst => 10 :: encodeNat inst
  | .opaqueMember inst member => 11 :: (encodeNat inst ++ encodeString member)

mutual
  /-- The encoding of a static argument: its tag, then its fields. -/
  def Parameter.encode : Parameter → List Nat
    | .natural value => 0 :: encodeNat value
    | .moduleRef inst => 1 :: encodeNat inst
    | .type head args => 2 :: (head.encode ++ Parameters.encode args)

  /-- The encoding of static arguments: each under the tag `1`, then the tag `0`. -/
  def Parameters.encode : Parameters → List Nat
    | .nil => [0]
    | .cons head tail => 1 :: (Parameter.encode head ++ Parameters.encode tail)
end

/-- The encoding of a primitive's name: its name, then its static arguments. -/
def PrimitiveName.encode (name : PrimitiveName) : List Nat :=
  encodeString name.name ++ name.arguments.encode

theorem TypeHead.encode_prefixFree : PrefixFree TypeHead.encode := by
  intro a b r₁ r₂ same
  cases a <;> cases b <;>
    simp only [TypeHead.encode, List.cons_append, List.nil_append, List.append_assoc,
      List.cons.injEq, reduceCtorEq, Nat.reduceEqDiff, false_and, true_and] at same
  all_goals first
    | exact ⟨rfl, same⟩
    | (obtain ⟨fields, rest⟩ := encodeNat_prefixFree _ _ r₁ r₂ same
       exact ⟨congrArg _ fields, rest⟩)
    | (obtain ⟨fields, rest⟩ := encodeOption_prefixFree encodeNat_prefixFree _ _ r₁ r₂ same
       exact ⟨congrArg _ fields, rest⟩)
    | (obtain ⟨fields, rest⟩ := encodeString_prefixFree _ _ r₁ r₂ same
       exact ⟨congrArg _ fields, rest⟩)
    | (obtain ⟨insts, same⟩ := encodeNat_prefixFree _ _ _ _ same
       obtain ⟨members, rest⟩ := encodeString_prefixFree _ _ r₁ r₂ same
       exact ⟨by rw [insts, members], rest⟩)

mutual
  theorem Parameter.encode_prefixFree : PrefixFree Parameter.encode
    | .natural v₁, .natural v₂, r₁, r₂, same => by
        simp only [Parameter.encode, List.cons_append, List.cons.injEq, true_and] at same
        obtain ⟨values, rest⟩ := encodeNat_prefixFree v₁ v₂ r₁ r₂ same
        exact ⟨congrArg _ values, rest⟩
    | .moduleRef i₁, .moduleRef i₂, r₁, r₂, same => by
        simp only [Parameter.encode, List.cons_append, List.cons.injEq, true_and] at same
        obtain ⟨insts, rest⟩ := encodeNat_prefixFree i₁ i₂ r₁ r₂ same
        exact ⟨congrArg _ insts, rest⟩
    | .type h₁ a₁, .type h₂ a₂, r₁, r₂, same => by
        simp only [Parameter.encode, List.cons_append, List.append_assoc, List.cons.injEq,
          true_and] at same
        obtain ⟨heads, same⟩ := TypeHead.encode_prefixFree h₁ h₂ _ _ same
        obtain ⟨args, rest⟩ := Parameters.encode_prefixFree a₁ a₂ r₁ r₂ same
        exact ⟨by rw [heads, args], rest⟩
    | .natural _, .moduleRef _, _, _, same | .natural _, .type _ _, _, _, same
    | .moduleRef _, .natural _, _, _, same | .moduleRef _, .type _ _, _, _, same
    | .type _ _, .natural _, _, _, same | .type _ _, .moduleRef _, _, _, same => by
        simp only [Parameter.encode, List.cons_append, List.cons.injEq] at same
        cases same.1

  theorem Parameters.encode_prefixFree : PrefixFree Parameters.encode
    | .nil, .nil, _, _, same => by
        simp only [Parameters.encode, List.cons_append, List.nil_append, List.cons.injEq,
          true_and] at same
        exact ⟨rfl, same⟩
    | .cons h₁ t₁, .cons h₂ t₂, r₁, r₂, same => by
        simp only [Parameters.encode, List.cons_append, List.append_assoc, List.cons.injEq,
          true_and] at same
        obtain ⟨heads, same⟩ := Parameter.encode_prefixFree h₁ h₂ _ _ same
        obtain ⟨tails, rest⟩ := Parameters.encode_prefixFree t₁ t₂ r₁ r₂ same
        exact ⟨by rw [heads, tails], rest⟩
    | .nil, .cons _ _, _, _, same | .cons _ _, .nil, _, _, same => by
        simp only [Parameters.encode, List.cons_append, List.cons.injEq] at same
        cases same.1
end

theorem PrimitiveName.encode_prefixFree : PrefixFree PrimitiveName.encode := by
  intro ⟨n₁, a₁⟩ ⟨n₂, a₂⟩ r₁ r₂ same
  simp only [PrimitiveName.encode, List.append_assoc] at same
  obtain ⟨names, same⟩ := encodeString_prefixFree n₁ n₂ _ _ same
  obtain ⟨args, rest⟩ := Parameters.encode_prefixFree a₁ a₂ r₁ r₂ same
  exact ⟨by rw [names, args], rest⟩

/-! ## The encoder of a package's vocabulary -/

/-- The encoder of the keys of a package's vocabulary: a standard type or row key under the tag
`0` and a project's under the tag `1`, each followed by its encoding; a law key by its
encoding. -/
def Bindings.encoder (b : Bindings) : VocabEncoder b.vocabulary where
  typeKey
    | .inl key => 0 :: key.encode
    | .inr parameter => 1 :: parameter.encode
  rowKey
    | .inl key => 0 :: key.encode
    | .inr name => 1 :: name.encode
  lawKey key := LawKey.encode key

/-- A list's encoding of a sum, the tag `0` before the left encoding and `1` before the right,
is injective when each side is prefix-free. -/
private theorem sum_injective {A B : Type} {f : A → List Nat} {g : B → List Nat}
    (left : PrefixFree f) (right : PrefixFree g) :
    ∀ a b : Sum A B,
      Sum.elim (fun x => 0 :: f x) (fun y => 1 :: g y) a =
        Sum.elim (fun x => 0 :: f x) (fun y => 1 :: g y) b → a = b
  | .inl x₁, .inl x₂, same => by
      simp only [Sum.elim_inl, List.cons.injEq, true_and] at same
      exact congrArg _ (left x₁ x₂ [] [] (by rw [same])).1
  | .inr y₁, .inr y₂, same => by
      simp only [Sum.elim_inr, List.cons.injEq, true_and] at same
      exact congrArg _ (right y₁ y₂ [] [] (by rw [same])).1
  | .inl _, .inr _, same | .inr _, .inl _, same => by
      simp only [Sum.elim_inl, Sum.elim_inr, List.cons.injEq] at same
      cases same.1

/-- **The encoder of a package's vocabulary is injective**: distinct type keys, distinct row
keys and distinct law keys have distinct encodings. -/
theorem Bindings.encoder_injective (b : Bindings) : b.encoder.Injective := by
  refine ⟨fun k₁ k₂ same => ?_, fun k₁ k₂ same => ?_, fun k₁ k₂ same => ?_⟩
  · exact sum_injective TypeKey.encode_prefixFree Parameter.encode_prefixFree k₁ k₂
      (by cases k₁ <;> cases k₂ <;> exact same)
  · exact sum_injective RowKey.encode_prefixFree PrimitiveName.encode_prefixFree k₁ k₂
      (by cases k₁ <;> cases k₂ <;> exact same)
  · exact (LawKey.encode_prefixFree k₁ k₂ [] [] (by simpa [Bindings.encoder] using same)).1

end Project

end Zkc.Vocabulary
