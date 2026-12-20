module

public import QuodLibrary.Provider.Compiled
public import Demonstrandum.Theory.Provider.HashedBound
import Demonstrandum.Semantics.Types.Instantiate
import Demonstrandum.Semantics.Types.Size

/-!
# What a commitment supplies to the provider's law

The law of a provider's code (`ProviderCodeLaw`) is stated and proved once, for every commitment
(`QuodLibrary.Provider.providerCodeLaw`): at the verifier that the reader gives over a
commitment's code (`CommitmentCode`), over the provider of the commitment's verifier's side in
the theory (`Demonstrandum.Hashed.Checking`) at any prover's side, at the read-back by the
commitment's readers.

**The share of a commitment** (`CommitmentShare`) is what ties a commitment's code to its
theory, and all that the one law reads of a commitment: the ground types of a commitment and of
an opening; the readers of the two, from typed values and from universal values alike, each
one to one; the law of the function that compares two commitments; the operations
that ask the theory's hash, through the table's port; the law of the check, that the check of
code is the theory's check asked through those operations; and the leaf, the reply and the
index of an answer. It holds no statement about the provider's wrapper, the line or the world:
those are the law's, once.

SKELETON: real. A commitment's share is proved (`QuodLibrary.Tree.treeShare` for the binary
hash tree).
-/

namespace QuodLibrary.Provider

open Quod.Datum Demonstrandum OracleSpec OracleComp QuodLibrary.Transport

@[expose] public section

section Share

variable {v : Vocabulary} {X Seed A D : Type} [DecidableEq X] [SampleableType Seed]
  [DecidableEq A] [DecidableEq D] [SampleableType D]

/-- **What a commitment supplies for the law of the provider's code**, at a table whose second
service is the commitment's hash, at the commitment's code, at its verifier's side in the
theory, and at a label.

* the ground types: of a commitment, and of an opening, which is a position, an item and what
  the commitment adds;
* the readers: what a commitment and an opening of code are in the theory, each one to one;
  the readers from universal values are those after the decoding at the ground types
  (`CommitmentShare.comBack`, `CommitmentShare.openedBack`);
* the function that compares two commitments decides the equality of what they read as;
* the hash: each query of the theory's hash is an operation of the unit that the table's port
  reads as that query;
* the check: the check of code at a commitment and an opening is the theory's check of what
  they read as, its queries asked as those operations;
* the answer: the leaf that an opening opens at a position in the theory is the item of the
  opening at that position, and its reply is that item. -/
structure CommitmentShare (a : ProviderTable v X Seed A D) (code : CommitmentCode)
    {Payload : OracleLabel → Type}
    (C : Hashed.Checking A D (List UInt8) OracleLabel (QueryPosition a.library.interpretation)
      (AnswerOf a.library.interpretation) Payload) (label : OracleLabel) where
  /-- The ground type of a commitment. -/
  comG : GroundTy
  /-- The ground type of an item. -/
  itemG : GroundTy
  /-- The ground types of what an opening adds to the position and the item. -/
  more : List GroundTy
  /-- The written type of a commitment evaluates to its ground type. -/
  com_eval : ∀ naturals families indices, code.com.eval naturals families indices = comG
  /-- The written type of an opening evaluates to the position, the item and what the
  commitment adds. -/
  opening_eval : ∀ naturals families indices,
    code.opening.eval naturals families indices = .tuple (.nat :: itemG :: more)
  /-- The static sizes of the call of the check, evaluated. -/
  sizes : List Nat
  /-- The static sizes of the call of the check evaluate to them. -/
  sized : ∀ naturals indices, code.statics.mapM (sized naturals indices) = .ok sizes
  /-- What a commitment of code is in the theory. -/
  readCom : El a.library.interpretation.carrier comG → D
  /-- What an opening of code is in the theory: its plain value. -/
  readOpened : El a.library.interpretation.carrier (.tuple (.nat :: itemG :: more)) → List UInt8
  /-- Two commitments of code that are one commitment in the theory are the same
  commitment. -/
  com_injective : Function.Injective readCom
  /-- Two openings of code with one plain value are the same opening. -/
  opened_injective : Function.Injective readOpened
  /-- The function that compares two commitments decides the equality of what they read
  as. -/
  same_law : ∀ left right : El a.library.interpretation.carrier comG,
    a.library.interpretation.apply code.same ⟨[], []⟩
        [encode a.library.interpretation.carrier comG left,
          encode a.library.interpretation.carrier comG right] =
      .ok (.bool (decide (readCom left = readCom right)))
  /-- The operation of the unit that asks a query of the theory's hash. -/
  asks : A → Operation a.library.interpretation
  /-- That operation is one of the ports of the table's second service. -/
  asks_within : ∀ asked, within (a.hashPorts.map (·.operation)) (asks asked) = true
  /-- The table's port reads that operation as the query. -/
  asks_port : ∀ asked, (a.hashPort.project ⟨asks asked, asks_within asked⟩).val = asked
  /-- The check of code at a commitment and an opening is the theory's check of what they
  read as, each of its queries asked as the unit's operation. -/
  check_law : ∀ (root : El a.library.interpretation.carrier comG)
      (opening : El a.library.interpretation.carrier (.tuple (.nat :: itemG :: more))),
    meaning a.library.interpretation code.check sizes
        [encode a.library.interpretation.carrier comG root,
          encode a.library.interpretation.carrier _ opening] =
      (fun outcome : Option PUnit => Val.bool outcome.isSome) <$>
        simulateQ (⟨fun asked =>
            cast (a.hashPort.project ⟨asks asked, asks_within asked⟩).property.symm <$>
              perform (asks asked)⟩ :
          QueryImpl (A →ₒ D) (Process a.library.interpretation))
          (C.verify label (readCom root) (readOpened opening)).run
  /-- The leaf of the theory that an item of code is. -/
  leafOf : El a.library.interpretation.carrier itemG → C.Leaf
  /-- The leaf that an opening opens at a position in the theory is the item of the opening,
  at its own position and at no other. -/
  claimed_law : ∀ (opening : El a.library.interpretation.carrier (.tuple (.nat :: itemG :: more)))
      (position : Nat),
    C.claimed (readOpened opening) position =
      if (show Nat from opening.1) = position then some (leafOf opening.2.1) else none
  /-- The answer of the label is an item. -/
  answerIs : label.answer v = itemG
  /-- The reply of an item's leaf is the item. -/
  reply_law : ∀ (position : QueryPosition a.library.interpretation label)
      (item : El a.library.interpretation.carrier itemG),
    C.reply label position (leafOf item) =
      cast (congrArg (El a.library.interpretation.carrier) answerIs.symm) item
  /-- The position of the vector that a position of the label reads is its index. -/
  index_law : ∀ position : QueryPosition a.library.interpretation label,
    C.index label position = (vectorIndex a.library.interpretation label position).val

/-- **The reader of a commitment from a universal value**: the value decoded at the
commitment's ground type, read. -/
def CommitmentShare.comBack {a : ProviderTable v X Seed A D} {code : CommitmentCode}
    {Payload : OracleLabel → Type}
    {C : Hashed.Checking A D (List UInt8) OracleLabel (QueryPosition a.library.interpretation)
      (AnswerOf a.library.interpretation) Payload} {label : OracleLabel}
    (share : CommitmentShare a code C label) (value : Val a.library.interpretation.carrier) :
    Option D :=
  (decode a.library.interpretation.carrier share.comG value).map share.readCom

/-- **The reader of an opening from a universal value**: the value decoded at the opening's
ground type, read. -/
def CommitmentShare.openedBack {a : ProviderTable v X Seed A D} {code : CommitmentCode}
    {Payload : OracleLabel → Type}
    {C : Hashed.Checking A D (List UInt8) OracleLabel (QueryPosition a.library.interpretation)
      (AnswerOf a.library.interpretation) Payload} {label : OracleLabel}
    (share : CommitmentShare a code C label) (value : Val a.library.interpretation.carrier) :
    Option (List UInt8) :=
  (decode a.library.interpretation.carrier (.tuple (.nat :: share.itemG :: share.more))
    value).map share.readOpened

omit [DecidableEq X] [SampleableType Seed] [DecidableEq A] [SampleableType D] in
/-- The reader of a commitment reads what a typed commitment encodes to. -/
theorem CommitmentShare.comBack_encode {a : ProviderTable v X Seed A D} {code : CommitmentCode}
    {Payload : OracleLabel → Type}
    {C : Hashed.Checking A D (List UInt8) OracleLabel (QueryPosition a.library.interpretation)
      (AnswerOf a.library.interpretation) Payload} {label : OracleLabel}
    (share : CommitmentShare a code C label)
    (com : El a.library.interpretation.carrier share.comG) :
    share.comBack (encode a.library.interpretation.carrier share.comG com) =
      some (share.readCom com) := by
  simp only [CommitmentShare.comBack, decode_encode, Option.map_some]

omit [DecidableEq X] [SampleableType Seed] [DecidableEq A] [SampleableType D] in
/-- The reader of an opening reads what a typed opening encodes to. -/
theorem CommitmentShare.openedBack_encode {a : ProviderTable v X Seed A D}
    {code : CommitmentCode} {Payload : OracleLabel → Type}
    {C : Hashed.Checking A D (List UInt8) OracleLabel (QueryPosition a.library.interpretation)
      (AnswerOf a.library.interpretation) Payload} {label : OracleLabel}
    (share : CommitmentShare a code C label)
    (opening : El a.library.interpretation.carrier (.tuple (.nat :: share.itemG :: share.more))) :
    share.openedBack (encode a.library.interpretation.carrier _ opening) =
      some (share.readOpened opening) := by
  simp only [CommitmentShare.openedBack, decode_encode, Option.map_some]

end Share

end

public section

variable {v : Vocabulary} {lineWidth lineCapacity : Nat} {A D : Type} [DecidableEq A]
  [DecidableEq D] [SampleableType D]

/-- **What a kind of fixed vectors is**, as `vectorKind?` reads it: it has no static parameter;
its item is closed, so it has one ground type wherever it is evaluated; its answer is the item;
its index is a natural below the length; and its payload is a sequence of the item at a size
that is the length. -/
structure VectorShape (kind : KindDecl) (item : Ty) (length : Nat) : Prop where
  /-- The kind has no static parameter. -/
  statics : kind.statics = ⟨0, []⟩
  /-- The index of the kind is a natural below the length. -/
  index : kind.index = .bounded (.literal length)
  /-- The item has one ground type wherever it is evaluated. -/
  closed : ∀ (naturals : List Nat) (families : List (List Nat → GroundTy)) (indices : List Nat),
    item.eval naturals families indices = item.eval [] [] []
  /-- The answer of the kind is the item. -/
  answer : kind.answer = item
  /-- The payload of the kind is a sequence of the item at a size that is the length. -/
  payload : ∃ size, kind.payload = .sequence item size ∧ size.literal? = some length

/-- A kind that `vectorKind?` reads is a kind of fixed vectors of the item and the length
read. -/
theorem vectorShape {kind : KindDecl} {item : Ty} {length : Nat}
    (shaped : vectorKind? kind = some (item, length)) : VectorShape kind item length := by
  unfold vectorKind? at shaped
  split at shaped
  · rename_i size statics payload
    split at shaped
    · rename_i number
      split at shaped
      · rename_i holds
        cases shaped
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at holds
        obtain ⟨⟨⟨⟨⟨_, closed⟩, index⟩, answer⟩, _⟩, _⟩ := holds
        exact ⟨statics, index, fun naturals families indices =>
          Ty.eval_congr 0 [] naturals [] families []
            (fun _ below => absurd below (Nat.not_lt_zero _))
            (fun _ _ found => by simp at found) _ 0 indices []
            (fun _ below => absurd below (Nat.not_lt_zero _)) closed,
          answer, size, payload, number⟩
      · cases shaped
    · cases shaped
  · cases shaped

/-- The answer type and the length of the one label of a kind of fixed vectors that a
vocabulary declares. -/
theorem VectorShape.types {v : Vocabulary} {kind : KindDecl} {item : Ty} {length : Nat}
    (shape : VectorShape kind item length) (declared : v.kind? kind.key = some kind) :
    (⟨kind.key, [], []⟩ : OracleLabel).answer v = item.eval [] [] [] ∧
      sequenceLength ((⟨kind.key, [], []⟩ : OracleLabel).payload v) = length := by
  obtain ⟨size, payload, number⟩ := shape.payload
  simp only [OracleLabel.answer, OracleLabel.payload, declared, typeAt, Statics.ground,
    OracleLabel.statics, Statics.ofTypes, List.map_nil, shape.answer, payload, Ty.eval,
    sequenceLength, Size.eval_of_literal? [] [] number, and_self]

end

end QuodLibrary.Provider
