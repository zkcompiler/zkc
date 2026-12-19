module

public import QuodLibrary.Provider.Compiled
public import Demonstrandum.Theory.Provider.HashedBound
import Demonstrandum.Semantics.Types.Instantiate
import Demonstrandum.Semantics.Types.Size

/-!
# What a commitment supplies to the provider's law, and the law stated once

The law of a provider's code (`ProviderCodeLaw`) is stated once, for every commitment: at the
verifier that the reader gives over a commitment's code (`CommitmentCode`), over the provider of
the commitment's verifier's side in the theory (`Demonstrandum.Hashed.Checking`) at any prover's
side, at the read-back by the commitment's readers.

**The share of a commitment** (`CommitmentShare`) is what ties a commitment's code to its
theory, and all that the one law reads of a commitment: the ground types of a commitment and of
an opening; the readers of the two, from typed values and from universal values alike, the
opening's one to one; the law of the function that compares two commitments; the operations
that ask the theory's hash, through the table's port; the law of the check, that the check of
code is the theory's check asked through those operations; and the leaf, the reply and the
index of an answer. It holds no statement about the provider's wrapper, the line or the world:
those are the law's, once.

SKELETON: the law is a hole (`provider.law`), stated for every commitment. A commitment adds no
hole of its own on the verifier's side: its share is proved (`QuodLibrary.Tree.treeShare` for
the binary hash tree).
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
* the readers: what a commitment and an opening of code are in the theory, from typed values
  and from universal values alike, the opening's one to one;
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
  /-- The vocabulary holds the commitment's unit. -/
  holds : v.holds code.vocabulary = true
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
  /-- The reader of a commitment from a universal value. -/
  comBack : Val a.library.interpretation.carrier → Option D
  /-- The reader of an opening from a universal value. -/
  openedBack : Val a.library.interpretation.carrier → Option (List UInt8)
  /-- The reader of a commitment reads what a typed commitment encodes to. -/
  comBack_encode : ∀ com, comBack (encode a.library.interpretation.carrier comG com) =
    some (readCom com)
  /-- The reader of an opening reads what a typed opening encodes to. -/
  openedBack_encode : ∀ opening,
    openedBack (encode a.library.interpretation.carrier _ opening) = some (readOpened opening)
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

set_option warn.sorry false in
/-- **The law of the provider's code at the verifier that the reader gives**, for every
commitment. At a view of an assembly whose first service is the line's hash at the deployment's
sizes, supplied by the line's unit, and whose second is the commitment's hash; at a commitment's
code and its share at the kind's label; at a kind of fixed vectors of an item and a length, the
item evaluating to the share's; where the stage's hearer, before the receipt is under it, is
checked and makes no handle itself, and the claim's type is of data, so that the transcript
holds only handles that the hearing heard (`namesOf_recorded`); where the reader gives a
verifier of the stage's hearer and decision that is checked, at naturals of the stage's count
and its claim's type; at a line that writes a tagged claim and chunks as the tagged line at the
root of that verifier; where what the stage's interaction at names hears at a place is fixed by
the values heard before it, so that a reader by position can read each chunk; where it hears at
most as many commitments as the receipt keeps handles; and where the formats at the profile
accept nothing but what they write: the hearing under the receipt, the verdict after it and the
verifier obey the law of the provider's code, over the commitment's provider at any prover's
side, the kind's label and the openings of each handle, at acceptance. Nothing is asked of
whether the verifier's code can stop: a stop is no acceptance.

HOLE(provider.law): two parts, each generic in the commitment.

The reading, node by node, from the steps of the hearing under the receipt: the hearer's nodes
as in the line's law (`hearingAtBy_reads`), a chunk at a place of a plain value read as itself,
and at a place of a commitment of the kind, where the receipt hears the commitment at its type
and names the handle by the count, read as the commitment that the share reads, as the compiled
hearing names it by the handles before; then the openings of each handle made, each chunk that
the code reads at the type of an opening read as the plain value that the share reads of it,
one to one by the share and where the formats accept nothing but what they write; and what the
hearing gives read back, where every handle of the transcript names a handle made: the lemma
that this step takes is proved, from the hearer's condition, at the positioned hearing of the
interaction at names (`namesOf_recorded`), and its use is owed, with the receipt's count being
the count of the commitments heard. The reader of a place is fixed by the chunks before it,
since `kindAt` fixes the kind there.

The comparison, in three steps. The equation of the wrapper: the run of the provider's verifier
(`providerVerifier`) on a tag, a claim and a proof is the line's process (`lineProcess`) whose
decision is the meaning of the verdict of code (`providerVerdict`), since the two run the same
checks after the line's decision and after the decision under the answers. The line's
comparison at a decision that asks the second service is proved, at acceptance and at the state
of the two caches (`tableLine_accepts`): the line's cells answer from the first cache and what
follows the line asks the commitment's hash from the second
(`Demonstrandum.ProviderTable.run_hash_bind`); its use is owed, at the hearing under the
receipt, which asks only `receive` and `coin`, as its checked interface says. A path on which
the code stops is no acceptance there. And the commitment's checks against the compiled
decision: at a transcript that reads back, the verdict accepts at most as often as the compiled
decision, from the share's law of the check at each opening, the answers from the first opening
of a commitment at the position as the theory's table answers, by the share's laws of the
comparison, the leaf, the reply and the index and the core's comparison of a natural with a
position, and the decision, which asks nothing of the world, before or after the checks alike;
at a transcript that does not read back, the verdict does not accept. The code does not look at
the names of the transcript, so that last step is owed at the count, the commitments and the
openings; that the names read back is owed from the hearer's condition, as in the reading. -/
noncomputable def providerCodeLaw
    (a : ProviderTable v ByteArray (Seed lineWidth lineCapacity) A D)
    [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (valid : a.assembly.valid = true)
    (lineFound : v.operationInScope? (hash lineWidth lineCapacity).key =
      some (hash lineWidth lineCapacity))
    (lineServed : a.lineService = Ideal.Recipe.oracle a.lineName a.lineCharge
      [port lineWidth lineCapacity] (linePort a.library.interpretation lineFound))
    (lineSupplied : QuodLibrary.Transport.entry a.library.carrier lineWidth lineCapacity ∈
      a.library.units)
    (code : CommitmentCode) {Payload : OracleLabel → Type}
    (C : Hashed.Checking A D (List UInt8) OracleLabel (QueryPosition a.library.interpretation)
      (AnswerOf a.library.interpretation) Payload)
    (prover : Hashed.Prover A D (List UInt8) OracleLabel (QueryPosition a.library.interpretation)
      Payload (CoinOf a.library.interpretation))
    (purpose : List UInt8) (profile handles openings : Nat)
    (signature : DescriptionSignature) (hearer decision : Resolved) (kind : KindDecl)
    (item : Ty) (length : Nat) (shaped : vectorKind? kind = some (item, length))
    (share : CommitmentShare a code C ⟨kind.key, [], []⟩)
    (itemIs : item.eval [] [] [] = share.itemG)
    (verify : Resolved)
    (inHand : providerInHand code purpose profile lineWidth lineCapacity handles openings
      signature hearer decision kind item length = some verify)
    (checked : verify.checked v = true)
    (naturals : List Nat) (counted : naturals.length = signature.naturals) (claim : GroundTy)
    (typed : signature.claim.eval naturals [] [] = claim)
    (claimData : claim.isData = true) (hearerChecked : hearer.checked v = true)
    (hearerPlain : hearer.makesNoHandle = true)
    (line : Line (List UInt8 × El a.library.interpretation.carrier claim) (List UInt8) ByteArray)
    (writes : line.write = taggedLine a.library.interpretation
      (providerRoot code purpose profile lineWidth lineCapacity handles openings signature
        hearer decision kind item length) profile naturals claim)
    (kindAt : El a.library.interpretation.carrier claim →
      List (Heard (List UInt8) OracleLabel (Name OracleLabel)) → Option (Option OracleLabel))
    (kinds : (namesOf a.library.interpretation profile hearer decision naturals
      claim).KindsByPlace kindAt)
    (bounded : ∀ stated, ((namesOf a.library.interpretation profile hearer decision naturals
      claim).hearing stated).HandlesAtMost handles)
    (canonical : a.library.interpretation.formats.canonical profile) :
    ProviderCodeLaw a (C.provider prover)
      (heardBack a.library.interpretation share.comBack share.openedBack ⟨kind.key, [], []⟩)
      (openingsAt ⟨kind.key, [], []⟩ openings) profile hearer decision
      (hearingUnder code (Deployment.codeVocabulary decision) signature hearer
        (receiptOf code (Deployment.codeVocabulary decision) handles openings kind) handles
        openings)
      (verdictUnder code (Deployment.codeVocabulary decision) signature
        (decidingUnder code (Deployment.codeVocabulary decision) signature decision
          (answersOf code (Deployment.codeVocabulary decision) handles openings kind item
            length) handles openings)
        handles openings)
      verify naturals claim line := sorry

end

end QuodLibrary.Provider
