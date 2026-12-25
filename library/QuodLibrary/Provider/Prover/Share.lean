module

public import QuodLibrary.Provider.Share
public import QuodLibrary.Provider.Prover.Datum
public import Demonstrandum.Theory.Provider.Opener

/-!
# What a commitment supplies to the law of the provider's prover

The prover of a provider is written once over a commitment's three programs
(`ProverPrograms`): what the prover keeps of a vector, the commitment of what is kept, and the
openings at the positions asked. The law of that prover (`ProverAccepts`) is stated once, for
every commitment.

**The prover's share of a commitment** (`ProverShare`) is what ties the three programs to the
commitment's opener in the theory (`Demonstrandum.Hashed.Opener`), beside the share of the
verifier's side (`CommitmentShare`), and all that the law reads of a commitment's prover:

* the ground type of what is kept, and what a value of it is in the theory;
* the payload that a vector of code is in the theory, and the law that the item of a vector at a
  position is what the theory reads of the payload there;
* the chunk of a commitment, as the format writes it;
* the law of `keep`: under any handler that answers the hash's operations as a function of the
  hash, the program gives a value whose commitment and reading are what the opener commits to
  at that function;
* the law of `root`: the commitment of what is kept;
* the law of `openAsked`: at the positions asked, a position at each place below their count
  and none after, as the record keeps them, the program gives openings that read as what the
  opener says at those positions and the bound.

It holds no statement about the provider's wrapper, the record, the line or the world.

SKELETON: real for the definitions. Of the programs of the binary hash tree, the laws of `root`, of
the chunk and of the reading are in `QuodLibrary.Tree.Prover.Kept`, the law of `openAsked` is in
`QuodLibrary.Tree.Prover.Opening`, and the law of `keep` is not stated.
-/

namespace QuodLibrary.Provider

open Quod.Datum Demonstrandum OracleSpec OracleComp QuodLibrary.Transport

@[expose] public section

section Share

variable {v : Vocabulary} {X Seed A D : Type} [DecidableEq X] [SampleableType Seed]
  [DecidableEq A] [SampleableType D]

/-- **The positions asked at a handle, as the record keeps them**: a position at each place
below their count, and none after. -/
def recordedSlots (I : Interpretation v) (label : OracleLabel) (openings : Nat)
    (positions : List (PositionOf I label)) :
    El I.carrier (.sequence openings fun _ => .variant [.tuple [], label.index v]) :=
  fun place =>
    match positions[place.val]? with
    | some position => (.inr (.inl position) : Unit ⊕ (PositionOf I label ⊕ Empty))
    | none => .inl ()

/-- **What a commitment supplies for the law of the provider's prover**, at a table whose
second service is the commitment's hash, at the commitment's programs, at its verifier's side
and its opener in the theory, at a label, a profile of the formats, the length of the label's
vectors and the bound of the openings of a handle, beside the share of the verifier's side. -/
structure ProverShare (a : ProviderTable v X Seed A D) (code : ProverPrograms)
    {Payload : OracleLabel → Type}
    (C : Hashed.Checking A D (List UInt8) OracleLabel (QueryPosition a.library.interpretation)
      (AnswerOf a.library.interpretation) Payload)
    (opener : Hashed.Opener A D (List UInt8) OracleLabel Payload) (label : OracleLabel)
    (profile length openings : Nat)
    (share : CommitmentShare a code.toCommitmentCode C label) where
  /-- The ground type of what the prover keeps of a vector. -/
  keptG : GroundTy
  /-- The type of what is kept evaluates to it, whatever the naturals. -/
  kept_eval : ∀ naturals families indices, code.kept.eval naturals families indices = keptG
  /-- The static values of the three programs. -/
  sizes : List Nat
  /-- The static sizes evaluate to them. -/
  sized : ∀ naturals indices, code.proverStatics.mapM (sized naturals indices) = .ok sizes
  /-- What a value kept is in the theory. -/
  readKept : El a.library.interpretation.carrier keptG → opener.Kept label
  /-- The payload of the theory that a vector of code is. -/
  payloadOf : Val a.library.interpretation.carrier → Payload label
  /-- The chunk of a commitment. -/
  chunkOf : D → List UInt8
  /-- The chunk of a commitment of code is what the format writes of it. -/
  chunk_law : ∀ com : El a.library.interpretation.carrier share.comG,
    chunkOf (share.readCom com) =
      writeValue a.library.interpretation.formats profile share.comG com
  /-- The item of a vector at a position is what the theory reads of its payload there. -/
  read_law : ∀ (vector : El a.library.interpretation.carrier
        (.sequence length fun _ => share.itemG))
      (position : QueryPosition a.library.interpretation label),
    a.library.interpretation.apply Core.sequenceItem.key (Statics.ofTypes [length] [share.itemG])
        [encode a.library.interpretation.carrier _ vector,
          encode a.library.interpretation.carrier (label.index v) position.val] =
      .ok (encode a.library.interpretation.carrier (label.answer v)
        (C.read label (payloadOf (encode a.library.interpretation.carrier _ vector)) position))
  /-- The commitment of what is kept. -/
  rooted : El a.library.interpretation.carrier keptG →
    El a.library.interpretation.carrier share.comG
  /-- Under a handler that answers the operations of the hash as a function of the hash,
  `keep` at a vector gives a value kept whose commitment and reading are what the opener
  commits to at the vector's payload, at that function. -/
  keep_law : ∀ (answers : QueryImpl (A →ₒ D) Id)
      (handler : QueryImpl (signature a.library.interpretation) Option),
    (∀ asked, simulateQ handler
        (cast (a.hashPort.project ⟨share.asks asked, share.asks_within asked⟩).property.symm <$>
          perform (share.asks asked)) = some (answers asked)) →
    ∀ vector : El a.library.interpretation.carrier (.sequence length fun _ => share.itemG),
      ∃ kept : El a.library.interpretation.carrier keptG,
        simulateQ handler
            (meaning a.library.interpretation code.keep sizes
              [encode a.library.interpretation.carrier _ vector]) =
          some (encode a.library.interpretation.carrier keptG kept) ∧
        (share.readCom (rooted kept), readKept kept) =
          (simulateQ answers (opener.commit label
            (payloadOf (encode a.library.interpretation.carrier _ vector)))).run
  /-- `root` gives the commitment of what is kept, and performs nothing. -/
  root_law : ∀ kept : El a.library.interpretation.carrier keptG,
    meaning a.library.interpretation code.root sizes
        [encode a.library.interpretation.carrier keptG kept] =
      pure (encode a.library.interpretation.carrier share.comG (rooted kept))
  /-- The openings that the prover says of a vector and what is kept, at positions asked. -/
  said : El a.library.interpretation.carrier (.sequence length fun _ => share.itemG) →
    El a.library.interpretation.carrier keptG →
    List (QueryPosition a.library.interpretation label) →
    El a.library.interpretation.carrier
      (.sequence openings fun _ => .tuple (.nat :: share.itemG :: share.more))
  /-- `openAsked` gives those openings at the positions as the record keeps them, and performs
  nothing. -/
  open_law : ∀ (vector : El a.library.interpretation.carrier
        (.sequence length fun _ => share.itemG))
      (kept : El a.library.interpretation.carrier keptG)
      (positions : List (QueryPosition a.library.interpretation label)),
    positions.length ≤ openings →
    meaning a.library.interpretation code.openAsked sizes
        [encode a.library.interpretation.carrier _ vector,
          encode a.library.interpretation.carrier keptG kept,
          encode a.library.interpretation.carrier _
            (recordedSlots a.library.interpretation label openings (positions.map (·.val)))] =
      pure (encode a.library.interpretation.carrier _ (said vector kept positions))
  /-- The openings said read as what the opener says of the vector's payload and the reading
  of what is kept, at the bound and the indices of the positions asked. -/
  said_read : ∀ (vector : El a.library.interpretation.carrier
        (.sequence length fun _ => share.itemG))
      (kept : El a.library.interpretation.carrier keptG)
      (positions : List (QueryPosition a.library.interpretation label)),
    positions.length ≤ openings →
    (List.ofFn (said vector kept positions)).map share.readOpened =
      opener.said label (payloadOf (encode a.library.interpretation.carrier _ vector))
        (readKept kept) openings (positions.map (C.index label))

end Share

end

end QuodLibrary.Provider
