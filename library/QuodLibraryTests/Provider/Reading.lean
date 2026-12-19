module

public import QuodLibraryTests.Provider.Compared
public import QuodLibrary.Provider.Reading

/-!
# The positional reading at the tree test's verifier in hand

The instance of `QuodLibrary.Provider.CommitmentShare.reading` at the tree's share at the pair
and at the verifier in hand of the tree's test, where the test's hearer hears the commitment of
the pair first and then nothing more (`hearerKinds`) and at most one commitment: the hearing of
wire messages reads the compiled hearing of the tree's provider by position. The equation under
it (`QuodLibrary.Provider.CommitmentShare.wire_through`) is instanced at the same premises.

The reader of each place, at the kinds of the test's hearer: the named values of no chunk, of
one chunk and of two; the first chunk is read as a commitment of the pair and never as a
commitment of another label; a later chunk is read as an opening.

The control of the share's condition that a commitment's reader is one to one: at a reader of
commitments that forgets the commitment, two different chunks at the first place read as the
same message, so no reading by position is one to one there; at the reader that keeps it, the
two chunks read as two messages.

The rows of a list: the openings of two handles with two openings each; the control is a count
of rows past what the list holds.
-/

namespace QuodLibraryTests.Provider.Reading

open Quod.Datum Quod.Datum.Binders Demonstrandum QuodLibrary.Tree QuodLibrary.Provider
open QuodLibrary.Transport OracleSpec OracleComp
open QuodLibraryTests.Tree.Provider QuodLibraryTests.Provider.Line
open QuodLibraryTests.Provider.Answers QuodLibraryTests.Provider.Receipt
open QuodLibraryTests.Provider.Handlers QuodLibraryTests.Provider.Hearing
open QuodLibraryTests.Provider.InHand

attribute [local instance] lawCoins

-- The reading at the tree's share and the verifier in hand of the tree's test, at any prover's
-- side: the hearing of wire messages reads the compiled hearing by position.
noncomputable example
    (prover : Hashed.Prover (Asked 1) (Digest 1) (List UInt8) OracleLabel
      (QueryPosition lawTable.library.interpretation) _
      (CoinOf lawTable.library.interpretation)) :
    PositionalReading
      (wireHearing lawTable
        ((treeChecking (chunkOpenings 1) (treeLayout L 0)).provider prover)
        (QuodLibrary.Provider.heardBack L pairShare.comBack pairShare.openedBack
          ⟨pair.key, [], []⟩) 0
        (hearingUnder pairCode (Deployment.codeVocabulary
            QuodLibraryTests.Tree.Provider.decision) stage hearer
          (receiptOf pairCode (Deployment.codeVocabulary
            QuodLibraryTests.Tree.Provider.decision) 1 2 pair) 1 2)
        (verdictUnder pairCode (Deployment.codeVocabulary
            QuodLibraryTests.Tree.Provider.decision) stage
          (decidingUnder pairCode (Deployment.codeVocabulary
              QuodLibraryTests.Tree.Provider.decision) stage
            QuodLibraryTests.Tree.Provider.decision
            (answersOf pairCode (Deployment.codeVocabulary
              QuodLibraryTests.Tree.Provider.decision) 1 2 pair .nat 2) 1 2)
          1 2) [] stated)
      (compiledHearing lawTable
        ((treeChecking (chunkOpenings 1) (treeLayout L 0)).provider prover)
        (openingsAt ⟨pair.key, [], []⟩ 2) 0 hearer QuodLibraryTests.Tree.Provider.decision []
        stated) :=
  pairShare.reading prover [] 0 1 2 stage hearer QuodLibraryTests.Tree.Provider.decision .nat 2
    pairShaped inHand inHand_some inHand_checked hearer_checked hearer_plain [] rfl stated rfl
    rfl hearerKinds hearer_kinds hearer_handlesAtMost unwritten_canonical

-- The equation under it, at every claim: the hearing of wire messages is the compiled hearing
-- through the reader of each place.
example
    (prover : Hashed.Prover (Asked 1) (Digest 1) (List UInt8) OracleLabel
      (QueryPosition lawTable.library.interpretation) _
      (CoinOf lawTable.library.interpretation))
    (claim : El L.carrier stated) :
    wireHearing lawTable
        ((treeChecking (chunkOpenings 1) (treeLayout L 0)).provider prover)
        (QuodLibrary.Provider.heardBack L pairShare.comBack pairShare.openedBack
          ⟨pair.key, [], []⟩) 0
        (hearingUnder pairCode (Deployment.codeVocabulary
            QuodLibraryTests.Tree.Provider.decision) stage hearer
          (receiptOf pairCode (Deployment.codeVocabulary
            QuodLibraryTests.Tree.Provider.decision) 1 2 pair) 1 2)
        (verdictUnder pairCode (Deployment.codeVocabulary
            QuodLibraryTests.Tree.Provider.decision) stage
          (decidingUnder pairCode (Deployment.codeVocabulary
              QuodLibraryTests.Tree.Provider.decision) stage
            QuodLibraryTests.Tree.Provider.decision
            (answersOf pairCode (Deployment.codeVocabulary
              QuodLibraryTests.Tree.Provider.decision) 1 2 pair .nat 2) 1 2)
          1 2) [] stated claim =
      Hearing.through
        (readerAt L 0 pairShare.readCom pairShare.readOpened ⟨pair.key, [], []⟩
          (hearerKinds claim)) []
        (compiledHearing lawTable
          ((treeChecking (chunkOpenings 1) (treeLayout L 0)).provider prover)
          (openingsAt ⟨pair.key, [], []⟩ 2) 0 hearer QuodLibraryTests.Tree.Provider.decision []
          stated claim) :=
  pairShare.wire_through prover [] 0 1 2 stage hearer QuodLibraryTests.Tree.Provider.decision
    .nat 2 pairShaped inHand inHand_some inHand_checked hearer_checked hearer_plain [] rfl
    stated rfl rfl hearerKinds hearer_kinds hearer_handlesAtMost claim

/-! ## The reader of each place -/

-- The named values at the kinds of the test's hearer: none before a chunk, the handle of the
-- name zero after the first chunk, and the same after a second, since the hearer has ended.
example (claim : El L.carrier (stage.claim.eval [] [] [])) (first second : List UInt8) :
    namedPlace (hearerKinds claim) [] = [] ∧
      namedPlace (hearerKinds claim) [first] = [.oracle pairLabel 0] ∧
      namedPlace (hearerKinds claim) [first, second] = [.oracle pairLabel 0] :=
  ⟨rfl, rfl, rfl⟩

/-- A reader of commitments at naturals that keeps the commitment. -/
def keeping : El L.carrier .nat → Nat := fun com => com

/-- A reader of commitments at naturals that forgets the commitment. -/
def forgetting : El L.carrier .nat → Nat := fun _ => 0

/-- A reader of openings that reads nothing of an opening. -/
def noOpening : El L.carrier (openedG .nat []) → List UInt8 := fun _ => []

/-- The chunk of a natural. -/
def chunkOf (value : Nat) : List UInt8 := writeValue L.formats 0 .nat value

/-- The chunk of a natural is read as the natural. -/
theorem chunkOf_read (value : Nat) : chunkReader L 0 .nat (chunkOf value) = some value := by
  have back := nat_readsBack value
  change readValue L.formats 0 .nat (chunkOf value) = some (value, []) at back
  simp only [chunkReader, back]
  rfl

/-- The first place is of a commitment of the pair. -/
theorem first_kind (claim : El L.carrier (stage.claim.eval [] [] [])) :
    hearerKinds claim (namedPlace (hearerKinds claim) []) = some (some pairLabel) := rfl

-- At the first place the reader reads the chunk of a natural as a commitment of the pair, at
-- the reader that keeps the commitment.
example (claim : El L.carrier (stage.claim.eval [] [] [])) (value : Nat) :
    readerAt L 0 keeping noOpening pairLabel (hearerKinds claim) [] (chunkOf value) =
      some (.oracle pairLabel value) := by
  simp only [readerAt, first_kind, ↓reduceIte, chunkOf_read, keeping]
  rfl

/-- Another label than the pair's. -/
def otherLabel : OracleLabel := ⟨pair.key, [1], []⟩

-- Control of the label: a commitment of the pair is never read at a reader of another label.
example (claim : El L.carrier (stage.claim.eval [] [] [])) (value : Nat) :
    readerAt L 0 keeping noOpening otherLabel (hearerKinds claim) [] (chunkOf value) = none := by
  simp only [readerAt, first_kind, show ¬ pairLabel = otherLabel by decide, ↓reduceIte]

-- After the first chunk the hearer has ended: a chunk is read as an opening, and one that is
-- not exactly an opening is not read.
example (claim : El L.carrier (stage.claim.eval [] [] [])) (first said : List UInt8) :
    readerAt L 0 keeping noOpening pairLabel (hearerKinds claim) [first] said =
      ((chunkReader L 0 (openedG .nat []) said).map noOpening).map .plain :=
  readerAt_ended L 0 keeping noOpening pairLabel (hearerKinds claim) [first] rfl [] said

-- The reader that keeps the commitment reads two chunks at the first place as one message only
-- where they are one chunk.
example (claim : El L.carrier (stage.claim.eval [] [] [])) (said said' : List UInt8)
    (readOpened : El L.carrier (openedG .nat []) → List UInt8)
    (openedInjective : Function.Injective readOpened)
    (message : Heard (List UInt8) OracleLabel fun _ => Nat)
    (found : readerAt L 0 keeping readOpened pairLabel (hearerKinds claim) [] said =
      some message)
    (found' : readerAt L 0 keeping readOpened pairLabel (hearerKinds claim) [] said' =
      some message) : said = said' :=
  readerAt_oneToOne L 0 keeping readOpened pairLabel (hearerKinds claim) unwritten_canonical
    (fun _ _ same => same) openedInjective [] said said' message found found'

-- Control of the commitment's reader: at the reader that forgets the commitment, the chunks of
-- two naturals are two chunks that read as one message at the first place.
example (claim : El L.carrier (stage.claim.eval [] [] [])) :
    chunkOf 1 ≠ chunkOf 2 ∧
      readerAt L 0 forgetting noOpening pairLabel (hearerKinds claim) [] (chunkOf 1) =
        readerAt L 0 forgetting noOpening pairLabel (hearerKinds claim) [] (chunkOf 2) ∧
      readerAt L 0 forgetting noOpening pairLabel (hearerKinds claim) [] (chunkOf 1) =
        some (.oracle pairLabel 0) := by
  refine ⟨fun same => ?_, ?_, ?_⟩
  · have read := chunkOf_read 1
    rw [same, chunkOf_read] at read
    exact absurd (Option.some.inj read : (2 : Nat) = 1) (by decide)
  · simp only [readerAt, first_kind, ↓reduceIte, chunkOf_read, forgetting]
    rfl
  · simp only [readerAt, first_kind, ↓reduceIte, chunkOf_read, forgetting]
    rfl

/-! ## The rows of a list -/

-- The openings of two handles with two openings each, in rows.
example : rowsOf 2 2 [10, 11, 20, 21] = [[10, 11], [20, 21]] := rfl

-- Control of the count: a third row of a list of two rows holds nothing.
example : rowsOf 2 3 [10, 11, 20, 21] = [[10, 11], [20, 21], []] := rfl

-- A row by its place: the second row is the list from two on, to its length.
example : (rowsOf 2 2 [10, 11, 20, 21])[1]? = some [20, 21] :=
  rowsOf_getElem 2 2 [10, 11, 20, 21] 1 (by decide)

end QuodLibraryTests.Provider.Reading
