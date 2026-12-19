module

public import QuodLibraryTests.Provider.Hearing
public import QuodLibraryTests.Provider.Line
public import QuodLibraryTests.Provider.Verdict
public import QuodLibrary.Provider.InHand

/-!
# The verifier in hand of the tree's test as the line's process and then the checks

The instances of `QuodLibrary.Provider.providerInHand_accepts` and of
`QuodLibrary.Provider.CommitmentShare.decided_checked` at the table of the line's hash and the
tree's hash (`lawTable`) and at the verifier in hand of the tree's test (`inHand`), which the
reader gives at the pair with one handle of two openings.

At every tag, claim and proof and every pair of caches, the run of the verifier in hand accepts
as the hearing under the receipt replayed over the chunks of the proof at the line's random
function, and then the decision under the answers and the code that follows it, run in the
model's world (`inHand_accepts`). Its premises are met there: the table is valid and supplies
the line's unit, and the verifier in hand is checked (`inHand_checked`), which gives that the
library's vocabulary holds the vocabulary of the decision's code and that the hearing under
the receipt asks only `receive` and `coin`.

The names of the transcript (`heard_named`), the instance of
`QuodLibrary.Provider.CommitmentShare.inHand_named`: the test's hearer is checked and makes no
handle, so the hearing on typed states of it names only handles that its state counts, at
every claim and every reply.

On typed states (`inHand_typed`), the instance of
`QuodLibrary.Provider.CommitmentShare.inHand_accepts` at the tree's share: the run accepts as
the named hearing of the test's hearer replayed over the chunks, and then, at the transcript
and the filled state that the replay gives, the test's decision with its queries answered from
the state and the checks of the state.

The hearing of wire messages (`QuodLibrary.Provider.CommitmentShare.inHand_wire`) of the
test's hearing under the receipt, at the tree's provider at any prover's side, is the named
hearing of the test's hearer over chunks, read back at the share's readers.

At what the hearing gives, a transcript with a typed state written, the decision under the
answers and the code that follows it, in the environment of the verifier in hand, are the
stage's decision under the answers at the state and then the checks of the state.

The controls: at bytes that are no chunks the run accepts at no pair of caches; at one natural,
where the stage has none, the verifier in hand is a fault.
-/

namespace QuodLibraryTests.Provider.InHand

open Quod.Datum Quod.Datum.Binders Demonstrandum QuodLibrary.Tree QuodLibrary.Provider
open QuodLibrary.Transport OracleSpec OracleComp
open QuodLibraryTests.Tree.Provider QuodLibraryTests.Provider.Line
open QuodLibraryTests.Provider.Answers QuodLibraryTests.Provider.Receipt
open QuodLibraryTests.Provider.Handlers

public section

/-- The verifier in hand of the tree's test is checked. -/
theorem inHand_checked : inHand.checked joint = true := by decide +kernel

/-- **The acceptance of the tree test's verifier in hand**, at every tag, claim and proof and
every pair of caches. -/
theorem inHand_accepts (submitted : ElAll L.carrier [.bytes, stated, .bytes])
    (lineCache : (ByteArray →ₒ Seed 1 1).QueryCache)
    (hashCache : (Asked 1 →ₒ Digest 1).QueryCache) :
    (accepts <$> lawTable.model.runs inHand [] (encodeAll L.carrier _ submitted)).run'
        (lawTable.state lineCache hashCache) =
      match chunkFrames.parse submitted.2.2.1.data.toList with
      | none => pure false
      | some heard =>
        (replay (lineDraw L 1 1)
          (fun before => (ByteArray →ₒ Seed 1 1).randomOracle
            ⟨(addressCell (providerRoot pairCode [] 0 1 1 1 2 stage hearer
              QuodLibraryTests.Tree.Provider.decision pair .nat 2).data.toList
              (lineInput L 0 [] stated submitted.1 submitted.2.1) before).toArray⟩)
          (hearingOfBy L (chunkReader L 0)
            (meaning L under [] [encode L.carrier stated submitted.2.1])) [] heard).run
          lineCache >>=
          fun answer =>
            match answer.1 with
            | none => pure false
            | some read =>
              (accepts <$> Execution.run lawTable.model.services
                (meaning L Verdict.deciding [] [encode L.carrier stated submitted.2.1, read.2] >>=
                  fun decided =>
                    (checkedAfter stage.output pairCode.com pairCode.opening pairCode.statics 1
                      2 decided).run L
                      (inHandEnvironment pairCode L [] 0 1 1 1 2 stage hearer
                        QuodLibraryTests.Tree.Provider.decision pair .nat 2) [] [])).run'
                (lawTable.state answer.2 hashCache) := by
  refine (providerInHand_accepts pairCode lawTable lawTableValid lawHash rfl (List.Mem.head _)
    [] 0 1 2 stage hearer QuodLibraryTests.Tree.Provider.decision pair .nat 2 inHand
    inHand_some inHand_checked [] rfl stated rfl submitted lineCache hashCache).trans ?_
  -- The two statements differ by the names of the test: the library, the hearing under the
  -- receipt and the decision under the answers.
  cases chunkFrames.parse submitted.2.2.1.data.toList with
  | none => rfl
  | some heard =>
    dsimp only
    congr 1
    funext answer
    rcases answer with ⟨_ | read, after⟩
    · rfl
    · dsimp only
      congr 4

/-- The test's hearer is checked. -/
theorem hearer_checked : hearer.checked joint = true := by decide +kernel

/-- The test's hearer makes no handle itself. -/
theorem hearer_plain : hearer.makesNoHandle = true := by decide +kernel

/-- **The hearing on typed states of the test's hearer names only handles that its state
counts**, at every claim and every reply. -/
theorem heard_named (claim : El L.carrier stated) :
    ∀ heard ∈ support (typedHearing (comG := pairShare.comG) (itemG := pairShare.itemG)
      (more := pairShare.more) (handles := 1) (openings := 2) pair.key
      (meaning L hearer [] [encode L.carrier stated claim])), Named heard :=
  pairShare.inHand_named [] 0 1 2 stage hearer QuodLibraryTests.Tree.Provider.decision .nat 2
    inHand inHand_some inHand_checked hearer_checked hearer_plain [] rfl stated rfl claim

/-- **The acceptance of the tree test's verifier in hand, on typed states**, at every tag,
claim and proof and every pair of caches. -/
theorem inHand_typed (submitted : ElAll L.carrier [.bytes, stated, .bytes])
    (lineCache : (ByteArray →ₒ Seed 1 1).QueryCache)
    (hashCache : (Asked 1 →ₒ Digest 1).QueryCache) :
    (accepts <$> lawTable.model.runs inHand [] (encodeAll L.carrier _ submitted)).run'
        (lawTable.state lineCache hashCache) =
      match chunkFrames.parse submitted.2.2.1.data.toList with
      | none => pure false
      | some heard =>
        (replay (lineDraw L 1 1)
          (fun before => (ByteArray →ₒ Seed 1 1).randomOracle
            ⟨(addressCell (providerRoot pairCode [] 0 1 1 1 2 stage hearer
              QuodLibraryTests.Tree.Provider.decision pair .nat 2).data.toList
              (lineInput L 0 [] stated submitted.1 submitted.2.1) before).toArray⟩)
          (hearingOfBy L (chunkReader L 0)
            (namedHearing pair.key (meaning L hearer [] [encode L.carrier stated submitted.2.1])
              (heard_named submitted.2.1))) [] heard).run
          lineCache >>=
          fun answer =>
            match answer.1 with
            | none => pure false
            | some read =>
              (accepts <$> Execution.run lawTable.model.services
                (simulateQ (answersAt pairShare.agree pair.key read.2.val.2.val)
                    (meaning L QuodLibraryTests.Tree.Provider.decision []
                      [encode L.carrier stated submitted.2.1, read.2.val.1]) >>= fun out =>
                  stateChecks pairShare.checks read.2.val.2.val >>= fun _ => pure out)).run'
                (lawTable.state answer.2 hashCache) := by
  refine (pairShare.inHand_accepts lawTableValid lawHash rfl (List.Mem.head _) [] 0 1 2 stage
    hearer QuodLibraryTests.Tree.Provider.decision .nat 2 pairShaped inHand inHand_some
    inHand_checked [] rfl stated rfl submitted (heard_named submitted.2.1) lineCache
    hashCache).trans ?_
  -- The two statements differ by the test's name of the library.
  cases chunkFrames.parse submitted.2.2.1.data.toList with
  | none => rfl
  | some heard =>
    dsimp only
    congr 1
    funext answer
    rcases answer with ⟨_ | read, after⟩
    · rfl
    · rfl

-- The hearing of wire messages of the test's hearing under the receipt, at the tree's provider
-- at any prover's side and any verdict, is the named hearing of the test's hearer over chunks,
-- read back at the share's readers: at every claim.
example (prover : Hashed.Prover (Asked 1) (Digest 1) (List UInt8) OracleLabel (QueryPosition L)
      _ (CoinOf L))
    (verdict : Resolved) (claim : El L.carrier stated) :
    wireHearing lawTable
        ((treeChecking (chunkOpenings 1) (treeLayout L 0)).provider prover)
        (QuodLibrary.Provider.heardBack L pairShare.comBack pairShare.openedBack
          ⟨pair.key, [], []⟩) 0 under verdict [] stated claim =
      (hearingOfBy L (chunkReader L 0)
        (namedHearing pair.key (meaning L hearer [] [encode L.carrier stated claim])
          (heard_named claim))).map
        fun heard => readBack pairShare.readCom pairShare.readOpened ⟨pair.key, [], []⟩
          heard.val := by
  obtain ⟨handler, installed⟩ := receiptOf_installed L pairCode joint 1 2 pair
    (by decide +kernel)
  exact pairShare.inHand_wire prover joint stage hearer verdict 0 1 2 Verdict.held [] rfl
    installed stated claim (heard_named claim)

-- Control: bytes that are no chunks are no acceptance, at every tag, claim and pair of caches.
example (tag : ByteArray) (claim : El L.carrier stated)
    (lineCache : (ByteArray →ₒ Seed 1 1).QueryCache)
    (hashCache : (Asked 1 →ₒ Digest 1).QueryCache) :
    (accepts <$> lawTable.model.runs inHand []
        (encodeAll L.carrier [.bytes, stated, .bytes] (tag, claim, ⟨#[9]⟩, ()))).run'
        (lawTable.state lineCache hashCache) = pure false :=
  inHand_accepts (tag, claim, ⟨#[9]⟩, ()) lineCache hashCache

-- The same control on typed states.
example (tag : ByteArray) (claim : El L.carrier stated)
    (lineCache : (ByteArray →ₒ Seed 1 1).QueryCache)
    (hashCache : (Asked 1 →ₒ Digest 1).QueryCache) :
    (accepts <$> lawTable.model.runs inHand []
        (encodeAll L.carrier [.bytes, stated, .bytes] (tag, claim, ⟨#[9]⟩, ()))).run'
        (lawTable.state lineCache hashCache) = pure false :=
  inHand_typed (tag, claim, ⟨#[9]⟩, ()) lineCache hashCache

-- Control of the count of naturals: at one natural, where the stage has none, the verifier in
-- hand is a fault.
example (values : List (Val L.carrier)) : meaning L inHand [3] values = exit .fault :=
  meaning_miscounted L values _ (by decide +kernel)

-- At what the hearing gives, a transcript with a typed state written: the decision under the
-- answers and the code that follows it, in the environment of the verifier in hand, are the
-- stage's decision under the answers at the state, and then the checks of the state.
example (claim said : Val L.carrier)
    (state : El L.carrier (stateG pairShare.comG pairShare.itemG pairShare.more 1 2)) :
    (meaning L Verdict.deciding [] [claim, .tuple [said, encode L.carrier _ state]] >>=
      fun decided =>
        (checkedAfter stage.output pairCode.com pairCode.opening pairCode.statics 1 2
          decided).run L
          (inHandEnvironment pairCode L [] 0 1 1 1 2 stage hearer
            QuodLibraryTests.Tree.Provider.decision pair .nat 2) [] []) =
      simulateQ (answersAt pairShare.agree pair.key state)
          (meaning L QuodLibraryTests.Tree.Provider.decision [] [claim, said]) >>= fun out =>
        stateChecks pairShare.checks state >>= fun _ => pure out := by
  obtain ⟨handler, installed⟩ := answersOf_installed L pairCode joint 1 2 pair .nat 2
    (by decide +kernel)
  exact pairShare.decided_checked joint stage _ 1 2 .nat 2 pairShaped Verdict.held [] rfl
    installed _ claim said state

end

end QuodLibraryTests.Provider.InHand
