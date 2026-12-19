module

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
the line's unit, the library's vocabulary holds the vocabulary of the decision's code, and the
hearing under the receipt asks only `receive` and `coin`, from its check
(`QuodLibraryTests.Provider.Line.under_only`).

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
    inHand_some Verdict.held [] rfl stated rfl submitted (under_only _) lineCache
    hashCache).trans ?_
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

-- Control: bytes that are no chunks are no acceptance, at every tag, claim and pair of caches.
example (tag : ByteArray) (claim : El L.carrier stated)
    (lineCache : (ByteArray →ₒ Seed 1 1).QueryCache)
    (hashCache : (Asked 1 →ₒ Digest 1).QueryCache) :
    (accepts <$> lawTable.model.runs inHand []
        (encodeAll L.carrier [.bytes, stated, .bytes] (tag, claim, ⟨#[9]⟩, ()))).run'
        (lawTable.state lineCache hashCache) = pure false :=
  inHand_accepts (tag, claim, ⟨#[9]⟩, ()) lineCache hashCache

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
