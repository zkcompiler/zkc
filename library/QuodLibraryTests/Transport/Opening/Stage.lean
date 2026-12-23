module

public import QuodLibraryTests.HashTree.Shares
public import QuodLibrary.Transport.Opening.Law
public import QuodLibraryTests.Clear.At
public import DemonstrandumTests.Support.KernelRfl

/-! The stage of the two uses, from typed inputs to the line. The families of the verifier and of
the sender begin with the claim's, and the sender's second is the witness's (`typed`, `three`,
`typedSender`, `five`); the inputs of the prover and of the verifier are `toProve` and `toVerify`,
and the bytes of each proof are chunks end to end (`Tree.framed`, `Clear.framed`, `brokenFrame`).
The programs of the stage perform only the interaction's and the kind's operations (`hears`,
`speaks`, `view_only`, `program`); the speaker at a claim and a witness gives a triple (`triple`)
and stands at a fault at a natural for the witness (`untyped`). The speaker and then the decision,
at the tree and at the payload in the clear, give `stated`, the table held and the path of the
proof where the coin is chosen, and nothing where no coin is (`Tree.runs`, `Tree.noCoin`,
`Clear.runs`, `Clear.noCoin`). The fixed functions with the line's hash (`withLine`) answer the
cell of a block with the seed of its bytes (`cells`), whose coins are the positions on the path
(`treeCoin`, `clearCoin`); each test decides validity there as well (`Tree.tested`,
`Clear.tested`), and the hearing and the decision, through checking and settling, perform only the
coin and `receive` (`Tree.answered`, `Clear.answered`).

With every end read as a rejection, the verifier's process under settling returns the statement at
the proof bytes (`Tree.accepts`, `Clear.accepts`, from `accepts_settled`) and does not at bytes with
a frame missing (`Tree.missing_frame`, `Clear.missing_frame`, from `missing_frame_settled` and
`rejected_at`); by `verifierProcess_stream`, that acceptance is the stream's (`Tree.streamed`,
`Clear.streamed`). -/

@[expose] public section

/-! ## Typed inputs and effect bounds for both wrappers -/

namespace QuodLibraryTests.Commitment.Premises

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)

/-- The ground type of the witness: a sequence of three naturals. -/
abbrev witness : GroundTy := .sequence 3 fun _ => .nat
/-- The family of the claim: the claim's type at every naturals. -/
abbrev unitTy : List Nat → GroundTy := fun _ => claim

/-- Three families of the claim. -/
def verifierFamilies := [unitTy, unitTy, unitTy]
/-- The families of the claim and of the witness, and three more of the claim. -/
def senderFamilies := [unitTy, fun _ => witness, unitTy, unitTy, unitTy]

/-- The first family of `verifierFamilies` is the claim's. -/
theorem typed : verifierFamilies.head? = some fun _ => claim := rfl
/-- `verifierFamilies` has three families. -/
theorem three : verifierFamilies.length = 3 := rfl
/-- The first two families of `senderFamilies` are the claim's and the witness's. -/
theorem typedSender : senderFamilies.take 2 = [fun _ => claim, fun _ => witness] := rfl
/-- `senderFamilies` has five families. -/
theorem five : senderFamilies.length = 5 := rfl

/-- The witness 5, 9, 4. -/
def known : El J.carrier witness := (show Vector from ![5,9,4])
/-- The prover's inputs: the empty tag, the claim and the witness `known`. -/
def toProve : ElAll J.carrier [.bytes, claim, witness] := (⟨#[]⟩, (), known, ())
/-- The verifier's inputs: the empty tag, the claim and the bytes of a proof. -/
def toVerify (proof : List UInt8) : ElAll J.carrier [.bytes, claim, .bytes] :=
  (⟨#[]⟩, (), ⟨proof.toArray⟩, ())

/-- The bytes of a proof at the tree: the chunks `[135, 1]`, `[4, 1, 35]` and `[4, 1, 35]`, each
after its length. -/
def Tree.proofBytes : List UInt8 := [2,135,1,3,4,1,35,3,4,1,35]
/-- The bytes of a proof at the payload in the clear: the chunks `[5, 9, 4]`, `[5]` and `[5]`, each
after its length. -/
def Clear.proofBytes : List UInt8 := [3,5,9,4,1,5,1,5]

/-- The bytes of the proof at the tree are chunks end to end. -/
theorem Tree.framed : QuodLibrary.Transport.isChunked Tree.proofBytes = true := by decide +kernel
/-- The bytes of the proof at the payload in the clear are chunks end to end. -/
theorem Clear.framed : QuodLibrary.Transport.isChunked Clear.proofBytes = true := by decide +kernel
/-- The bytes 2, 135 are not chunks end to end. -/
theorem brokenFrame : QuodLibrary.Transport.isChunked [2,135] = false := by decide +kernel

/-- The claim, the empty tuple, in the universal form. -/
abbrev stated := encode J.carrier claim ()
/-- The meaning of the hearer at three, at the claim. -/
abbrev hear := meaning J (hearerAt 3) [] [stated]
/-- The meaning of the decision that asks twice, at the claim and a view. -/
abbrev ask (view : Val J.carrier) := meaning J (decisionAt 3 2) [] [stated, view]

/-- At any claim, the hearer performs only the coin, `receive` and the kind's `receive`. -/
theorem hears (s : Val J.carrier) :
    Effects.Only [Core.coin.key, Core.receive.key, .ofKind Tag .receive]
      (meaning J (hearerAt 3) [] [s]) := by
  apply (hearer_only s).mono
  intro k h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  exact h.imp_right Or.inr

/-- Every key of the empty list is an operation of the speaking group itself. -/
theorem local_ : ([] : List OperationKey).all Apart = true := rfl

/-- At any claim and witness, the speaker performs only `send`, `getCoin` and the kind's `send`. -/
theorem speaks (s w : Val J.carrier) :
    Effects.Only [Core.send.key, Core.getCoin.key, .ofKind Tag .send]
      (meaning J (speakerAt 3) [] [s,w]) := by
  apply (speaker_only s w).mono
  intro k h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  exact Or.inr h.symm

set_option maxHeartbeats 1200000 in
/-- At a claim and a witness in the universal form, no path of the speaker ends with a fault, and
it gives a tuple of three items. -/
theorem triple (s : El J.carrier claim) (w : El J.carrier witness) :
    Safe J (fun _ => True) (fun value => ∃ items, value = Val.tuple items ∧ items.length = 3)
      (meaning J (speakerAt 3) [] [encode J.carrier claim s, encode J.carrier witness w]) := by
  exact ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨_, rfl, rfl⟩⟩⟩

/-- At the claim and the natural 0 as the witness, the speaker stands at a fault. -/
theorem untyped :
    exitAt (meaning J (speakerAt 3) [] [stated,.nat 0]) = some .fault := by kernel_rfl

/-- The view that the speaker gives at the claim and `known`. -/
abbrev say := givenView J <$>
  meaning J (speakerAt 3) [] [stated, encode J.carrier witness known]

/-- `say` performs only `send`, `getCoin` and the kind's `send`. -/
theorem view_only : Effects.Only [Core.send.key, Core.getCoin.key, .ofKind Tag .send] say :=
  (speaks _ _).map _

end QuodLibraryTests.Commitment.Premises

/-! ## Successful speaking runs with both repeated openings on the wire -/

namespace QuodLibraryTests.Commitment.Premises

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibraryTests.Transport.Opening.Refused (clearPrograms)
open QuodLibraryTests.VectorStage (digestOf)

/-- A path of chunks and coins of the stage. -/
abbrev Wire := Path (List UInt8) (CoinTypeOf (jointAt 3)) (CoinOf J)
/-- A chooser of coins: at a path and a coin type, a coin of the type or none. -/
abbrev Choose := Wire → (t : CoinTypeOf (jointAt 3)) → Option (CoinOf J t)

/-- The chooser of the position `p` at the coin type `draw`, and of none at any other type. -/
def choose (p : Fin 3) : Choose := fun _ t =>
  if h : draw = t then some (h ▸ (show CoinOf J draw from p)) else none

/-- What the speaker and then the decision say, from the empty path and the empty table: run
through the handler that commits at `programs` and said as chunks at the profile 0, with their own
operations answered by `fixed` and their coins chosen by `d`; the result and the path, or none. -/
def spoken (g : Grounds) (programs : Programs J g)
    (fixed : (op : Operation J) → Option (El J.carrier op.reply)) (d : Choose) :=
  Speaking.said (fixedAll J fixed) d (simulateQ (speakingChunks J 0)
    ((simulateQ (committing J g programs) (say >>= ask)).run [])) []

/-- `known`, written in the universal form and read back. -/
def readKnown : El J.carrier witness :=
  (decode J.carrier witness (encode J.carrier witness known)).get (by decide +kernel)

/-- `known` read back is `known`. -/
theorem readKnown_eq : readKnown = known := by
  funext i
  change Fin 3 at i
  fin_cases i <;> kernel_rfl

namespace Tree

/-- The table held after speaking at the tree: at the label served, `readKnown` and the rows of the
leaves 6, 10, 5 and 1 and of the nodes 35 and 23. -/
def recorded : Handles OracleLabel (SavedOf J g) :=
  [⟨served, ⟨readKnown, by decide +kernel⟩, rows (digestOf 6) (digestOf 10) (digestOf 5)
    (digestOf 1) (digestOf 35) (digestOf 23)⟩]

/-- The path at the tree: the chunk `[135, 1]`, the coin 2, and the chunk `[4, 1, 35]` twice. -/
def wire : Wire :=
  [.heard [135,1], .coin draw (show Fin 3 from 2), .heard [4,1,35], .heard [4,1,35]]

/-- At the tree, with the coin 2 chosen, the speaker and then the decision give `stated`, the table
`recorded` and the path `wire`. -/
theorem runs : spoken g programs fixed (choose 2) = some ((stated, recorded), wire) := by
  kernel_rfl

/-- At the tree, with no coin chosen, the speaker and then the decision say nothing. -/
theorem noCoin : spoken g programs fixed (fun _ _ => none) = none := by kernel_rfl

end Tree

namespace Clear

/-- The table held after speaking at the payload in the clear: at the label served, `readKnown`
and the empty tuple kept. -/
def recorded : Handles OracleLabel (SavedOf J g) :=
  [⟨served, ⟨readKnown, by decide +kernel⟩, ()⟩]

/-- The path at the payload in the clear: the chunk `[5, 9, 4]`, the coin 0, and the chunk `[5]`
twice. -/
def wire : Wire :=
  [.heard [5,9,4], .coin draw (show Fin 3 from 0), .heard [5], .heard [5]]

/-- At the payload in the clear, with the coin 0 chosen, the speaker and then the decision give
`stated`, the table `recorded` and the path `wire`. -/
theorem runs : spoken g clearPrograms fixed (choose 0) = some ((stated, recorded), wire) := by
  kernel_rfl

/-- At the payload in the clear, with no coin chosen, the speaker and then the decision say
nothing. -/
theorem noCoin : spoken g clearPrograms fixed (fun _ _ => none) = none := by kernel_rfl

end Clear

end QuodLibraryTests.Commitment.Premises

/-! ## Reading a line and verifying openings in the same fixed world -/

namespace QuodLibraryTests.Commitment.Premises

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibrary.Transport (Seed lineDraw linePort lineCell lineInput)
open scoped Classical

/-- A seed at the width 1 and the capacity 1. -/
abbrev Cell := Seed 1 1
/-- Fixed functions of the stage. -/
abbrev World := (op : Operation J) → Option (El J.carrier op.reply)
/-- The key of the line's hash at the width 1 and the capacity 1. -/
abbrev lineKeys := [(QuodLibrary.Transport.hash 1 1).key]
/-- The input of a run at the profile 0, no naturals, the claim and the empty tag. -/
abbrev line := lineInput J 0 [] claim ⟨#[]⟩ ()
/-- The cell of a block, for the reader, at the root of `Run` and the input `line`. -/
abbrev cell := lineCell J install.admitted Run.root.data.toList line
/-- The seed whose every byte is `cellByte` at the offset 2 of some bytes. -/
def seed (bytes : ByteArray) : Cell :=
  fun _ _ => ⟨QuodLibraryTests.cellByte 2 bytes.data.toList, Nat.mod_lt _ (by decide)⟩

/-- The seed of the cell of the root of `Run`, the input `line` and the chunks heard. -/
def seeds (before : Chunks) : Cell :=
  seed ⟨(addressCell Run.root.data.toList line before).toArray⟩

/-- The fixed functions with the line's hash: at the line's hash, the seed of the bytes that it is
asked at; `other` at any other operation. -/
def withLine (other : World) : World := fun op =>
  if h : within lineKeys op = true then
    let x := (linePort J (width := 1) (capacity := 1) rfl).project ⟨op,h⟩
    some (cast x.property (seed x.val))
  else other op

/-- Under settling at `withLine`, the cell of a block after some chunks is the seed `seeds` of the
chunks. -/
theorem cells (other : World) (before : Chunks) :
    simulateQ (settling J (withLine other)) (cell before) = pure (seeds before) := by
  kernel_rfl

/-- The coin `draw` at the slot 0 of the seed after the chunk `[135, 1]` is 2. -/
theorem treeCoin : lineDraw J 1 1 0 draw (seeds [[135,1]]) =
    some (show Fin 3 from 2) := by kernel_rfl

/-- The coin `draw` at the slot 0 of the seed after the chunk `[5, 9, 4]` is 0. -/
theorem clearCoin : lineDraw J 1 1 0 draw (seeds [[5,9,4]]) =
    some (show Fin 3 from 0) := by kernel_rfl

namespace Tree

/-- The test of the tree decides validity at the test functions also at the fixed functions
`fixed` with the line's hash. -/
theorem tested : Tests J g test (withLine fixed) (valid worldAt) := by
  intro a
  refine Eq.trans ?_ (tests a)
  obtain ⟨l, c, p, r, e⟩ := a
  obtain rfl := at_served c
  have eq (root : Word) (i : Fin 3) (x : Nat) (w : Siblings) :
      simulateQ (settling J (withLine fixed)) (compareAt root i x w) =
        simulateQ (settling J fixed) (compareAt root i x w) := by
    fin_cases i <;> kernel_rfl
  exact eq c p.val r e

end Tree

namespace Clear

/-- The test of the payload in the clear decides `valid` also at the fixed functions `fixed` with
the line's hash. -/
theorem tested : Tests J g test (withLine fixed) valid := by
  intro a
  refine Eq.trans ?_ (tests a)
  obtain ⟨l, c, p, r, e⟩ := a
  obtain rfl := at_served c
  simp only [test, simulateQ_pure]

end Clear

end QuodLibraryTests.Commitment.Premises

/-! ## Line effects and accepting executions with the repeated query -/

namespace QuodLibraryTests.Commitment.Premises

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibrary.Transport (lineDraw)
open CheckedEffects (remaining allowed keys)
open scoped Classical

/-- A process whose first node is an end is, with every end read as a rejection, the rejection. -/
theorem rejected_at {α : Type} {process : Process J α} {which : Ending}
    (stands : exitAt process = some which) : rejecting process = exit .reject := by
  induction process using OracleComp.inductionOn with
  | pure value => cases stands
  | query_bind asked next _ =>
    cases asked with
    | inl operation => cases stands
    | inr ending => exact rejecting_end_bind ending next

/-- The hearing and then the decision perform only what a stage of the kind `Tag` may perform. -/
theorem program : Effects.Only (allowed [Tag]) (hear >>= ask) := by
  apply Effects.Only.bind
  · exact (hears _).mono (List.subset_append_left ..)
  · exact fun view => (decision_only _ view).mono (List.subset_append_right ..)

namespace Tree

/-- **At the tree the stage settles to the line's operations**: the hearing and then the decision,
run through the handler that checks at the tree's test from the empty table and under settling at
`withLine fixed`, perform only the coin and `receive`. -/
theorem answered : Effects.Only keys
    (simulateQ (settling J (withLine fixed)) ((simulateQ (checking J g test)
      (hear >>= ask)).run [])) := remaining _ tested _ program _

/-- The verifier's process at a proof at the tree: the line's draw at the width 1 and the capacity
1, the cell `cell`, the grounds `g`, the test `test`, then the hearing and the decision. -/
abbrev process (proof : List UInt8) :=
  QuodLibrary.Transport.verifierProcess J 0 (lineDraw J 1 1) cell g test hear ask proof

/-- Settled at `withLine fixed`, the process at the tree's proof bytes returns the statement. -/
theorem accepts_settled : simulateQ (settling J (withLine fixed))
    (process proofBytes) = pure stated := by kernel_rfl

/-- **The verifier accepts the proof bytes**: under settling at `withLine fixed` and with every
end read as a rejection, the process at the tree's proof bytes returns the statement. -/
theorem accepts : rejecting (simulateQ (settling J (withLine fixed))
    (process proofBytes)) = pure stated := by
  rw [accepts_settled, rejecting_pure]

/-- Under settling at `withLine fixed`, the process at the bytes `[2,135,1,3,4,1,35]` stands at the
rejection. -/
theorem missing_frame_settled : exitAt (simulateQ (settling J (withLine fixed))
    (process [2,135,1,3,4,1,35])) = some .reject := by kernel_rfl

/-- **The verifier refuses a proof with a frame missing**: under settling at `withLine fixed` and
with every end read as a rejection, the process at the bytes `[2,135,1,3,4,1,35]` does not return
the statement. -/
theorem missing_frame : rejecting (simulateQ (settling J (withLine fixed))
    (process [2,135,1,3,4,1,35])) ≠ pure stated := by
  rw [rejected_at missing_frame_settled]
  intro returned
  cases congrArg exitAt returned


/-- **The verifier's acceptance at the tree's proof bytes is the stream's**: by
`verifierProcess_stream` at `accepts`, the stream of the line's draw at the cells `seeds`, reading
frames of chunks, through the checked hearing and the decision, returns the statement at the proof
bytes with some path and some table. -/
theorem streamed : ∃ path table, stream (m := Id) (lineDraw J 1 1) seeds chunkFrames.next
    (checkedHearing J 0 g test (withLine fixed) (hear >>= ask) []) [] none proofBytes =
      some (path, (stated, table)) :=
  (QuodLibrary.Transport.verifierProcess_stream J 0 (lineDraw J 1 1) cell seeds g test
    (withLine fixed) (cells fixed) hear ask proofBytes (by decide +kernel) answered stated).mp
    accepts

end Tree

namespace Clear

/-- **At the payload in the clear the stage settles to the line's operations**: the hearing and
then the decision, run through the handler that checks at the test of the payload in the clear from
the empty table and under settling at `withLine fixed`, perform only the coin and `receive`. -/
theorem answered : Effects.Only keys
    (simulateQ (settling J (withLine fixed)) ((simulateQ (checking J g test)
      (hear >>= ask)).run [])) := remaining _ tested _ program _

/-- The verifier's process at a proof at the payload in the clear: the line's draw at the width 1
and the capacity 1, the cell `cell`, the grounds `g`, the test `test`, then the hearing and the
decision. -/
abbrev process (proof : List UInt8) :=
  QuodLibrary.Transport.verifierProcess J 0 (lineDraw J 1 1) cell g test hear ask proof

/-- Under settling at `withLine fixed`, the process at the proof bytes in the clear returns the
statement. -/
theorem accepts_settled : simulateQ (settling J (withLine fixed))
    (process proofBytes) = pure stated := by kernel_rfl

/-- **The verifier accepts the proof bytes**: under settling at `withLine fixed` and with every
end read as a rejection, the process at the proof bytes in the clear returns the statement. -/
theorem accepts : rejecting (simulateQ (settling J (withLine fixed))
    (process proofBytes)) = pure stated := by
  rw [accepts_settled, rejecting_pure]

/-- Under settling at `withLine fixed`, the process at the bytes `[3,5,9,4,1,5]` stands at the
rejection. -/
theorem missing_frame_settled : exitAt (simulateQ (settling J (withLine fixed))
    (process [3,5,9,4,1,5])) = some .reject := by kernel_rfl

/-- **The verifier refuses a proof with a frame missing**: under settling at `withLine fixed` and
with every end read as a rejection, the process at the bytes `[3,5,9,4,1,5]` does not return the
statement. -/
theorem missing_frame : rejecting (simulateQ (settling J (withLine fixed))
    (process [3,5,9,4,1,5])) ≠ pure stated := by
  rw [rejected_at missing_frame_settled]
  intro returned
  cases congrArg exitAt returned


/-- **The verifier's acceptance at the proof bytes in the clear is the stream's**: by
`verifierProcess_stream` at `accepts`, the stream of the line's draw at the cells `seeds`, reading
frames of chunks, through the checked hearing and the decision, returns the statement at the proof
bytes with some path and some table. -/
theorem streamed : ∃ path table, stream (m := Id) (lineDraw J 1 1) seeds chunkFrames.next
    (checkedHearing J 0 g test (withLine fixed) (hear >>= ask) []) [] none proofBytes =
      some (path, (stated, table)) :=
  (QuodLibrary.Transport.verifierProcess_stream J 0 (lineDraw J 1 1) cell seeds g test
    (withLine fixed) (cells fixed) hear ask proofBytes (by decide +kernel) answered stated).mp
    accepts

end Clear

end QuodLibraryTests.Commitment.Premises

end
