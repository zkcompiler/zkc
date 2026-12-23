module

public import QuodLibraryTests.Transport.Opening.Exact

/-! The stage under the handler that checks, read through the line's reader. `through` reads a
process through the reader at the cell `fetch` (`readWith`) from the chunks heard, the open block
and the chunks to come, and ends it by `readerEnd`: a rejection stays one (`refuse`), a value is
given where no chunk is left (`complete`), and `receive` reads the next chunk (`readNext`, `next`).
The coin opens a block at the cell and draws the position (`draw_next`); a process that `Passes` the
reader is performed as it is (`Passes.result`, `Passes.action`, `Passes.bind`, `through_bind`), and
the tests of both uses do (`Compatible`, `clear_ok`, `tree_ok`). So the stage read through the
reader reads a commitment, draws a position at the cell after its chunk and reads two occurrences
(`two`, `oneDraw`, `two_frames`, `framed`). Where the proof's bytes parse as frames, the verifier's
process is that reading (`submitted`, `guard_read`), and so is the verifier's wrapper run by `eval`
at either use (`source_tree`, `source_clear`). -/

@[expose] public section

/-! ## Reading a framed proof through the line's reader -/

namespace QuodLibraryTests.Commitment.Premises.Finite.Stage

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibrary.Transport (lineDraw isChunked isChunked_eq lineCell lineInput)
open LineProof

variable (fetch : Chunks → Process J Cell)

/-- The line's reader at the profile 0, the line's draw at the width 1 and the capacity 1, and the
cell `fetch`. -/
abbrev readWith := lineReader J 0 (lineDraw J 1 1) fetch

/-- The process `p` read through `readWith` from the chunks heard `before`, the open block `block`
and the frames of `rest`, then ended by `readerEnd`, which rejects where a byte is left. -/
def through (p : Process J V) (before : Chunks) (block : Option (Cell × Nat)) (rest : Chunks) :
    Process J V :=
  (simulateQ (readWith fetch) p).run ⟨before, block, chunkFrames.write rest⟩ >>= readerEnd J

variable (before : Chunks) (block : Option (Cell × Nat)) (rest : Chunks)

/-- Read through the line's reader, a rejection is a rejection. -/
theorem refuse :
    through fetch (exit .reject) before block rest = exit .reject := by
  unfold through readWith
  erw [reader_exit, exit_bind]

/-- Read through the line's reader, a value is given where no chunk is left and rejected where one
is. -/
theorem complete (x : V) :
    through fetch (pure x) before block rest = if rest = [] then pure x else exit .reject := by
  simp only [through, simulateQ_pure, StateT.run_pure, pure_bind, readerEnd]
  have h : chunkFrames.write rest = [] ↔ rest = [] :=
    chunkFrames.write_injective.eq_iff (a := rest) (b := [])
  simp only [h]

/-- The reading of the next chunk at the type `ty`: it rejects where no chunk is left or the chunk
reads as none at the profile 0, and goes on with `k` at the value, the chunk and the chunks after
it. -/
def readNext {A : Type} (ty : GroundTy)
    (k : El J.carrier ty → List UInt8 → Chunks → Process J A) :
    Chunks → Process J A
  | [] => exit .reject
  | chunk :: more =>
    match chunkReader J 0 ty chunk with
    | none => exit .reject
    | some x => k x chunk more

/-- Read through the line's reader, receiving at an admitted type `ty` and then `k` is `readNext` at
`ty` over the chunks to come, going on with `k` at the value, read through the reader with the chunk
heard and no block open. -/
theorem next (ty : GroundTy) (admitted : admits (jointAt 3) Core.receive [] [ty] = true)
    (k : El J.carrier ty → Process J V) :
    through fetch (receiveAt J ty >>= k) before block rest =
      readNext ty (fun x chunk more => through fetch (k x) (before ++ [chunk]) none more) rest := by
  rw [Checking.receive_known admitted]
  unfold through readWith
  erw [simulateQ_bind, StateT.run_bind, reader_op, bind_assoc]
  cases rest with
  | nil =>
    simp only [lineReader, StateT.run_mk, Binders.receiveAt, ↓reduceIte, Frames.write,
      Frames.next_nil, readNext]
    erw [exit_bind]
  | cons chunk rest =>
    simp only [lineReader, StateT.run_mk, Binders.receiveAt, ↓reduceIte, Frames.write,
      Frames.readsBack, readNext]
    cases h : chunkReader J 0 ty chunk <;> erw [h]
    · erw [exit_bind]
    · erw [pure_bind]

end QuodLibraryTests.Commitment.Premises.Finite.Stage

/-! ## A single draw and passthrough of ordinary operations -/

namespace QuodLibraryTests.Commitment.Premises.Finite.Stage

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibrary.Transport (lineDraw isChunked isChunked_eq lineCell lineInput)
open LineProof

variable (fetch : Chunks → Process J Cell)

/-- With no block open, the coin and then `k` read through the line's reader asks the cell at the
chunks heard; it rejects where the coin drawn from the seed is none, and is otherwise `k` at the
position read through the reader with the block of the seed open at the index 1. -/
theorem draw_next (before rest : Chunks) (k : Fin 3 → Process J V) :
    through fetch (perform toss >>= k) before none rest =
      (do
        let seed ← fetch before
        match drawing.draw 0 draw seed with
        | none => exit .reject
        | some p => through fetch (k p) before (some (seed,1)) rest) := by
  unfold through readWith
  erw [simulateQ_bind, StateT.run_bind, reader_op, lineReader_coin _ _ _ toss rfl,
    bind_assoc, bind_assoc]
  simp only [openBlock, bind_map_left]
  refine bind_congr (m := OracleComp (signature J)) fun seed => ?_
  have eq : drawAt J (lineDraw J 1 1) 0 toss.reply seed = drawing.draw 0 draw seed := rfl
  erw [eq]
  cases drawing.draw 0 draw seed
  · erw [exit_bind]
  · erw [pure_bind]

/-- The line's reader passes the process `p` through: at every state, `p` read through `readWith` is
`p` with the state unchanged. -/
def Passes {A : Type} (p : Process J A) :=
  ∀ s, (simulateQ (readWith fetch) p).run s = (fun y => (y,s)) <$> p

/-- A value passes the line's reader. -/
theorem Passes.result {A : Type} (y : A) : Passes fetch (pure y) := by
  intro s
  simp only [simulateQ_pure, StateT.run_pure, map_pure]

/-- An operation that is neither `receive` nor the coin passes the line's reader. -/
theorem Passes.action (op : Operation J)
    (other : op.declaration.key ≠ Core.receive.key) (silent : op.declaration.key ≠ Core.coin.key) :
    Passes fetch (perform op) := by
  intro s
  unfold readWith
  erw [reader_op]
  simp only [lineReader, StateT.run_mk, other, silent, ↓reduceIte]
  rfl

/-- A process that passes the line's reader, followed by continuations that pass it, passes it. -/
theorem Passes.bind {A B : Type} {p : Process J A} {k : A → Process J B}
    (first : Passes fetch p) (rest : ∀ y, Passes fetch (k y)) :
    Passes fetch (p >>= k) := by
  intro s
  erw [simulateQ_bind, StateT.run_bind, first, bind_map_left, map_bind]
  exact bind_congr fun x => rest x s

end QuodLibraryTests.Commitment.Premises.Finite.Stage

/-! ## Checking an opening does not consume a frame or draw a coin -/

namespace QuodLibraryTests.Commitment.Premises.Finite.Stage

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibrary.Transport (lineDraw isChunked isChunked_eq lineCell lineInput)
open LineProof

variable (fetch : Chunks → Process J Cell)

/-- Read through the line's reader, a process that passes it and then `k` is the process and then
each `k a` read through the reader at the same state. -/
theorem through_bind (before : Chunks) (block : Option (Cell × Nat)) (rest : Chunks)
    {A : Type} (p : Process J A) (ok : Passes fetch p) (k : A → Process J V) :
    through fetch (p >>= k) before block rest =
      (p >>= fun a => through fetch (k a) before block rest) := by
  unfold through
  erw [simulateQ_bind, StateT.run_bind, ok, bind_map_left, bind_assoc]

/-- The test `test` fits the line's reader: the type of the commitment and the type of an occurrence
at the label served are admitted for `receive`, and the test of every occurrence passes the
reader. -/
def Compatible {g : Grounds} (test : Occurrence J g → Process J Bool) : Prop :=
  admits (jointAt 3) Core.receive [] [g.com served] = true ∧
  admits (jointAt 3) Core.receive [] [g.occurrence (v := jointAt 3) served] = true ∧
  ∀ (c : Root g) p a, Passes fetch (test (item c p a))

/-- The test of the payload in the clear fits the line's reader. -/
theorem clear_ok : Compatible fetch Clear.test := by
  refine ⟨by decide +kernel, by decide +kernel, fun c p a => ?_⟩
  exact Passes.result fetch (Clear.matchesAt c p a.1)

/-- The test of the tree fits the line's reader. -/
theorem tree_ok : Compatible fetch Tree.test := by
  refine ⟨by decide +kernel, by decide +kernel, fun c p a => ?_⟩
  change Passes fetch (Tree.compareAt c p a.1 a.2.1)
  unfold Tree.compareAt
  have node (x y : Word) : Passes fetch (perform (Tree.node x y)) :=
    Passes.action fetch _ (by intro h; cases h) (by intro h; cases h)
  refine Passes.bind fetch (Passes.action fetch _ (by intro h; cases h)
    (by intro h; cases h)) fun low => ?_
  dsimp only
  split <;> refine Passes.bind fetch (node _ _) fun mid => ?_
  all_goals split <;> exact Passes.bind fetch (node _ _) fun _ => Passes.result _ _

end QuodLibraryTests.Commitment.Premises.Finite.Stage

/-! ## Parsing the two occurrences and the one sampled position -/

namespace QuodLibraryTests.Commitment.Premises.Finite.Stage

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibrary.Transport (lineDraw isChunked isChunked_eq lineCell lineInput)
open LineProof

variable (fetch : Chunks → Process J Cell)

variable {g : Grounds} (test : Occurrence J g → Process J Bool)

/-- The reading of two occurrences at the commitment `c` and the position `p`: each read from its
chunk and tested in turn, rejecting at the first that fails, and giving the claim where both pass
and no chunk is left. -/
def two (c : Root g) (p : Fin 3) : Chunks → Process J V :=
  readNext (g.occurrence (v := jointAt 3) served) fun a _ rest => do
    if ← test (item c p a) then
      readNext (g.occurrence (v := jointAt 3) served) (fun b _ last => do
        if ← test (item c p b) then
          if last = [] then pure stated else exit .reject
        else exit .reject) rest
    else exit .reject

/-- The reading of the stage at chunks: a commitment read from its chunk, the position drawn from
the seed of the cell at that chunk, and then `two` at the commitment and the position. -/
noncomputable def oneDraw : Chunks → Process J V :=
  readNext (g.com served) fun c msg more => do
    let seed ← fetch [msg]
    match drawing.draw 0 draw seed with
    | none => exit .reject
    | some p => two test c p more

variable (compatible : Compatible fetch test)

include compatible in
/-- Where the test fits the line's reader, `examine` at `c` and `p` read through the reader at any
state is `two` at `c`, `p` and the chunks to come. -/
theorem two_frames (before : Chunks) (block : Option (Cell × Nat)) (rest : Chunks)
    (c : Root g) (p : Fin 3) :
    through fetch (examine test c p) before block rest = two test c p rest := by
  unfold examine two
  rw [next fetch _ _ _ _ compatible.2.1]
  congr 1
  funext a msg more
  rw [through_bind fetch _ _ _ _ (compatible.2.2 c p a)]
  refine bind_congr (m := OracleComp (signature J)) fun ok => ?_
  cases ok
  · exact refuse fetch _ _ _
  simp only [↓reduceIte]
  rw [next fetch _ _ _ _ compatible.2.1]
  congr 1
  funext b msg last
  rw [through_bind fetch _ _ _ _ (compatible.2.2 c p b)]
  refine bind_congr (m := OracleComp (signature J)) fun good => ?_
  cases good
  · exact refuse fetch _ _ _
  · exact complete fetch _ _ _ _

include compatible in
/-- **The stage read through the line's reader is `oneDraw`**: where the test fits the reader, the
hearing and then the decision under the handler that checks from the empty table, read through the
reader from no chunk heard and no block open, is `oneDraw` at the chunks. -/
theorem framed (rest : Chunks) :
    through fetch (during test (hear >>= ask) []) [] none rest = oneDraw fetch test rest := by
  rw [normal, next fetch _ _ _ _ compatible.1, oneDraw]
  congr 1
  funext c msg more
  erw [draw_next]
  refine bind_congr (m := OracleComp (signature J)) fun seed => ?_
  cases drawing.draw 0 draw seed with
  | none => rfl
  | some p => exact two_frames fetch test compatible _ _ _ c p

end QuodLibraryTests.Commitment.Premises.Finite.Stage

/-! ## The byte guard and the finite checked stage -/

namespace QuodLibraryTests.Commitment.Premises.Finite.Stage

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibrary.Transport (lineDraw isChunked isChunked_eq lineCell lineInput)
open LineProof

/-- The line's cell at the root of `Run` and the input of the submission's tag and claim, at the
profile 0 and no naturals. -/
def cellQuery (submission : Submitted) :=
  lineCell J install.admitted Run.root.data.toList
    (lineInput J 0 [] claim submission.1 submission.2.1)

/-- The stage at a submission: `oneDraw` at the cell of the submission and the chunks where the
bytes of the proof parse as frames, and a rejection where they do not. -/
noncomputable def submitted {g : Grounds} (test : Occurrence J g → Process J Bool)
    (submission : Submitted) : Process J V :=
  match chunkFrames.parse submission.2.2.1.data.toList with
  | none => exit .reject
  | some said => oneDraw (cellQuery submission) test said

/-- Where the test fits the line's reader at the cell of the submission, the verifier's process at
that cell, the grounds `g`, the test, and the hearer and the decision at the submission's claim, at
the bytes of the proof, is `submitted`. -/
theorem guard_read {g : Grounds} (test : Occurrence J g → Process J Bool)
    (submission : Submitted) (ok : Compatible (cellQuery submission) test) :
    QuodLibrary.Transport.verifierProcess J 0 (lineDraw J 1 1) (cellQuery submission) g test
      (meaning J (hearerAt 3) [] [encode J.carrier claim submission.2.1])
      (fun v => meaning J (decisionAt 3 2) [] [encode J.carrier claim submission.2.1, v])
      submission.2.2.1.data.toList = submitted test submission := by
  have unit : submission.2.1 = () := Subsingleton.elim (α := Unit) _ _
  rw [unit]
  unfold QuodLibrary.Transport.verifierProcess submitted
  rw [isChunked_eq]
  cases parsed : chunkFrames.parse submission.2.2.1.data.toList with
  | none => rfl
  | some said =>
    rw [← chunkFrames.write_of_parse parsed]
    exact framed (cellQuery submission) test ok said

/-- **The verifier's run at the tree is `submitted`**: at every submission, the verifier's wrapper
`Run.verifier` at the uses of the tree, run by `eval` with the claim stated by default, is
`submitted` at the tree's test. -/
theorem source_tree (submission : Submitted) :
    Run.verifier Run.uses {} [] (encodeAll J.carrier _ submission) =
      submitted Tree.test submission :=
  (Tree.lineForm submission).trans (guard_read _ submission (tree_ok _))

/-- **The verifier's run in the clear is `submitted`**: at every submission, the verifier's wrapper
`Run.verifier` at the uses `Run.clear`, run by `eval` with the claim stated by default, is
`submitted` at the test of the payload in the clear. -/
theorem source_clear (submission : Submitted) :
    Run.verifier Run.clear {} [] (encodeAll J.carrier _ submission) =
      submitted Clear.test submission :=
  (Clear.lineForm submission).trans (guard_read _ submission (clear_ok _))

end QuodLibraryTests.Commitment.Premises.Finite.Stage

end
