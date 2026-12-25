module

public import Demonstrandum.Bridge.Line.Sampled
public import Demonstrandum.Bridge.Line.Speaker
public import Demonstrandum.Bridge.Opening.Committing
public import Demonstrandum.Bridge.Program.Samples
public import Demonstrandum.Theory.Transport.Seeds

/-!
# The writer of a proof at fixed answers

A program under the line says chunks and hears coins. Its wire at fixed answers
(`Saying.record`) is a run of the theory's speaker; the writer of a proof
(`Demonstrandum.lineWriter`) is the deployed handler, which keeps the chunks said and the block
of coins that is open, and asks a cell for the seed of each block.

`Saying.writer_record` joins the two, by one induction on the program: where the program's wire
ends at a result and a path, its own operations answered by fixed answers that answer no
interaction and its coins the line's draws at a function of seeds (`Saying.drawOn`), the writer
over the program, under the same answers with each cell settled at its seed, returns that result
with the chunks of the path and the block that is open after it (`Demonstrandum.blockOf`).
`Saying.writer_said` is the law from the start of a proof.

The direction is from the wire to the writer: a fact about what the theory's speaker says
becomes a fact about what the deployed sender writes.

SKELETON: real.
-/

@[expose] public section

namespace Demonstrandum.Opening.Saying

open Quod.Datum Demonstrandum OracleSpec OracleComp

variable {v : Vocabulary} {I : Interpretation v} {α β : Type}
  {profile : Nat} {fixed : (op : Operation I) → Option (El I.carrier op.reply)}

/-- The draw of the line at a path of the wire, at seeds. -/
def drawOn {Seed : Type}
    (draw : Nat → (type : CoinTypeOf v) → Seed → Option (CoinOf I type))
    (seeds : List (List UInt8) → Seed) : Draw I :=
  fun wire type => draw (Path.coinsSince wire) type (seeds (Path.messages wire))

/-- A chunk said and then a value: the value, with the chunk heard at the end of the path. -/
theorem said_say_pure {draw : Draw I} (chunk : List UInt8) (reply : β) (s : Wire I) :
    Speaking.said (fixedAll I fixed) draw
      (Speaking.say chunk >>= fun _ => (pure reply : Speaking (signature I) _ _ β)) s =
        some (reply, s ++ [.heard chunk]) := by
  erw [Speaking.say, Speaking.said_say]
  simp [Speaking.said]

/-- A coin awaited: the draw at the path, with the coin at the end of the path. -/
theorem said_await {draw : Draw I} (type : CoinTypeOf v) (s : Wire I) :
    Speaking.said (fixedAll I fixed) draw (Speaking.await type) s =
      (draw s type).bind fun value => some (value, s ++ [.coin type value]) := by
  rw [← bind_pure (Speaking.await type)]
  erw [Speaking.await, Speaking.said_coin]
  simp [Speaking.said]

/-- A `getCoin` at a type that is no coin's records nothing. -/
theorem record_refused {draw : Draw I} (operation : Operation I)
    (hears : operation.declaration.key = Core.getCoin.key)
    (coin : ¬GroundTy.isCoin v.coinType operation.reply = true) (s : Wire I) :
    record profile fixed draw (perform operation) s = none := by
  have chunks : speakingChunks I profile (.inl operation) = leave I .reject := by
    have unsent : ¬operation.declaration.key = Core.send.key := by
      rw [hears]
      decide
    change (if operation.declaration.key = Core.send.key then _ else
      if operation.declaration.key = Core.getCoin.key then
        (if coin : GroundTy.isCoin v.coinType operation.reply = true then _ else _) else _) = _
    rw [ite_eq_right unsent, ite_eq_left hears]
    exact dite_eq_right coin
  rw [record_op, chunks]
  exact leave_none _ _ _

/-- Opening the block after a path, each cell settled at its seed: the seed of the chunks said,
at the count of the coins since the last of them. -/
theorem settled_open {Seed : Type} (cell : List (List UInt8) → Process I Seed)
    (seeds : List (List UInt8) → Seed)
    (cells : ∀ before, simulateQ (settling I fixed) (cell before) = pure (seeds before))
    (wire : Wire I) :
    simulateQ (settling I fixed) (openBlock cell (Path.messages wire) (blockOf seeds wire)) =
      pure (seeds (Path.messages wire), Path.coinsSince wire) := by
  unfold blockOf
  split
  · rename_i zero
    rw [openBlock_eq, simulateQ_map, cells, zero]
    rfl
  · rfl

/-- An operation that the fixed answers answer, settled: its answer. -/
theorem settled_perform (quiet : ∀ op, Core.isInteraction op.declaration.key = true →
      fixed op = none) (operation : Operation I) (reply : El I.carrier operation.reply)
    (found : fixed operation = some reply) :
    simulateQ (settling I fixed) (perform operation) = pure reply := by
  have calm : Core.isInteraction operation.declaration.key = false := by
    cases held : Core.isInteraction operation.declaration.key with
    | false => rfl
    | true => rw [quiet operation held] at found; cases found
  unfold perform
  erw [simulateQ_spec_query]
  simp only [settling, calm, Bool.false_eq_true, ↓reduceIte, found]
  rfl

/-- **The writer at fixed answers says the wire of the program**: where a program under the line,
its own operations answered by fixed answers that are quiet at interactions and its coins the
line's draws at seeds, records a result at a path from a path, the writer of a proof over it,
with the same answers and each cell settled at its seed, returns that result from the chunks and
the block of the first path at the chunks and the block of the last. -/
theorem writer_record {Seed : Type}
    (draw : Nat → (type : CoinTypeOf v) → Seed → Option (CoinOf I type))
    (cell : List (List UInt8) → Process I Seed) (seeds : List (List UInt8) → Seed)
    (cells : ∀ before, simulateQ (settling I fixed) (cell before) = pure (seeds before))
    (quiet : ∀ op, Core.isInteraction op.declaration.key = true → fixed op = none)
    (body : Process I α) (start : Wire I) {result : α} {wire : Wire I}
    (runs : record profile fixed (drawOn draw seeds) body start = some (result, wire)) :
    simulateQ (settling I fixed) ((simulateQ (lineWriter I profile draw cell) body).run
        ⟨Path.messages start, blockOf seeds start⟩) =
      pure (result, ⟨Path.messages wire, blockOf seeds wire⟩) := by
  induction body using OracleComp.inductionOn generalizing start with
  | pure value =>
    rw [done] at runs
    cases runs
    rw [simulateQ_pure, StateT.run_pure, simulateQ_pure]
  | query_bind asked next ih =>
    cases asked with
    | inl operation =>
      replace runs : (record profile fixed (drawOn draw seeds) (perform operation) start >>=
          fun out => record profile fixed (drawOn draw seeds) (next out.1) out.2) =
            some (result, wire) :=
        (record_bind (perform operation)
          (next : El I.carrier operation.reply → Process I α) start).symm.trans runs
      rw [simulateQ_run_query_bind, simulateQ_bind]
      by_cases sends : operation.declaration.key = Core.send.key
      · rw [record_op] at runs
        rw [lineWriter_send _ _ _ operation sends]
        simp only [speakingChunks, sends, ↓reduceIte] at runs
        rcases chunked : sentChunk I profile operation with _ | chunk
        · simp only [chunked] at runs
          erw [leave_none] at runs
          cases runs
        rcases replied : decode I.carrier operation.reply (.tuple []) with _ | reply
        · simp only [chunked, replied] at runs
          erw [leave_none] at runs
          cases runs
        simp only [chunked, replied] at runs ⊢
        erw [said_say_pure] at runs
        replace runs : record profile fixed (drawOn draw seeds) (next reply)
            (start ++ [.heard chunk]) = some (result, wire) := runs
        have later := ih reply (start ++ [.heard chunk]) runs
        have state : (⟨Path.messages (start ++ [.heard chunk]),
            blockOf seeds (start ++ [.heard chunk])⟩ : WriterState Seed) =
              ⟨Path.messages start ++ [chunk], none⟩ := by
          simp [blockOf, Path.coinsSince_heard]
        rw [state] at later
        simp only [simulateQ_pure, pure_bind]
        exact later
      by_cases hears : operation.declaration.key = Core.getCoin.key
      · rw [lineWriter_getCoin _ _ _ operation hears]
        by_cases coin : GroundTy.isCoin v.coinType operation.reply = true
        · rw [record_op] at runs
          have unsent : (Core.getCoin.key = Core.send.key) = False := eq_false (by decide)
          simp only [speakingChunks, hears, unsent, ↓reduceIte] at runs
          simp only [coin, ↓reduceDIte] at runs
          erw [said_await] at runs
          rcases drawn : drawOn draw seeds start ⟨operation.reply, coin⟩ with _ | value
          · rw [drawn] at runs
            cases runs
          rw [drawn] at runs
          replace runs : record profile fixed (drawOn draw seeds) (next value)
              (start ++ [.coin ⟨operation.reply, coin⟩ value]) = some (result, wire) := runs
          have later := ih value (start ++ [.coin ⟨operation.reply, coin⟩ value]) runs
          have state : (⟨Path.messages (start ++ [.coin ⟨operation.reply, coin⟩ value]),
              blockOf seeds (start ++ [.coin ⟨operation.reply, coin⟩ value])⟩ :
                WriterState Seed) =
              ⟨Path.messages start, some (seeds (Path.messages start),
                Path.coinsSince start + 1)⟩ := by
            simp [blockOf, Path.coinsSince_coin]
          rw [state] at later
          rw [simulateQ_bind, settled_open cell seeds cells start, pure_bind]
          have hit : drawAt I draw (Path.coinsSince start) operation.reply
              (seeds (Path.messages start)) = some value := by
            simp only [drawAt, coin, ↓reduceDIte]
            exact drawn
          dsimp only
          rw [hit]
          exact later
        · rw [record_refused operation hears coin] at runs
          cases runs
      · rw [record_own operation start sends hears] at runs
        rw [lineWriter_other _ _ _ operation sends hears]
        rcases found : fixed operation with _ | reply
        · rw [found] at runs
          cases runs
        rw [found] at runs
        have later := ih reply start runs
        have step : simulateQ (settling I fixed)
            ((·, (⟨Path.messages start, blockOf seeds start⟩ : WriterState Seed)) <$>
              perform operation) = pure (reply, ⟨Path.messages start, blockOf seeds start⟩) := by
          rw [simulateQ_map, settled_perform quiet operation reply found]
          rfl
        erw [step, pure_bind]
        exact later
    | inr which =>
      rw [end_bind, abort] at runs
      cases runs

/-- **The writer from the start**: where the program's wire, its coins the line's draws at seeds,
ends at a result and a path, the writer of a proof over the program, from no chunk and no block,
returns that result with the chunks of the path. -/
theorem writer_said {Seed : Type} (profile : Nat)
    (draw : Nat → (type : CoinTypeOf v) → Seed → Option (CoinOf I type))
    (cell : List (List UInt8) → Process I Seed) (seeds : List (List UInt8) → Seed)
    (fixed : (op : Operation I) → Option (El I.carrier op.reply))
    (cells : ∀ before, simulateQ (settling I fixed) (cell before) = pure (seeds before))
    (quiet : ∀ op, Core.isInteraction op.declaration.key = true → fixed op = none)
    (body : Process I α) (result : α) (wire : Path (List UInt8) (CoinTypeOf v) (CoinOf I))
    (runs : Speaking.said (fixedAll I fixed)
      (fun path type => draw (Path.coinsSince path) type (seeds (Path.messages path)))
      (simulateQ (speakingChunks I profile) body) [] = some (result, wire)) :
    ∃ block, simulateQ (settling I fixed)
      ((simulateQ (lineWriter I profile draw cell) body).run ⟨[], none⟩) =
        pure (result, ⟨Path.messages wire, block⟩) :=
  ⟨blockOf seeds wire,
    writer_record (profile := profile) draw cell seeds cells quiet body [] runs⟩

end Demonstrandum.Opening.Saying

end
