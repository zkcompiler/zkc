module

public import Demonstrandum.Bridge.Opening.CheckedDecision
public import Demonstrandum.Bridge.Line.Speaker
import all Demonstrandum.Bridge.Program.Rejecting

/-!
# Fixed functions through the line reader, and the stream at fixed seeds

The fixed functions that answer the operations other than the interaction move through the
reader of the line: settled after the reader is settled before it, at the seeds that the fixed
functions give for the cells (`LineProof.commute`, `LineProof.ended`). The stream of a mapped
hearing at fixed seeds is the stream mapped (`LineProof.project`), and the end of a stream with
every end a rejection returns a value exactly where the stream reached one
(`LineProof.returned`).

SKELETON: real.
-/

@[expose] public section

/-! ## Moving fixed functions through the line reader -/

namespace Demonstrandum.Opening.LineProof

open Quod.Datum Demonstrandum OracleSpec OracleComp
open CheckedEffects

variable {v : Vocabulary} {I : Interpretation v} {α : Type} {Seed : Type}
  (profile : Nat) (draw : Nat → (type : CoinTypeOf v) → Seed → Option (CoinOf I type))
  (cell : List (List UInt8) → Process I Seed) (seeds : List (List UInt8) → Seed)
  (fixed : (op : Operation I) → Option (El I.carrier op.reply))
  (cells : ∀ before, simulateQ (settling I fixed) (cell before) = pure (seeds before))

/-- An end, read by the line, is the same end. -/
theorem reader_exit (which : Ending) (s : ReaderState Seed) :
    (simulateQ (lineReader I profile draw cell) (exit which : Process I α)).run s = exit which := by
  unfold exit
  erw [simulateQ_query_bind, StateT.run_bind]
  change ((liftM (liftM ((signature I).query (.inr which)) :
    Process I (control.Range which)) : StateT _ (Process I) _).run s >>= _) = _
  erw [StateT.run_monadLift,bind_assoc]
  exact congrArg _ (funext fun x => nomatch x)

/-- An operation, read by the line, is the line's answer to it. -/
theorem reader_op (op : Operation I) (state : ReaderState Seed) :
    (simulateQ (lineReader I profile draw cell) (perform op)).run state =
      (lineReader I profile draw cell (.inl op)).run state := by
  unfold perform
  erw [simulateQ_spec_query]
  rfl

include cells in
/-- Settling the line's answer to an operation is the line's answer, at the seeds that the
fixed functions give, to the operation settled. -/
theorem commute_op (op : Operation I) (s : ReaderState Seed) :
    simulateQ (settling I fixed) ((lineReader I profile draw cell (.inl op)).run s) =
      (simulateQ (lineReader I profile draw (fun b => pure (seeds b)))
        (simulateQ (settling I fixed) (perform op))).run s := by
  by_cases get : op.declaration.key = Core.receive.key
  · rw [settles_line fixed op (by simp [keys, get]), reader_op]
    simp only [lineReader, StateT.run_mk, get, ↓reduceIte]
    split
    · exact settles_end _ _
    · split
      · exact settles_end _ _
      · exact simulateQ_pure _ _
  by_cases coin : op.declaration.key = Core.coin.key
  · rw [settles_line fixed op (by simp [keys, coin]), reader_op]
    rw [lineReader_coin _ _ _ _ coin, lineReader_coin _ _ _ _ coin, simulateQ_bind]
    cases s.block <;>
      simp only [openBlock, simulateQ_pure, simulateQ_map, cells, map_pure, pure_bind] <;>
        split <;> first | exact settles_end _ _ | exact simulateQ_pure _ _
  have forwarded (c : List (List UInt8) → Process I Seed) :
      (lineReader I profile draw c (.inl op)).run s = (·, s) <$> perform op := by
    simp only [lineReader, StateT.run_mk, get, coin, ↓reduceIte]
    rfl
  erw [forwarded, simulateQ_map]
  by_cases interact : Core.isInteraction op.declaration.key = true
  · have pass : simulateQ (settling I fixed) (perform op) = perform op := by
      unfold perform
      erw [simulateQ_spec_query]
      simp only [settling, interact, ↓reduceIte]
      rfl
    rw [pass, reader_op, forwarded]
    rfl
  · have drop : simulateQ (settling I fixed) (perform op) =
        match fixed op with
        | some x => pure x
        | none => exit .fault := by
      unfold perform
      erw [simulateQ_spec_query]
      simp only [settling, interact]
      cases fixed op <;> rfl
    rw [drop]
    cases fixed op
    · erw [reader_exit, map_eq_bind_pure_comp, exit_bind]
      rfl
    · erw [map_pure, simulateQ_pure, StateT.run_pure]
      rfl

include cells in
/-- **Settling moves through the line reader**: a process read by the line and then
settled is the process settled and then read by the line at the seeds that the fixed functions
give. -/
theorem commute (p : Process I α) (s : ReaderState Seed) :
    simulateQ (settling I fixed) ((simulateQ (lineReader I profile draw cell) p).run s) =
      (simulateQ (lineReader I profile draw (fun b => pure (seeds b)))
        (simulateQ (settling I fixed) p)).run s := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x => simp only [simulateQ_pure, StateT.run_pure]
  | query_bind q k ih =>
    cases q with
    | inr e =>
      rw [Checking.abort, reader_exit, settles_end, settles_end, reader_exit]
    | inl op =>
      erw [simulateQ_run_query_bind, simulateQ_bind, commute_op profile draw cell seeds fixed cells]
      conv_rhs => rw [simulateQ_bind, simulateQ_bind, StateT.run_bind]
      apply bind_congr
      intro answer
      exact ih answer.1 answer.2

include cells in
/-- The same, with the end of the reader after the run. -/
theorem ended (p : Process I α) (s : ReaderState Seed) :
    simulateQ (settling I fixed)
      ((simulateQ (lineReader I profile draw cell) p).run s >>= readerEnd I) =
      ((simulateQ (lineReader I profile draw (fun b => pure (seeds b)))
        (simulateQ (settling I fixed) p)).run s >>= readerEnd I) := by
  rw [simulateQ_bind, commute profile draw cell seeds fixed cells]
  apply bind_congr
  intro r
  unfold readerEnd
  split
  · exact simulateQ_pure _ _
  · exact settles_end _ _

end Demonstrandum.Opening.LineProof

/-! ## Projection of the stream with deterministic seeds -/

namespace Demonstrandum.Opening.LineProof

open Quod.Datum Demonstrandum OracleSpec OracleComp
open CheckedEffects

variable {M C A B S : Type} {D : C → Type}
  {m : Type → Type} [Monad m] [LawfulMonad m]

/-- The stream of a mapped hearing at seeds that are values is the stream at the seeds,
mapped. -/
theorem project (draw : Nat → (t : C) → S → Option (D t))
    (seeds : List M → S) (next : List UInt8 → Option (M × List UInt8))
    (h : Hearing M C D A) (f : A → B) (before : List M) (block : Option (S × Nat))
    (rest : List UInt8) :
    stream (m := m) draw (fun b => pure (seeds b)) next (h.map f) before block rest =
      pure (Option.map (fun a => (a.1,f a.2))
        (stream (m := Id) draw seeds next h before block rest).run) := by
  induction h generalizing before block rest with
  | done x => by_cases eq : rest = [] <;> simp [Hearing.map, stream, eq, Id.run_pure]
  | reject => simp [Hearing.map, stream]
  | hear k ih =>
    rw [Hearing.map, stream, stream]
    cases next rest with
    | none => rfl
    | some pair =>
      obtain ⟨x,tail⟩ := pair
      simp only [ih, map_pure, Id.run_map, Option.map_map]
      rfl
  | coin t k ih =>
    rw [Hearing.map, stream_coin, stream_coin]
    cases block with
    | none =>
      simp only [map_pure, pure_bind, Id.run_map, Id.run_bind,
        show Id.run (seeds before) = seeds before from rfl]
      cases draw 0 t (seeds before) <;> simp only [ih, map_pure, Id.run_map, Option.map_map] <;> rfl
    | some pair =>
      simp only [pure_bind]
      cases draw pair.2 t pair.1 <;> simp only [ih, map_pure, Id.run_map, Option.map_map] <;> rfl

variable {v : Vocabulary} {I : Interpretation v}

/-- The end of a stream with every end a rejection returns a value exactly where the stream
reached a path, that value and a table. -/
theorem returned {P : Type} (s : Option (P × (A × B))) (out : A) :
    rejecting (streamEnd I (s.map fun a => (a.1,a.2.1))) = pure out ↔
      ∃ path table, s = some (path,out,table) := by
  rcases s with _ | ⟨path,a,b⟩
  · simp [streamEnd, exit_ne_pure]
  · simp [streamEnd, rejecting]

end Demonstrandum.Opening.LineProof

end
