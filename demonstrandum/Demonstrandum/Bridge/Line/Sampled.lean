module

public import Demonstrandum.Bridge.Line.LineReader
public import Demonstrandum.Bridge.Program.Samples

/-!
# The writer of a proof over a program that samples

The writer of a proof (`lineWriter`) passes a `sample` on, as every operation that is no `send`
and no `getCoin`. So the writer over a program, read at a tape, is the writer over the program at
the tape (`lineWriter_resolved`), where the cell of the line asks no sample: reading samples from
a tape and writing a proof do not see each other.

A process that asks no sample goes before a process at a tape as it is (`resolved_bind`) and
after one (`resolved_then`). The reader of a line over a program that hears and draws asks no
sample (`lineReader_untaken`).

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-- A process that the reading of samples leaves as it is, with the tape as it was. -/
def Untaken {α : Type} (process : Process I α) : Prop :=
  ∀ tape, (simulateQ (taking I) process).run tape = (·, tape) <$> process

/-- A process that asks no sample is left as it is. -/
theorem Untaken.of_only {keys : List OperationKey} (apart : Core.sample.key ∉ keys) {α : Type}
    {process : Process I α} (only : Effects.Only keys process) : Untaken process :=
  fun tape => taken_of_only apart only tape

/-- An operation that is no sample, performed and its reply put beside a value, is left as it
is. -/
theorem Untaken.performed {σ : Type} (operation : Operation I)
    (other : operation.declaration.key ≠ Core.sample.key) (state : σ) :
    Untaken ((·, state) <$> perform operation :
      Process I ((signature I).Range (.inl operation) × σ)) := by
  intro tape
  erw [simulateQ_map, StateT.run_map, simulateQ_perform, taking_other operation other,
    Functor.map_map, Functor.map_map]

/-- **A process left as it is, and then a process at a tape**: the first, and what follows at
the tape. -/
theorem resolved_bind {α β : Type} {first : Process I α} (untaken : Untaken first)
    (rest : α → Process I β) (tape : Tape I) :
    resolved I tape (first >>= rest) = first >>= fun value => resolved I tape (rest value) := by
  unfold resolved
  rw [StateT.run'_eq, simulateQ_bind, StateT.run_bind, untaken tape, map_bind]
  erw [bind_map_left]
  rfl

/-- A process left as it is, and then processes left as they are, is left as it is. -/
theorem Untaken.bind {α β : Type} {first : Process I α} {rest : α → Process I β}
    (untaken : Untaken first) (next : ∀ value, Untaken (rest value)) :
    Untaken (first >>= rest) := by
  intro tape
  rw [simulateQ_bind, StateT.run_bind, untaken tape, map_bind]
  erw [bind_map_left]
  exact bind_congr fun value => next value tape

/-- **A process at a tape, and then a process left as it is**: the first at the tape, and what
follows. -/
theorem resolved_then {α β : Type} (first : Process I α) {rest : α → Process I β}
    (untaken : ∀ value, Untaken (rest value)) (tape : Tape I) :
    resolved I tape (first >>= rest) = resolved I tape first >>= rest := by
  unfold resolved
  rw [StateT.run'_eq, simulateQ_bind, StateT.run_bind, map_bind, StateT.run'_eq]
  erw [bind_map_left]
  refine bind_congr fun step => ?_
  rw [untaken step.1 step.2, Functor.map_map]
  exact id_map _

/-- An operation performed asks only its key. -/
theorem only_perform (operation : Operation I) :
    Effects.Only [operation.declaration.key] (perform operation) :=
  ⟨List.mem_singleton_self _, fun _ => trivial⟩

/-- The writer at an operation that is no `send` and no `getCoin` passes it on. -/
theorem lineWriter_other {Seed : Type} (profile : Nat)
    (draw : Nat → (type : CoinTypeOf vocabulary) → Seed → Option (CoinOf I type))
    (cell : List (List UInt8) → Process I Seed) (operation : Operation I)
    (sends : operation.declaration.key ≠ Core.send.key)
    (hears : operation.declaration.key ≠ Core.getCoin.key) (state : WriterState Seed) :
    (lineWriter I profile draw cell (.inl operation)).run state =
      ((·, state) <$> perform operation :
        Process I ((signature I).Range (.inl operation) × WriterState Seed)) := by
  change (if operation.declaration.key = Core.send.key then _ else _) = _
  simp only [sends, hears, ↓reduceIte]

/-- The writer's step at an operation that is no sample is left as it is, where the cell of the
line asks no sample. -/
theorem lineWriter_untaken {Seed : Type} (profile : Nat)
    (draw : Nat → (type : CoinTypeOf vocabulary) → Seed → Option (CoinOf I type))
    (cell : List (List UInt8) → Process I Seed) {keys : List OperationKey}
    (apart : Core.sample.key ∉ keys) (quiet : ∀ said, Effects.Only keys (cell said))
    (operation : Operation I) (other : operation.declaration.key ≠ Core.sample.key)
    (state : WriterState Seed) :
    Untaken ((lineWriter I profile draw cell (.inl operation)).run state) := by
  by_cases sends : operation.declaration.key = Core.send.key
  · rw [lineWriter_send _ _ _ operation sends]
    refine Untaken.of_only (keys := keys) apart ?_
    split
    · exact .done
    · exact .exit
  · by_cases hears : operation.declaration.key = Core.getCoin.key
    · rw [lineWriter_getCoin _ _ _ operation hears]
      refine Untaken.of_only (keys := keys) apart (Effects.Only.bind ?_ fun opened => ?_)
      · rw [openBlock_eq]
        split
        · exact .done
        · exact (quiet _).map _
      · split
        · exact .exit
        · exact .done
    · rw [lineWriter_other _ _ _ operation sends hears]
      exact Untaken.performed operation other state

/-- **The writer of a proof over a program, read at a tape, is the writer over the program at
the tape**, where the cell of the line asks no sample. -/
theorem lineWriter_resolved {Seed α : Type} (profile : Nat)
    (draw : Nat → (type : CoinTypeOf vocabulary) → Seed → Option (CoinOf I type))
    (cell : List (List UInt8) → Process I Seed) {keys : List OperationKey}
    (apart : Core.sample.key ∉ keys) (quiet : ∀ said, Effects.Only keys (cell said))
    (speaking : Process I α) (state : WriterState Seed) (tape : Tape I) :
    resolved I tape ((simulateQ (lineWriter I profile draw cell) speaking).run state) =
      (simulateQ (lineWriter I profile draw cell) (resolved I tape speaking)).run state := by
  induction speaking using OracleComp.inductionOn generalizing state tape with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, resolved_pure]
  | query_bind asked next ih =>
    cases asked with
    | inl operation =>
      rw [simulateQ_run_query_bind]
      by_cases samples : operation.declaration.key = Core.sample.key
      · have coin := sample_isCoin operation samples
        have sends : operation.declaration.key ≠ Core.send.key := by rw [samples]; decide
        have hears : operation.declaration.key ≠ Core.getCoin.key := by rw [samples]; decide
        erw [lineWriter_other _ _ _ operation sends hears, bind_map_left]
        erw [resolved_sample operation samples coin, resolved_sample operation samples coin]
        exact ih _ state tape.rest
      · rw [resolved_bind (lineWriter_untaken profile draw cell apart quiet operation samples
          state), resolved_other operation samples, simulateQ_run_query_bind]
        exact bind_congr fun answer => ih answer.1 answer.2 tape
    | inr which =>
      rw [end_bind, run_exit_passed _ which rfl state, resolved_exit, resolved_exit,
        run_exit_passed _ which rfl state]

/-- **The reader of a line over a program that hears and draws is left as it is**, where the
cell of the line asks no sample. -/
theorem lineReader_untaken {Seed α : Type} (profile : Nat)
    (draw : Nat → (type : CoinTypeOf vocabulary) → Seed → Option (CoinOf I type))
    (cell : List (List UInt8) → Process I Seed) {keys : List OperationKey}
    (apart : Core.sample.key ∉ keys) (quiet : ∀ said, Effects.Only keys (cell said))
    (hearing : Process I α) (only : Effects.Only [Core.coin.key, Core.receive.key] hearing)
    (state : ReaderState Seed) :
    Untaken ((simulateQ (lineReader I profile draw cell) hearing).run state) := by
  induction hearing using OracleComp.inductionOn generalizing state with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure]
    exact Untaken.of_only (keys := keys) apart .done
  | query_bind asked next ih =>
    cases asked with
    | inl operation =>
      obtain ⟨member, onlyNext⟩ := only
      rw [simulateQ_run_query_bind]
      refine Untaken.bind ?_ fun answer => ih answer.1 (onlyNext answer.1) answer.2
      by_cases receives : operation.declaration.key = Core.receive.key
      · rw [lineReader_receive _ _ _ operation receives]
        refine Untaken.of_only (keys := keys) apart ?_
        split
        · exact .exit
        · split
          · exact .exit
          · exact .done
      · have draws : operation.declaration.key = Core.coin.key := by
          simpa [receives] using member
        rw [lineReader_coin _ _ _ operation draws]
        refine Untaken.of_only (keys := keys) apart (Effects.Only.bind ?_ fun opened => ?_)
        · rw [openBlock_eq]
          split
          · exact .done
          · exact (quiet _).map _
        · split
          · exact .exit
          · exact .done
    | inr which =>
      rw [end_bind, run_exit_passed _ which rfl state]
      exact Untaken.of_only (keys := keys) apart .exit

end

end Demonstrandum
