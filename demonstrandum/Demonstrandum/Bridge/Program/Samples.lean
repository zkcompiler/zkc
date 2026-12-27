module

public import Demonstrandum.Bridge.Line.LineReader
public import Demonstrandum.Semantics.Checked.Effects
public import Demonstrandum.Statement.Sampling

/-!
# The samples of a program, read from a tape

A program that draws a value of its own asks the operation `sample`. A tape gives a value of
every coin type at every place. A program at a tape (`resolved`) reads each sample that it asks
from the tape, the first at the first place and each next one at the next, and performs every
other operation as the program does. It asks no sample (`resolved_only`), and two samples
of one type are two places of the tape, so they may differ.

A program that asks no sample is itself at every tape (`resolved_of_only`). A sample is of a
coin type (`sample_isCoin`): its node is admitted.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

/-- A tape of samples: at each place, a value of each coin type. -/
abbrev Tape : Type := Nat → (type : CoinTypeOf vocabulary) → CoinOf I type

/-- A tape after its first place. -/
def Tape.rest (tape : Tape I) : Tape I := fun place => tape (place + 1)

/-- **Reading samples from a tape**, a handler of a program's operations in the program's monad:
a `sample` of a coin type is the tape's value of the type at the first place, and the tape goes
on after that place; every other operation and every end is passed on. Its state is the tape. -/
def taking : QueryImpl (signature I) (StateT (Tape I) (Process I)) :=
  ⟨fun
    | .inl operation => StateT.mk fun tape =>
      if operation.declaration.key = Core.sample.key then
        if coin : GroundTy.isCoin vocabulary.coinType operation.reply = true then
          pure (tape 0 ⟨operation.reply, coin⟩, tape.rest)
        else (·, tape) <$> perform operation
      else (·, tape) <$> perform operation
    | .inr which => liftM (liftM ((signature I).query (.inr which)) :
        Process I (control.Range which))⟩

/-- **A program at a tape**: the program with each sample read from the tape. -/
def resolved (tape : Tape I) {α : Type} (process : Process I α) : Process I α :=
  (simulateQ (taking I) process).run' tape

end

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-- There is a tape of samples: every coin type has a value. -/
theorem tape_nonempty (I : Interpretation vocabulary)
    [∀ type, SampleableType (CoinOf I type)] : Nonempty (Tape I) :=
  ⟨fun _ type => Classical.choice (SampleableType.nonempty (CoinOf I type))⟩

/-- A sample is of a coin type: its node is admitted. -/
theorem sample_isCoin (operation : Operation I)
    (samples : operation.declaration.key = Core.sample.key) :
    GroundTy.isCoin vocabulary.coinType operation.reply = true := by
  obtain ⟨declaration, naturals, types, admitted, arguments⟩ := operation
  have same : declaration = Core.sample :=
    declaration_of_key Core.sample declaration naturals types admitted rfl (by simpa using samples)
  subst same
  exact isCoin_coinOf Core.sample naturals types rfl admitted

/-- A sample of a coin type is the tape's value at the first place. -/
theorem taking_sample (operation : Operation I)
    (samples : operation.declaration.key = Core.sample.key)
    (coin : GroundTy.isCoin vocabulary.coinType operation.reply = true) (tape : Tape I) :
    (taking I (.inl operation)).run tape =
      (pure (tape 0 ⟨operation.reply, coin⟩, tape.rest) :
        Process I ((signature I).Range (.inl operation) × Tape I)) := by
  change (if operation.declaration.key = Core.sample.key then _ else _) = _
  simp only [samples, ↓reduceIte, coin, ↓reduceDIte]

/-- An operation that is no sample is passed on, and the tape stays. -/
theorem taking_other (operation : Operation I)
    (other : operation.declaration.key ≠ Core.sample.key) (tape : Tape I) :
    (taking I (.inl operation)).run tape =
      ((·, tape) <$> perform operation :
        Process I ((signature I).Range (.inl operation) × Tape I)) := by
  change (if operation.declaration.key = Core.sample.key then _ else _) = _
  simp only [other, ↓reduceIte]

/-- An end is passed on. -/
theorem taking_exit {α : Type} (which : Ending) (tape : Tape I) :
    (simulateQ (taking I) (exit which : Process I α)).run tape = exit which :=
  run_exit_passed _ which rfl tape

/-- A query of an end with what follows is the end. -/
theorem end_bind {α : Type} (which : Ending) (next : control.Range which → Process I α) :
    (liftM ((signature I).query (.inr which)) >>= next : Process I α) =
      Demonstrandum.exit which := by
  unfold Demonstrandum.exit
  exact congrArg _ (funext fun impossible => nomatch (impossible : Empty))

/-- **A program that asks no sample is read as it is**, and the tape stays. -/
theorem taken_of_only {keys : List OperationKey} (apart : Core.sample.key ∉ keys) {α : Type}
    {process : Process I α} (only : Effects.Only keys process) (tape : Tape I) :
    (simulateQ (taking I) process).run tape = (·, tape) <$> process := by
  induction process using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind asked next ih =>
    cases asked with
    | inl operation =>
      obtain ⟨member, onlyNext⟩ := only
      have other : operation.declaration.key ≠ Core.sample.key := fun same =>
        apart (same ▸ member)
      rw [simulateQ_run_query_bind, taking_other operation other, map_bind]
      erw [bind_map_left]
      exact bind_congr fun reply => ih reply (onlyNext reply)
    | inr which =>
      rw [end_bind, taking_exit]
      unfold Demonstrandum.exit
      rw [map_bind]
      exact congrArg _ (funext fun impossible => nomatch (impossible : Empty))

/-- **A program that asks no sample is itself at every tape.** -/
theorem resolved_of_only {keys : List OperationKey} (apart : Core.sample.key ∉ keys) {α : Type}
    {process : Process I α} (only : Effects.Only keys process) (tape : Tape I) :
    resolved I tape process = process := by
  unfold resolved
  rw [StateT.run'_eq, taken_of_only apart only, Functor.map_map]
  exact id_map _

/-- A value at a tape is the value. -/
@[simp] theorem resolved_pure {α : Type} (tape : Tape I) (value : α) :
    resolved I tape (pure value : Process I α) = pure value := rfl

/-- A program whose result goes through a function, at a tape. -/
theorem resolved_map {α β : Type} (tape : Tape I) (change : α → β) (process : Process I α) :
    resolved I tape (change <$> process) = change <$> resolved I tape process := by
  unfold resolved
  simp only [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]

/-- An end at a tape is the end. -/
@[simp] theorem resolved_exit {α : Type} (tape : Tape I) (which : Ending) :
    resolved I tape (Demonstrandum.exit which : Process I α) = Demonstrandum.exit which := by
  unfold resolved
  rw [StateT.run'_eq, taking_exit]
  unfold Demonstrandum.exit
  rw [map_bind]
  exact congrArg _ (funext fun impossible => nomatch (impossible : Empty))

/-- A program that begins with a sample, at a tape: what follows the tape's first value, at the
tape after its first place. -/
theorem resolved_sample {α : Type} (operation : Operation I)
    (samples : operation.declaration.key = Core.sample.key)
    (coin : GroundTy.isCoin vocabulary.coinType operation.reply = true)
    (next : (signature I).Range (.inl operation) → Process I α) (tape : Tape I) :
    resolved I tape (liftM ((signature I).query (.inl operation)) >>= next) =
      resolved I tape.rest (next (tape 0 ⟨operation.reply, coin⟩)) := by
  unfold resolved
  rw [StateT.run'_eq, simulateQ_run_query_bind, taking_sample operation samples coin, pure_bind,
    ← StateT.run'_eq]

/-- A program that begins with an operation that is no sample, at a tape: the operation, and
what follows at the tape. -/
theorem resolved_other {α : Type} (operation : Operation I)
    (other : operation.declaration.key ≠ Core.sample.key)
    (next : (signature I).Range (.inl operation) → Process I α) (tape : Tape I) :
    resolved I tape (liftM ((signature I).query (.inl operation)) >>= next) =
      (liftM ((signature I).query (.inl operation)) >>= fun reply =>
        resolved I tape (next reply) : Process I α) := by
  unfold resolved
  rw [StateT.run'_eq, simulateQ_run_query_bind, taking_other operation other, map_bind]
  erw [bind_map_left]

/-- **A program at a tape asks no sample**: where the program asks only the operations of a
list, the program at a tape asks only those of them that are no sample. -/
theorem resolved_only {keys others : List OperationKey} {α : Type}
    {process : Process I α} (only : Effects.Only keys process)
    (rest : ∀ key ∈ keys, key = Core.sample.key ∨ key ∈ others) (tape : Tape I) :
    Effects.Only others (resolved I tape process) := by
  induction process using OracleComp.inductionOn generalizing tape with
  | pure value => exact .done
  | query_bind asked next ih =>
    cases asked with
    | inl operation =>
      obtain ⟨member, onlyNext⟩ := only
      by_cases samples : operation.declaration.key = Core.sample.key
      · rw [resolved_sample operation samples (sample_isCoin operation samples)]
        exact ih _ (onlyNext _) _
      · rw [resolved_other operation samples]
        exact ⟨(rest _ member).resolve_left samples, fun reply => ih reply (onlyNext reply) tape⟩
    | inr which =>
      rw [end_bind, resolved_exit]
      exact .exit

end

end Demonstrandum
