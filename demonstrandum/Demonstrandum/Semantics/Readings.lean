module

public import Demonstrandum.Semantics.Spec.Readings

/-!
# The law of the two readings

For every body, the two readings accept alike: the strict run returns a value where the total
run returns it with the verdict true. It is not an equality of computations: after a rejection
the total run still performs the operations that follow, and the strict run does not. So the
law is stated up to an observation of the monad that answers the other operations, one that
does not see what a computation does when its result is not used. The observations of the
monads of games, in distribution, are `Demonstrandum.Security.Readings`.
-/

namespace Demonstrandum

open OracleSpec OracleComp
open Quod.Datum (Exit)

@[expose] public section

/-- A way of telling the computations of a monad apart that does not see what a computation
does when its result is not used. -/
structure Observation (n : Type → Type) [Monad n] where
  /-- The two computations are not told apart. -/
  same : {α : Type} → n α → n α → Prop
  refl : ∀ {α : Type} (computation : n α), same computation computation
  symm : ∀ {α : Type} {first second : n α}, same first second → same second first
  trans : ∀ {α : Type} {first second third : n α},
    same first second → same second third → same first third
  /-- What follows a computation may be replaced by what is not told apart from it. -/
  bind_right : ∀ {α β : Type} (computation : n α) {first second : α → n β},
    (∀ value, same (first value) (second value)) →
      same (computation >>= first) (computation >>= second)
  /-- A computation whose result is not used is not seen. -/
  discard : ∀ {α β : Type} (computation : n α) (value : β),
    same (computation >>= fun _ => pure value) (pure value)

end

public section

variable {ι : Type} {base : OracleSpec.{0, 0} ι} {n : Type → Type} [Monad n] [LawfulMonad n]
  (pass : QueryImpl base n)

lemma strict_operation_bind {α : Type} (operation : ι)
    (rest : base.Range operation → OracleComp (base + control) α) :
    (simulateQ (strictWith pass) (liftM ((base + control).query (.inl operation)) >>= rest)).run =
      pass operation >>= fun reply => (simulateQ (strictWith pass) (rest reply)).run := by
  rw [simulateQ_query_bind]
  simp [strictWith, passThrough, ExceptT.run_bind]

lemma strict_exit_bind {α : Type} (exit : Exit)
    (rest : control.Range exit → OracleComp (base + control) α) :
    (simulateQ (strictWith pass) (liftM ((base + control).query (.inr exit)) >>= rest)).run =
      pure (.error exit) := by
  rw [simulateQ_query_bind]
  simp [strictWith, strictControl]

lemma total_operation_bind {α : Type} (operation : ι)
    (rest : base.Range operation → OracleComp (base + control) α) (verdict : Bool) :
    ((simulateQ (totalWith pass)
        (liftM ((base + control).query (.inl operation)) >>= rest)).run verdict).run =
      pass operation >>= fun reply =>
        ((simulateQ (totalWith pass) (rest reply)).run verdict).run := by
  rw [simulateQ_query_bind]
  simp [totalWith, passThrough, StateT.run_bind, ExceptT.run_bind]

lemma total_stop_bind {α : Type}
    (rest : (base + control).Range (.inr Exit.stop) → OracleComp (base + control) α)
    (verdict : Bool) :
    ((simulateQ (totalWith pass)
        (liftM ((base + control).query (.inr .stop)) >>= rest)).run verdict).run =
      pure (.error ()) := by
  rw [simulateQ_query_bind]
  simp [totalWith, totalControl]

lemma total_reject_bind {α : Type}
    (rest : (base + control).Range (.inr Exit.reject) → OracleComp (base + control) α)
    (verdict : Bool) :
    ((simulateQ (totalWith pass)
        (liftM ((base + control).query (.inr .reject)) >>= rest)).run verdict).run =
      ((simulateQ (totalWith pass) (rest ())).run false).run := by
  rw [simulateQ_query_bind, StateT.run_bind]
  simp only [monadLift_self, OracleQuery.input_query, OracleQuery.cont_query, id_eq]
  have step : ((totalWith pass) (.inr Exit.reject)).run verdict =
      (pure ((), false) :
        ExceptT Unit n ((base + control).Range (.inr Exit.reject) × Bool)) := rfl
  rw [step, pure_bind]

variable (observation : Observation n)

/-- Once the verdict is false, the total run accepts nothing. -/
theorem total_rejected {α : Type} (body : OracleComp (base + control) α) :
    observation.same (accepted <$> ((simulateQ (totalWith pass) body).run false).run)
      (pure none) := by
  induction body using OracleComp.inductionOn with
  | pure value => simpa [accepted] using observation.refl (pure (none : Option α))
  | query_bind operation rest ih =>
    rcases operation with operation | exit
    · rw [total_operation_bind, map_bind]
      exact observation.trans (observation.bind_right _ fun reply => ih reply)
        (observation.discard (pass operation) none)
    · cases exit with
      | stop =>
        rw [total_stop_bind]
        simpa [accepted] using observation.refl (pure (none : Option α))
      | reject => rw [total_reject_bind]; exact ih ()

/-- **The law of the two readings.** For every body, the strict run accepts as the total run
does: a value, where the run neither stops nor rejects. -/
theorem strict_accepts_as_total {α : Type} (body : OracleComp (base + control) α) :
    observation.same (Except.toOption <$> (simulateQ (strictWith pass) body).run)
      (accepted <$> ((simulateQ (totalWith pass) body).run true).run) := by
  induction body using OracleComp.inductionOn with
  | pure value =>
    simpa [accepted, Except.toOption] using observation.refl (pure (some value))
  | query_bind operation rest ih =>
    rcases operation with operation | exit
    · rw [strict_operation_bind, total_operation_bind, map_bind, map_bind]
      exact observation.bind_right _ fun reply => ih reply
    · cases exit with
      | stop =>
        rw [strict_exit_bind, total_stop_bind]
        simpa [accepted, Except.toOption] using observation.refl (pure (none : Option α))
      | reject =>
        rw [strict_exit_bind, total_reject_bind]
        simpa [Except.toOption] using
          observation.symm (total_rejected pass observation (rest ()))

end

end Demonstrandum
