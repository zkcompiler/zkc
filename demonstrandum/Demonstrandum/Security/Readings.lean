module

public import Demonstrandum.Probability

/-!
# The law of the two readings

For every body, the two readings accept alike: the strict run returns a value as often as the
total run returns it with the verdict true. It is not an equality of processes: after a
rejection the total run still performs the operations that follow, and the strict run does
not. So the law needs distributions, and is stated where the other operations are answered in
a signature that has them.
-/

namespace Demonstrandum

open OracleSpec OracleComp

public section

variable {ι : Type} {base : OracleSpec.{0, 0} ι} {κ : Type} {out : OracleSpec.{0, 0} κ}
  [out.UniformAnswerMeasure] (pass : QueryImpl base (OracleComp out))

omit [out.UniformAnswerMeasure] in
lemma strict_operation_bind {α : Type} (operation : ι)
    (rest : base.Range operation → OracleComp (base + control) α) :
    (simulateQ (strictWith pass) (liftM ((base + control).query (.inl operation)) >>= rest)).run =
      pass operation >>= fun reply => (simulateQ (strictWith pass) (rest reply)).run := by
  rw [simulateQ_query_bind]
  simp [strictWith, passThrough, ExceptT.run_bind]

omit [out.UniformAnswerMeasure] in
lemma strict_exit_bind {α : Type} (exit : Exit)
    (rest : control.Range exit → OracleComp (base + control) α) :
    (simulateQ (strictWith pass) (liftM ((base + control).query (.inr exit)) >>= rest)).run =
      pure (.error exit) := by
  rw [simulateQ_query_bind]
  simp [strictWith, strictControl]

omit [out.UniformAnswerMeasure] in
lemma total_operation_bind {α : Type} (operation : ι)
    (rest : base.Range operation → OracleComp (base + control) α) (verdict : Bool) :
    ((simulateQ (totalWith pass)
        (liftM ((base + control).query (.inl operation)) >>= rest)).run verdict).run =
      pass operation >>= fun reply =>
        ((simulateQ (totalWith pass) (rest reply)).run verdict).run := by
  rw [simulateQ_query_bind]
  simp [totalWith, passThrough, StateT.run_bind, ExceptT.run_bind]

omit [out.UniformAnswerMeasure] in
lemma total_stop_bind {α : Type}
    (rest : (base + control).Range (.inr Exit.stop) → OracleComp (base + control) α)
    (verdict : Bool) :
    ((simulateQ (totalWith pass)
        (liftM ((base + control).query (.inr .stop)) >>= rest)).run verdict).run =
      pure (.error ()) := by
  rw [simulateQ_query_bind]
  simp [totalWith, totalControl]

omit [out.UniformAnswerMeasure] in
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
        ExceptT Unit (OracleComp out) ((base + control).Range (.inr Exit.reject) × Bool)) := rfl
  rw [step, pure_bind]

/-- Once the verdict is false, the total run accepts nothing. -/
theorem total_rejected {α : Type} (body : OracleComp (base + control) α) :
    accepted <$> ((simulateQ (totalWith pass) body).run false).run =ᵈ
      (pure none : OracleComp out (Option α)) := by
  induction body using OracleComp.inductionOn with
  | pure value => simp [accepted]
  | query_bind operation rest ih =>
    rcases operation with operation | exit
    · rw [total_operation_bind, map_bind]
      refine (EvalDistEq.bind_right _ fun reply => ih reply).trans ?_
      have constant := OracleComp.EvalDistEq.map_const (pass operation) (none : Option α)
      rw [map_eq_bind_pure_comp] at constant
      exact constant
    · cases exit with
      | stop => rw [total_stop_bind]; simp [accepted]
      | reject => rw [total_reject_bind]; exact ih ()

/-- **The law of the two readings.** For every body, the strict run accepts as the total run
does: a value, where the run neither stops nor rejects. -/
theorem strict_accepts_as_total {α : Type} (body : OracleComp (base + control) α) :
    Except.toOption <$> (simulateQ (strictWith pass) body).run =ᵈ
      accepted <$> ((simulateQ (totalWith pass) body).run true).run := by
  induction body using OracleComp.inductionOn with
  | pure value => simp [accepted, Except.toOption]
  | query_bind operation rest ih =>
    rcases operation with operation | exit
    · rw [strict_operation_bind, total_operation_bind, map_bind, map_bind]
      exact EvalDistEq.bind_right _ fun reply => ih reply
    · cases exit with
      | stop => rw [strict_exit_bind, total_stop_bind]; simp [accepted, Except.toOption]
      | reject =>
        rw [strict_exit_bind, total_reject_bind]
        simpa [Except.toOption] using (total_rejected pass (rest ())).symm

/-- The strict run returns a value exactly as often as the total run returns it with the
verdict true. -/
theorem prEvent_strict_eq_total {α : Type} (body : OracleComp (base + control) α)
    (value : α) :
    Pr{let outcome ← Except.toOption <$> (simulateQ (strictWith pass) body).run}[
        outcome = some value] =
      Pr{let outcome ← accepted <$> ((simulateQ (totalWith pass) body).run true).run}[
        outcome = some value] :=
  (strict_accepts_as_total pass body).prEvent_eq _

end

end Demonstrandum
