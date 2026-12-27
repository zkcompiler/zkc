module

public import Demonstrandum.Bridge.Line.Sampled
public import Demonstrandum.Bridge.Opening.Grounds

/-!
# The handler that commits, over a program that samples

A prover's program may sample. Its samples are read from a tape (`Demonstrandum.resolved`),
and the deployed sender runs the program under the handler that commits
(`Demonstrandum.Opening.committing`). The two commute: the handled program read at a tape is the
handler over the program read at the tape.

`handled_resolved` is the general law, for any handler with a state that passes a sample on as
it is, takes no sample at any other operation, and passes each end on. `committing_resolved` is
the law at the handler that commits, where the programs of the commitments ask no sample: at a
`send` or a query of a kind the handler runs those programs and the line's `send`
(`sendAt_only`), and every other operation it performs.

SKELETON: real.
-/

@[expose] public section

namespace Demonstrandum.Opening

open Quod.Datum Demonstrandum OracleSpec OracleComp

variable {v : Vocabulary} {I : Interpretation v}

/-- **A handler that passes a sample on and leaves the tape at every other operation**: the
handled program, read at a tape, is the handler over the program at the tape. -/
theorem handled_resolved {σ α : Type} (handler : QueryImpl (signature I) (StateT σ (Process I)))
    (passes : ∀ (operation : Operation I), operation.declaration.key = Core.sample.key →
      ∀ state, (handler (.inl operation)).run state =
        ((·, state) <$> perform operation :
          Process I ((signature I).Range (.inl operation) × σ)))
    (untaken : ∀ (operation : Operation I), operation.declaration.key ≠ Core.sample.key →
      ∀ state, Untaken ((handler (.inl operation)).run state))
    (ends : ∀ which, handler (.inr which) =
      liftM (liftM ((signature I).query (.inr which)) : Process I (control.Range which)))
    (program : Process I α) (state : σ) (tape : Tape I) :
    resolved I tape ((simulateQ handler program).run state) =
      (simulateQ handler (resolved I tape program)).run state := by
  induction program using OracleComp.inductionOn generalizing state tape with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, resolved_pure]
  | query_bind asked next ih =>
    cases asked with
    | inl operation =>
      rw [simulateQ_run_query_bind]
      by_cases samples : operation.declaration.key = Core.sample.key
      · have coin := sample_isCoin operation samples
        erw [passes operation samples, bind_map_left]
        erw [resolved_sample operation samples coin, resolved_sample operation samples coin]
        exact ih _ state tape.rest
      · rw [resolved_bind (untaken operation samples state), resolved_other operation samples,
          simulateQ_run_query_bind]
        exact bind_congr fun answer => ih answer.1 answer.2 tape
    | inr which =>
      rw [end_bind, run_exit_passed _ which (ends which) state, resolved_exit, resolved_exit,
        run_exit_passed _ which (ends which) state]

/-- The line's `send` at a type asks the `send` and nothing else. -/
theorem sendAt_only (type : GroundTy) (value : El I.carrier type) :
    Effects.Only [Core.send.key] (sendAt I type value) := by
  unfold sendAt
  split
  next operation made =>
    exact Effects.Only.map (Effects.actualKey made ▸ only_perform operation) _
  next => exact .exit

/-- **The handler that commits, over a program read at a tape**, where the programs of the
commitments ask no sample. -/
theorem committing_resolved {α : Type} (g : Grounds) {keeps : OracleLabel → GroundTy}
    (programs : Programs I g keeps) {keys : List OperationKey} (apart : Core.sample.key ∉ keys)
    (commits : ∀ label payload, Effects.Only keys (programs.commit label payload))
    (presents : ∀ label payload kept index,
      Effects.Only keys (programs.present label payload kept index))
    (program : Process I α) (table : Handles OracleLabel (SavedOf I g keeps)) (tape : Tape I) :
    resolved I tape ((simulateQ (committing I g programs) program).run table) =
      (simulateQ (committing I g programs) (resolved I tape program)).run table := by
  refine handled_resolved _ (fun operation samples state => ?_)
    (fun operation other state => ?_) (fun which => rfl) program table tape
  · change (match operation.declaration.key with
      | .ofKind kind .send => _ | .ofKind _ .query => _ | _ => _) = _
    rw [samples]
    rfl
  · have beside : Core.sample.key ∉ Core.send.key :: keys :=
      fun member => (List.mem_cons.mp member).elim (by decide) apart
    have sends : ∀ type (value : El I.carrier type),
        Effects.Only (Core.send.key :: keys) (sendAt I type value) := fun type value =>
      (sendAt_only type value).mono fun _ member =>
        List.mem_singleton.mp member ▸ List.mem_cons_self
    change Untaken (match operation.declaration.key with
      | .ofKind kind .send => _ | .ofKind _ .query => _ | _ => _)
    split
    · refine Untaken.of_only beside ?_
      dsimp only
      split
      all_goals
        refine Effects.Only.bind (by first | exact .orEnd | exact .exit) fun payload =>
          Effects.Only.bind ((commits _ payload).mono (List.subset_cons_self _ _)) fun made =>
            Effects.Only.bind (sends _ _) fun _ => Effects.Only.bind .orEnd fun _ => .done
    · split
      · exact Untaken.of_only beside .exit
      · split
        · exact Untaken.of_only beside .exit
        · split
          · exact Untaken.of_only beside (Effects.Only.bind
              ((presents _ _ _ _).mono (List.subset_cons_self _ _)) fun _ =>
                Effects.Only.bind (sends _ _) fun _ => Effects.Only.bind .orEnd fun _ => .done)
          · exact Untaken.of_only beside .exit
    · exact Untaken.performed operation other state

end Demonstrandum.Opening

end
