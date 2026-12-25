module

public import Demonstrandum.Bridge.Program.Samples
public import Demonstrandum.Bridge.World.Worlds

/-!
# A run with samples is a run at a tape

A model answers a `sample` by a draw of its own and changes nothing of its state
(`Model.sample_step`). So every outcome of the model's run of a program is an outcome of its run
of the program at some tape (`Model.run_resolved`): the tape holds, in order, the values that the
run drew. The tape is chosen per outcome, so a sample may depend on what the program heard before
it. Nothing is asked of what the model draws.

A goal of completeness that holds of the program at every tape therefore holds of the program.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {vocabulary : Vocabulary}

namespace Model

variable (model : Model vocabulary)

/-- A sample is no operation of the store. -/
theorem sample_ordinary (operation : Operation model.interpretation)
    (samples : operation.declaration.key = Core.sample.key) :
    within (storeKeys vocabulary) operation = false := by
  refine Bool.eq_false_iff.mpr fun hit => ?_
  simp only [within, storeKeys, List.contains_iff_mem, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false, samples] at hit
  obtain ⟨kind, -, same | same⟩ := hit <;> cases same

/-- **Every outcome of a run is an outcome of the run at a tape**: of the model's run of a
program from a state, every outcome is one of its run, from that state, of the program with its
samples read from some tape. -/
theorem run_resolved {α : Type} (base : Tape model.interpretation)
    (process : Process model.interpretation α) (state : model.world.State) :
    ∀ ended ∈ support ((Execution.run model.services process).run state),
      ∃ tape, ended ∈ support ((Execution.run model.services
        (resolved model.interpretation tape process)).run state) := by
  classical
  induction process using OracleComp.inductionOn generalizing state with
  | pure value => exact fun ended member => ⟨base, member⟩
  | query_bind asked next ih =>
    cases asked with
    | inl operation =>
      intro ended member
      by_cases samples : operation.declaration.key = Core.sample.key
      · have coin := sample_isCoin operation samples
        have inside : within model.serviceKeys operation = true := by
          simp [within, serviceKeys, samples]
        have inSample : within [Core.sample.key] operation = true := by
          simp [within, samples]
        obtain ⟨said, sent, installed, rfl⟩ := model.state_cases state
        erw [Execution.run_service_bind model.services operation
          (model.sample_ordinary operation samples) inside, StateT.run_bind,
          model.sample_step operation inside inSample said sent installed,
          bind_map_left, mem_support_bind_iff] at member
        obtain ⟨value, -, later⟩ := member
        obtain ⟨rest, found⟩ := ih value _ ended later
        let tape : Tape model.interpretation := fun place type => match place with
          | 0 => if same : type = ⟨operation.reply, coin⟩ then same ▸ value else rest 0 type
          | place + 1 => rest place type
        have first : tape 0 ⟨operation.reply, coin⟩ = value :=
          dite_eq_left_of_eq_true (eq_true rfl)
        refine ⟨tape, ?_⟩
        rw [resolved_sample operation samples coin, first]
        exact found
      · erw [Execution.run_perform_bind, mem_support_bind_iff] at member
        obtain ⟨step, first, later⟩ := member
        rcases step with ⟨which | answer, after⟩
        · erw [mem_support_pure_iff] at later
          refine ⟨base, ?_⟩
          rw [resolved_other operation samples]
          erw [Execution.run_perform_bind, mem_support_bind_iff]
          exact ⟨_, first, by erw [mem_support_pure_iff]; exact later⟩
        · obtain ⟨tape, found⟩ := ih answer after ended later
          refine ⟨tape, ?_⟩
          rw [resolved_other operation samples]
          erw [Execution.run_perform_bind, mem_support_bind_iff]
          exact ⟨_, first, found⟩
    | inr which =>
      intro ended member
      refine ⟨base, ?_⟩
      rw [end_bind] at member ⊢
      rw [resolved_exit]
      exact member

end Model

end

end Demonstrandum
