module

public import Demonstrandum.Bridge.World.Held
public import Demonstrandum.Bridge.World.Services
public import Demonstrandum.Semantics.Checked.EffectBound
public import Demonstrandum.Semantics.Exits

/-!
# The run of code whose services answer as a function

The services of an assembly are random functions. A run of code gets an answer from them that they
draw, or one that they hold since they gave it before. So the state that a run leaves holds every
answer that the run was given, and those that were given before it.

- **A state agrees with a function** where each answer that the services hold is the function's
  (`Assembly.Agrees`). The first state of a game holds none, so it agrees with every function
  (`Assembly.agrees_initial`).
- **A run that leaves such a state is the run at the function** (`Assembly.run_answered`): it ends
  as `Process.answered` says. The state in which it began agrees with the function too, since the
  services lose no answer.
- **There is such a run** from each state that agrees with a function that answers every operation
  (`Assembly.exists_run`), where each service can follow any function (`World.FollowsAny`).

These are laws of the runs that are possible. None says how likely one is.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {v : Vocabulary} {I : Interpretation v}

namespace Ideal.Reference

variable {target other : Ideal I} {all : List (Ideal I)}

/-- The state of a service is the one to which it is set. -/
theorem get_set (ref : Reference target all) (state : (together all).State)
    (value : target.world.State) : ref.get (ref.set state value) = value := by
  induction ref with
  | here => rfl
  | there _ _ ih => exact ih state.2

/-- A state in which a service is set to where it is, is the same state. -/
theorem set_get (ref : Reference target all) (state : (together all).State) :
    ref.set state (ref.get state) = state := by
  induction ref with
  | here => rfl
  | there _ _ ih => exact congrArg (Prod.mk state.1) (ih state.2)

/-- Two references are one, or the second service stays where it is when the first is set. -/
theorem same_or_apart (one : Reference target all) (two : Reference other all) :
    (∃ same : other = target, same ▸ two = one) ∨
      ∀ (state : (together all).State) (value : target.world.State),
        two.get (one.set state value) = two.get state := by
  induction one with
  | here =>
    cases two with
    | here => exact .inl ⟨rfl, rfl⟩
    | there => exact .inr fun _ _ => rfl
  | there _ _ ih =>
    cases two with
    | here => exact .inr fun _ _ => rfl
    | there _ two =>
      rcases ih two with ⟨rfl, rfl⟩ | apart
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr fun state value => apart state.2 value

/-- Each service begins in its first state. -/
theorem get_initial (ref : Reference target all) :
    ref.get (together all).initial = target.world.initial := by
  induction ref with
  | here => rfl
  | there _ _ ih => exact ih

/-- The operations of services together are each of a service among them. -/
theorem exists_of_provides : {all : List (Ideal I)} → {operation : Operation I} →
    operation.declaration.key ∈ all.flatMap (·.provides) →
    ∃ (target : Ideal I) (_ : Reference target all),
      within target.provides operation = true
  | first :: rest, operation, inside => by
    rcases List.mem_append.mp (List.flatMap_cons ▸ inside) with here | later
    · exact ⟨first, .here rest, List.contains_iff_mem.mpr here⟩
    · obtain ⟨target, ref, provided⟩ := exists_of_provides later
      exact ⟨target, .there first ref, provided⟩

end Ideal.Reference

namespace Assembly

variable {a : Assembly v}

/-- **A state of the model's world agrees with a function**: each answer that the services hold is
the function's. They hold an answer to an operation where code that performs it gets that answer for
certain and the state is as it was. -/
@[expose] def Agrees (a : Assembly v) (answer : AnswerFunction a.model.interpretation)
    (state : a.model.world.State) : Prop :=
  ∀ (operation : Operation a.model.interpretation) (reply),
    operation.declaration.key ∈ a.model.ideals.flatMap (·.provides) →
    (Execution.run a.model.services (perform operation)).run state = pure (.ok reply, state) →
      answer operation = some reply

/-- A state agrees with a function where the state of each service does. -/
theorem agrees_iff (valid : a.valid = true) {answer : AnswerFunction a.model.interpretation}
    {said : List (Val a.model.interpretation.carrier)} {sent : List (Sent a.model.interpretation)}
    {installed : (Ideal.together a.model.ideals).State} :
    a.Agrees answer (a.model.state said sent installed) ↔
      ∀ (target : Ideal a.model.interpretation) (ref : Ideal.Reference target a.model.ideals),
        target.world.Agrees answer (ref.get installed) := by
  have holds {target : Ideal a.model.interpretation} (ref : Ideal.Reference target a.model.ideals)
      (operation : Operation a.model.interpretation)
      (inside : within target.provides operation = true) (reply) :
      (Execution.run a.model.services (perform operation)).run (a.model.state said sent installed) =
          pure (.ok reply, a.model.state said sent installed) ↔
        target.world.Holds ⟨operation, inside⟩ reply (ref.get installed) := by
    have step := run_service_bind valid ref operation inside pure said sent installed
    rw [bind_pure] at step
    rw [step]
    refine (OracleComp.bind_eq_pure_iff _ _ _).trans ?_
    constructor
    · rintro ⟨⟨given, after⟩, is, same⟩
      have both := Prod.ext_iff.mp ((OracleComp.pure_inj _ _).mp same)
      have there : ref.set installed after = installed :=
        congrArg (fun state : a.model.world.State => state.services.2.2.2) both.2
      rw [World.Holds, is, ← Except.ok.inj both.1, ← there, ref.get_set]
      rfl
    · exact fun held => ⟨(reply, ref.get installed), held, congrArg
        (fun installed => (pure (.ok reply, a.model.state said sent installed) :
          ProbComp (Except Ending _ × a.model.world.State))) (ref.set_get installed)⟩
  constructor
  · intro agrees target ref operation reply held
    exact agrees operation.val reply (List.mem_flatMap.mpr
      ⟨target, ref.mem, List.contains_iff_mem.mp operation.property⟩)
      ((holds ref operation.val operation.property reply).mpr held)
  · intro agrees operation reply provided held
    obtain ⟨target, ref, inside⟩ := Ideal.Reference.exists_of_provides provided
    exact agrees target ref ⟨operation, inside⟩ reply ((holds ref operation inside reply).mp held)

/-- **The first state of a game agrees with every function**, since the services hold nothing. -/
theorem agrees_initial (valid : a.valid = true) (answer : AnswerFunction a.model.interpretation) :
    a.Agrees answer a.model.world.initial := by
  refine (agrees_iff valid (said := []) (sent := [])
    (installed := (Ideal.together a.model.ideals).initial)).mpr ?_
  intro target ref operation reply held
  rw [ref.get_initial] at held
  obtain ⟨recipe, -, rfl⟩ := List.mem_map.mp ref.mem
  exact absurd held (recipe.remembers.fresh _ _)

/-- **A run that leaves a state that agrees with a function is the run at the function**, and the
state in which it began agrees with the function too. The process performs operations of the services
alone. -/
theorem run_answered (valid : a.valid = true) {answer : AnswerFunction a.model.interpretation}
    {α : Type} {process : Process a.model.interpretation α}
    (only : Effects.Only (a.model.ideals.flatMap (·.provides)) process)
    {first last : a.model.world.State} {ended : Except Ending α}
    (possible : (ended, last) ∈ support ((Execution.run a.model.services process).run first))
    (agrees : a.Agrees answer last) :
    a.Agrees answer first ∧ process.answered answer = some ended := by
  induction process using OracleComp.inductionOn generalizing first with
  | pure value =>
    cases (Set.ext_iff.mp (support_pure _) _).mp possible
    exact ⟨agrees, rfl⟩
  | query_bind node rest ih =>
    cases node with
    | inr which =>
      have done := (congrArg (fun run => (ended, last) ∈ support run)
        (Execution.run_exit_bind a.model.services which rest first)).mp possible
      cases (Set.ext_iff.mp (support_pure _) _).mp done
      exact ⟨agrees, withExits_exit_bind _ which rest⟩
    | inl operation =>
      obtain ⟨target, ref, inside⟩ := Ideal.Reference.exists_of_provides only.1
      obtain ⟨said, sent, installed, rfl⟩ := a.model.state_cases first
      have done := (congrArg (fun run => (ended, last) ∈ support run)
        (run_service_bind valid ref operation inside rest said sent installed)).mp possible
      obtain ⟨⟨reply, after⟩, step, goes⟩ := (mem_support_bind_iff _ _ _).mp done
      obtain ⟨here, ends⟩ := ih reply (only.2 reply) goes
      have each := (agrees_iff valid).mp here
      have remembers : target.world.Remembers := by
        obtain ⟨recipe, -, rfl⟩ := List.mem_map.mp ref.mem
        exact recipe.remembers
      have next : target.world.Agrees answer after := ref.get_set installed after ▸ each target ref
      refine ⟨(agrees_iff valid).mpr fun other two => ?_, ?_⟩
      · rcases ref.same_or_apart two with ⟨rfl, rfl⟩ | apart
        · exact fun operation reply held => next operation reply (remembers.kept held step)
        · exact apart installed after ▸ each other two
      · refine (withExits_operation_bind (base := operations a.model.interpretation) ⟨answer⟩
          operation rest).trans ?_
        change (answer operation).bind _ = _
        rw [next ⟨operation, inside⟩ reply (remembers.after step)]
        exact ends

/-- **From each state that agrees with a function there is a run that leaves such a state**, where
the function answers every operation of the services and each service can follow any function. -/
theorem exists_run (valid : a.valid = true)
    (follows : ∀ service ∈ a.model.ideals, service.world.FollowsAny)
    {answer : AnswerFunction a.model.interpretation}
    (answers : ∀ operation : Operation a.model.interpretation,
      operation.declaration.key ∈ a.model.ideals.flatMap (·.provides) → (answer operation).isSome)
    {α : Type} {process : Process a.model.interpretation α}
    (only : Effects.Only (a.model.ideals.flatMap (·.provides)) process)
    {first : a.model.world.State} (agrees : a.Agrees answer first) :
    ∃ ended last, (ended, last) ∈ support ((Execution.run a.model.services process).run first) ∧
      a.Agrees answer last := by
  induction process using OracleComp.inductionOn generalizing first with
  | pure value => exact ⟨.ok value, first, (Set.ext_iff.mp (support_pure _) _).mpr rfl, agrees⟩
  | query_bind node rest ih =>
    cases node with
    | inr which =>
      refine ⟨.error which, first, ?_, agrees⟩
      refine (congrArg (fun run : ProbComp (Except Ending α × a.model.world.State) =>
        (Except.error which, first) ∈ support run)
          (Execution.run_exit_bind a.model.services which rest first)).mpr ?_
      exact (Set.ext_iff.mp (support_pure _) _).mpr rfl
    | inl operation =>
      obtain ⟨target, ref, inside⟩ := Ideal.Reference.exists_of_provides only.1
      obtain ⟨said, sent, installed, rfl⟩ := a.model.state_cases first
      have each := (agrees_iff valid).mp agrees
      obtain ⟨reply, answered⟩ := Option.isSome_iff_exists.mp (answers operation only.1)
      obtain ⟨after, step, next⟩ :=
        follows target ref.mem answer ⟨operation, inside⟩ reply _ answered (each target ref)
      obtain ⟨ended, last, goes, here⟩ := ih reply (only.2 reply)
        (first := a.model.state said sent (ref.set installed after))
        ((agrees_iff valid).mpr fun other two => by
          rcases ref.same_or_apart two with ⟨rfl, rfl⟩ | apart
          · exact (two.get_set installed after).symm ▸ next
          · exact (apart installed after).symm ▸ each other two)
      exact ⟨ended, last, (congrArg (fun run => (ended, last) ∈ support run)
        (run_service_bind valid ref operation inside rest said sent installed)).mpr
          ((mem_support_bind_iff _ _ _).mpr ⟨(reply, after), step, goes⟩), here⟩

end Assembly

end

end Demonstrandum
