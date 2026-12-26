module

public import Demonstrandum.Bridge.World.RandomOracle
public import Demonstrandum.Bridge.World.Services
public import Demonstrandum.Semantics.Checked.EffectBound
public import Demonstrandum.Semantics.Exits
public import Demonstrandum.Semantics.Spec.Answered

/-!
# The run of code where a function answers

A random function draws a value where it is asked first, and gives that value wherever it is asked
again. So a world whose random functions hold a value for every operation draws nothing: from there
it answers as one function does.

- From a state, a world *gives the answers of a function* where each operation of an interface gets
  the function's answer and the state is as it was (`Execution.Gives`).
- **A run from such a state is the run at the function** (`Model.runs_answered`): it ends as
  `Process.answered` says, and it leaves the state.
- **Each function that answers every operation has such a state** (`Assembly.exists_gives`), in the
  world of a valid assembly each of whose services holds any function (`Ideal.HoldsAny`). A random
  function does where no two operations ask it at one input (`Ideal.Port.holdsAny`).

Each law is of the runs from a state that is given. None says how likely the state is.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {v : Vocabulary} {I : Interpretation v} {keys : List OperationKey} {α : Type}

namespace Execution

/-- **From a state, a world gives the answers of a function** to the operations of an interface:
each gets the function's answer, and the state is as it was. -/
@[expose] def Gives (base : World I keys) (answer : AnswerFunction I) (asked : List OperationKey)
    (held : State base) : Prop :=
  ∀ operation : Operation I, operation.declaration.key ∈ asked →
    ∃ reply, answer operation = some reply ∧
      ((handle base operation).run).run held = pure (.ok reply, held)

/-- **A run from a state that gives the answers of a function is the run at the function**, and it
leaves the state. -/
theorem run_answered {base : World I keys} {answer : AnswerFunction I} {asked : List OperationKey}
    {held : State base} (gives : Gives base answer asked held) {process : Process I α}
    (only : Effects.Only asked process) :
    ∃ ended, process.answered answer = some ended ∧
      (run base process).run held = pure (ended, held) := by
  induction process using OracleComp.inductionOn with
  | pure value => exact ⟨.ok value, rfl, rfl⟩
  | query_bind node rest ih =>
    cases node with
    | inr which =>
      have done := run_exit_bind base which rest held
      simp only [OracleSpec.query_def] at done
      exact ⟨.error which, withExits_exit_bind _ which rest, done⟩
    | inl operation =>
      obtain ⟨reply, answered, handled⟩ := gives operation only.1
      obtain ⟨ended, ends, ran⟩ := ih reply (only.2 reply)
      refine ⟨ended, (withExits_operation_bind (base := operations I) ⟨answer⟩ operation
        rest).trans ?_,
        (run_perform_bind base operation rest held).trans ?_⟩
      · change (answer operation).bind _ = _
        rw [answered]
        exact ends
      · rw [handled, pure_bind]
        exact ran

end Execution

namespace Ideal

/-- From a state, a service gives the answers of a function to every operation that it answers, and
the state is as it was. -/
@[expose] def Gives (service : Ideal I) (answer : AnswerFunction I)
    (held : service.world.State) : Prop :=
  ∀ operation : {operation : Operation I // within service.provides operation = true},
    ∃ reply, answer operation.val = some reply ∧
      (service.world.handler operation).run held = pure (reply, held)

/-- **A service holds any function**: whatever function answers all of its operations, from some
state the service gives that function's answers. A random function does, where no two operations ask
it at one input (`Port.holdsAny`). -/
@[expose] def HoldsAny (service : Ideal I) : Prop :=
  ∀ answer : AnswerFunction I,
    (∀ operation : Operation I, within service.provides operation = true →
      (answer operation).isSome) →
    ∃ held, service.Gives answer held

/-- A random function that is asked where its table holds a value gives the value, and its table is
as it was. -/
theorem Port.answer_held {X Y : Type} [DecidableEq X] [SampleableType Y] (port : Port I keys X Y)
    (operation : {operation : Operation I // within keys operation = true})
    {table : (X →ₒ Y).QueryCache} {value : Y}
    (held : table (port.project operation).val = some value) :
    (port.world.handler operation).run table =
      pure (cast (port.project operation).property value, table) := by
  rw [Port.answer]
  erw [QueryImpl.withCaching_run_some _ held]
  rfl

/-- **A random function whose operations have their inputs apart holds any function**: its table is
that of the function's answers. -/
theorem Port.holdsAny {X Y : Type} [DecidableEq X] [SampleableType Y] (name : ServiceName)
    (port : Port I name.operations X Y)
    (apart : ∀ first second : {operation : Operation I // within name.operations operation = true},
      (port.project first).val = (port.project second).val → first = second) :
    (randomOracle name port).HoldsAny := by
  classical
  intro answer answers
  let value (operation : {operation : Operation I // within name.operations operation = true}) :
      Y :=
    cast (port.project operation).property.symm
      ((answer operation.val).get (answers operation.val operation.property))
  let table : (X →ₒ Y).QueryCache := ⟨fun input =>
    if asked : ∃ operation, (port.project operation).val = input then some (value asked.choose)
    else none⟩
  refine ⟨table, fun operation => ⟨_, (Option.some_get (answers _ operation.property)).symm, ?_⟩⟩
  have here : ∃ other, (port.project other).val = (port.project operation).val := ⟨operation, rfl⟩
  have holds : table (port.project operation).val = some (value operation) := by
    change (if asked : ∃ other, (port.project other).val = (port.project operation).val then
      some (value asked.choose) else none) = _
    rw [dite_eq_left here, apart _ _ here.choose_spec]
  have back : cast (port.project operation).property (value operation) =
      (answer operation.val).get (answers operation.val operation.property) := by simp [value]
  exact (port.answer_held operation holds).trans
    (congrArg (fun reply => pure (reply, table)) back)

namespace Reference

variable {target : Ideal I} {all : List (Ideal I)}

/-- A state in which a service is set to where it is, is the same state. -/
theorem set_get (ref : Reference target all) (state : (together all).State) :
    ref.set state (ref.get state) = state := by
  induction ref with
  | here => rfl
  | there _ _ ih => exact congrArg (Prod.mk state.1) (ih state.2)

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

end Reference

/-- States from which services give the answers of a function are one state of them together. -/
theorem together_gives (answer : AnswerFunction I) : (all : List (Ideal I)) →
    (∀ service ∈ all, ∃ held, service.Gives answer held) →
    ∃ held : (together all).State, ∀ (target : Ideal I) (ref : Reference target all),
      target.Gives answer (ref.get held)
  | [], _ => ⟨(), fun _ ref => nomatch ref⟩
  | first :: rest, each => by
    obtain ⟨here, gives⟩ := each first List.mem_cons_self
    obtain ⟨later, others⟩ := together_gives answer rest fun service inside =>
      each service (List.mem_cons_of_mem _ inside)
    refine ⟨(here, later), fun target ref => ?_⟩
    cases ref with
    | here => exact gives
    | there _ ref => exact others target ref

end Ideal

/-- **From some state, the world of a valid assembly gives the answers of a function** that answers
all the operations of its services, where each service holds any function. -/
theorem Assembly.exists_gives {a : Assembly v} (valid : a.valid = true)
    (holds : ∀ service ∈ a.model.ideals, service.HoldsAny)
    (answer : AnswerFunction a.model.interpretation)
    (answers : ∀ operation : Operation a.model.interpretation,
      operation.declaration.key ∈ a.model.ideals.flatMap (·.provides) →
      (answer operation).isSome) :
    ∃ held : a.model.world.State,
      Execution.Gives a.model.services answer (a.model.ideals.flatMap (·.provides)) held := by
  obtain ⟨installed, gives⟩ := Ideal.together_gives answer a.model.ideals fun service inside =>
    holds service inside answer fun operation provides => answers operation
      (List.mem_flatMap.mpr ⟨service, inside, List.contains_iff_mem.mp provides⟩)
  refine ⟨a.model.state [] [] installed, fun operation inside => ?_⟩
  obtain ⟨target, ref, provides⟩ := Ideal.Reference.exists_of_provides inside
  obtain ⟨reply, answered, handled⟩ := gives target ref ⟨operation, provides⟩
  refine ⟨reply, answered, ?_⟩
  have provided : within a.model.serviceKeys operation = true := by
    have deep := ref.provided _ provides
    simp only [within, Model.serviceKeys, List.contains_append, Bool.or_eq_true] at deep ⊢
    exact Or.inr (Or.inr (Or.inr deep))
  have stepped : (a.model.world.handler ⟨operation, provided⟩).run
      (a.model.state [] [] installed) = pure (reply, a.model.state [] [] installed) := by
    refine (Assembly.service_step valid ref operation provided provides [] [] installed).trans ?_
    refine (congrArg _ handled).trans ((map_pure _ _).trans ?_)
    exact congrArg (fun state => pure (reply, a.model.state [] [] state)) (ref.set_get installed)
  simp only [Execution.handle, Assembly.service_ordinary valid ref operation provides,
    Bool.false_eq_true, ite_false, provided, dite_true, ExceptT.run_mk]
  exact (StateT.run_map _ _ _).trans (congrArg _ stepped)

/-- **The run of checked code from a state that gives the answers of a function** to the operations
of its interface ends as the code's process does at the function, and it leaves the state. -/
theorem Model.runs_answered {model : Model v} {code : Resolved} {statement : Bool}
    (checked : code.checked v statement = true) {answer : AnswerFunction model.interpretation}
    {held : model.world.State}
    (gives : Execution.Gives model.services answer code.signature.interface.keys held)
    (naturals : List Nat) (values : List (Val model.interpretation.carrier)) :
    ∃ ended, (meaning model.interpretation code naturals values).answered answer = some ended ∧
      (model.runs code naturals values).run held = pure (ended, held) :=
  Execution.run_answered gives
    (Effects.of_checked model.interpretation statement code checked naturals values)

end

end Demonstrandum
