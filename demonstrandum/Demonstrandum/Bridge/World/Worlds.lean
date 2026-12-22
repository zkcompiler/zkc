module

public import Demonstrandum.Statement.Execution
public import Demonstrandum.Statement.Model

/-!
# One operation through a world

The world of a model is a nest of worlds side by side (`World.or`), narrowed to what a player
asks (`World.narrow`), with ideal implementations that answer through a lens (`Lens.world`).
The code runner (`Execution.run`) adds the partial table transition and preserves both
states at an exit.

Two worlds side by side answer an operation of the left interface by the left world, with the
right state as it was, and any other operation by the right world, with the left state as it
was. A narrowed world answers as the world does. A run with exits answers the query of an
operation by the world and goes on with the reply, ends with an exit at the query of one, and
gives a value where the process does. A run over a state of nothing, as the state of a world
that keeps none, is its value beside that state.

The code equations distinguish ordinary services, message operations and explicit exits.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-! ## Routing -/

section Routing

variable {first second : List OperationKey}

/-- Two worlds side by side answer an operation of the left interface by the left world, and
leave the right state as it was. -/
theorem World.or_handler_run_of_left (left : World I first) (right : World I second)
    (operation : { operation : Operation I // within (first ++ second) operation = true })
    (inFirst : within first operation.val = true) (state : left.State × right.State) :
    ((left.or right).handler operation).run state =
      (fun result => (result.1, (result.2, state.2))) <$>
        (left.handler ⟨operation.val, inFirst⟩).run state.1 := by
  simp [World.or, QueryImpl.Stateful.parRoute, QueryImpl.Stateful.parRouteWith, route, inFirst]
  rfl

/-- Two worlds side by side answer an operation that is not of the left interface by the
right world, and leave the left state as it was. -/
theorem World.or_handler_run_of_right (left : World I first) (right : World I second)
    (operation : { operation : Operation I // within (first ++ second) operation = true })
    (notFirst : within first operation.val = false) (inSecond : within second operation.val = true)
    (state : left.State × right.State) :
    ((left.or right).handler operation).run state =
      (fun result => (result.1, (state.1, result.2))) <$>
        (right.handler ⟨operation.val, inSecond⟩).run state.2 := by
  simp [World.or, QueryImpl.Stateful.parRoute, QueryImpl.Stateful.parRouteWith, route, notFirst]
  rfl

variable {provides part : List OperationKey}

/-- A narrowed world answers an operation of the part as the world answers it. -/
@[simp] theorem World.narrow_handler (world : World I provides)
    (inside : ∀ key, part.contains key = true → provides.contains key = true)
    (operation : { operation : Operation I // within part operation = true }) :
    (world.narrow inside).handler operation =
      world.handler ⟨operation.val, inside _ operation.property⟩ := rfl

end Routing

/-! ## An operation and an end under a handler -/

section Handler

variable {α : Type}

/-- A handler of the one signature answers an operation, performed, as it answers its query. -/
theorem simulateQ_perform {m : Type → Type} [Monad m] [LawfulMonad m]
    (handler : QueryImpl (signature I) m) (operation : Operation I) :
    simulateQ handler (perform operation) = handler (.inl operation) :=
  simulateQ_spec_query handler (.inl operation)

/-- A handler of the one signature answers an end as it answers its query, and nothing
follows. -/
theorem simulateQ_exit {m : Type → Type} [Monad m] [LawfulMonad m]
    (handler : QueryImpl (signature I) m) (which : Ending) :
    simulateQ handler (exit which : Process I α) =
      handler (.inr which) >>= fun impossible => nomatch impossible := by
  have step : simulateQ handler (liftM ((signature I).query (.inr which)) : Process I Empty) =
      handler (.inr which) := simulateQ_spec_query handler (.inr which)
  rw [exit, simulateQ_bind, step]
  exact congrArg _ (funext fun impossible => nomatch impossible)

end Handler

/-! ## Running code with the shared state -/

namespace Execution

variable {keys part : List OperationKey} (base : World I keys) {α β : Type}

theorem withTable_handler (op : { op : Operation I // within keys op = true })
    (sent : List (Sent I)) (state : base.State) :
    ((withTable base).handler op).run ⟨sent, state⟩ =
      (fun result => (result.1, (⟨sent, result.2⟩ : State base))) <$>
        (base.handler op).run state := rfl

@[simp] theorem run_pure (value : α) :
    run base (pure value : Process I α) = pure (.ok value) := rfl

/-- A second phase continues from the first one's state on a return only. -/
theorem run_bind (first : Process I α) (rest : α → Process I β) :
    run base (first >>= rest) =
      (run base first >>= fun result => match result with
        | .ok value => run base (rest value)
        | .error which => pure (.error which)) := by
  dsimp only [run]
  erw [simulateQ_bind, ExceptT.run_bind]
  congr 1
  funext result
  cases result <;> rfl

theorem run_perform_bind (op : Operation I) (rest : El I.carrier op.reply → Process I α)
    (st : State base) :
    (run base (perform op >>= rest)).run st =
    (((handle base op).run).run st >>= fun r =>
      match r.1 with
      | .ok answer => (run base (rest answer)).run r.2
      | .error e => pure (.error e, r.2)) := by
  dsimp only [run]
  erw [simulateQ_bind, simulateQ_perform, ExceptT.run_bind, StateT.run_bind]
  congr 1
  funext r
  rcases r with ⟨_ | _, state⟩ <;> rfl

theorem run_exit_bind (e : Ending) (k : Empty → Process I α) (st : State base) :
    (run base (liftM ((signature I).query (.inr e)) >>= k)).run st =
      pure (.error e, st) := by
  dsimp only [run]
  erw [simulateQ_query_bind]
  rfl

@[simp] theorem run_exit (which : Ending) :
    run base (exit which : Process I α) = pure (.error which) := by
  dsimp only [run]
  erw [simulateQ_exit]
  rfl

/-- Code and a public caller see the same ordinary service transition. -/
theorem run_service_bind (op : Operation I)
    (ordinary : within (storeKeys vocabulary) op = false)
    (inside : within keys op = true)
    (rest : El I.carrier op.reply → Process I α) :
    run base (perform op >>= rest) =
      (withTable base).handler ⟨op, inside⟩ >>= fun reply => run base (rest reply) := by
  dsimp only [run]
  erw [simulateQ_bind, simulateQ_perform, ExceptT.run_bind]
  change ((handle base op).run >>= _) = _
  simp only [handle, ordinary, Bool.false_eq_true, ite_false, inside, dite_true, ExceptT.run_mk]
  erw [bind_map_left]
  rfl

end Execution

/-- The interface to states does not depend on the nesting of composed handlers. -/
theorem Model.state_cases (model : Model vocabulary) (s : model.world.State) :
    ∃ said sent installed, s = model.state said sent installed := by
  obtain ⟨sent, said, ⟨⟩, ⟨⟩, installed⟩ := s
  exact ⟨said, sent, installed, rfl⟩

/-! ## A state of nothing -/

/-- A run over a state of nothing is its value beside that state. -/
theorem StateT.run_of_unit {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (computation : StateT Unit m α) :
    computation.run () = (fun value => (value, ())) <$> computation.run' () := by
  rw [StateT.run'_eq, Functor.map_map]
  exact (id_map _).symm

/-! ## The public services of a model -/

namespace Model

variable (model : Model vocabulary)

/-- Only the selected service state changes at an ideal request. -/
theorem ideal_step (op : Operation model.interpretation)
    (inside : within model.serviceKeys op = true)
    (routed : within (model.ideals.flatMap (·.provides)) op = true)
    (apart : within [Core.send.key, Core.coin.key, Core.sample.key] op = false)
    (said : List (Val model.interpretation.carrier)) (sent : List (Sent model.interpretation))
    (installed : (Ideal.together model.ideals).State) :
    (model.world.handler ⟨op, inside⟩).run (model.state said sent installed) =
      (fun answer => (answer.1, model.state said sent answer.2)) <$>
        ((Ideal.together model.ideals).handler ⟨op, routed⟩).run installed := by
  simp only [within, List.contains_cons, List.contains_nil, Bool.or_false,
    Bool.or_eq_false_iff] at apart
  unfold state world services
  erw [Execution.withTable_handler, World.or_handler_run_of_right,
    World.or_handler_run_of_right, World.or_handler_run_of_right]
  · erw [Functor.map_map, Functor.map_map, Functor.map_map]
    rfl
  all_goals simp only [within, List.contains_append, List.contains_cons, List.contains_nil,
    Bool.or_false, apart.1, apart.2.1, apart.2.2, Bool.false_or]
  all_goals exact routed

/-- Private sampling changes no component of the shared state. -/
theorem sample_step (op : Operation model.interpretation)
    (inside : within model.serviceKeys op = true)
    (inSample : within [Core.sample.key] op = true)
    (said : List (Val model.interpretation.carrier)) (sent : List (Sent model.interpretation))
    (installed : (Ideal.together model.ideals).State) :
    (model.world.handler ⟨op, inside⟩).run (model.state said sent installed) =
      (fun value => (value, model.state said sent installed)) <$>
        (model.sampling.samples.handler ⟨op, inSample⟩).run' () := by
  have key : op.declaration.key = Core.sample.key := by simpa [within] using inSample
  unfold state world services
  erw [Execution.withTable_handler, World.or_handler_run_of_right, World.or_handler_run_of_right,
    World.or_handler_run_of_left]
  · erw [StateT.run_of_unit, Functor.map_map, Functor.map_map, Functor.map_map, Functor.map_map]
    rfl
  all_goals simp +decide [within, key]

end Model

end

end Demonstrandum
