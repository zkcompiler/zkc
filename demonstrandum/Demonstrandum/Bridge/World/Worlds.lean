module

public import Demonstrandum.Statement.Execution
public import Demonstrandum.Statement.Model
import Demonstrandum.Semantics.Exits

/-!
# One operation through a world

The world of a model is a nest of worlds side by side (`World.or`), narrowed to what a player
asks (`World.narrow`), with ideal implementations that answer through a lens (`Lens.world`).
The code runner (`Execution.run`) adds the partial table transition and preserves both
states at an exit. Processes over total services alone can also use `World.runIn`.

Two worlds side by side answer an operation of the left interface by the left world, with the
right state as it was, and any other operation by the right world, with the left state as it
was. A narrowed world answers as the world does, and a world through a lens answers by the
implementation at the typed query that the lens gives. A process kept to an interface performs
an operation of the interface as the query of that operation, and an end as the query of the
end. A run with exits answers the query of an operation by the world and goes on with the
reply, ends with an exit at the query of one, and gives a value where the process does. A run
over a state of nothing, as the state of a world that keeps none, is its value beside that
state.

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

/-- A world through a lens answers an operation by the implementation at what the lens asks. -/
@[simp] theorem Lens.world_handler (lens : Lens I provides) {State : Type} (initial : State)
    (implementation : QueryImpl.Stateful unifSpec lens.typed State)
    (operation : { operation : Operation I // within provides operation = true }) :
    (lens.world initial implementation).handler operation =
      simulateQ implementation (lens.ask operation) := rfl

end Routing

/-! ## A process kept to an interface -/

section Confine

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

variable {interface : List OperationKey}

/-- A process kept to an interface gives a value where the process does. -/
@[simp] theorem confine_pure (value : α) :
    confine I interface (pure value : Process I α) = pure value := rfl

/-- A process kept to an interface performs an operation of the interface as the query of that
operation, and goes on kept to it. -/
theorem confine_perform_bind (operation : Operation I) (inside : within interface operation = true)
    (rest : El I.carrier operation.reply → Process I α) :
    confine I interface (perform operation >>= rest) =
      liftM ((precise I interface).query (.inl ⟨operation, inside⟩)) >>= fun reply =>
        confine I interface (rest reply) := by
  rw [confine, simulateQ_bind, simulateQ_perform]
  exact congrArg (· >>= _) (dite_eq_left inside)

/-- A process kept to an interface ends at an end of the process, as the query of that end. -/
theorem confine_exit (which : Ending) :
    confine I interface (exit which : Process I α) =
      (liftM ((precise I interface).query (.inr which)) : ProcessOver I interface Empty) >>=
        fun impossible => nomatch impossible := by
  rw [confine, simulateQ_exit]
  exact congrArg₂ (fun first rest => first >>= rest) rfl
    (funext fun impossible => nomatch impossible)

end Confine

/-! ## A run with exits -/

section Run

variable {provides : List OperationKey} {α : Type}

/-- A run with exits gives the value of a process that gives a value. -/
@[simp] theorem World.runIn_pure (world : World I provides) (value : α) :
    world.runIn (pure value : ProcessOver I provides α) = pure (.ok value) := by
  simp [World.runIn]

/-- A run with exits answers the query of an operation by the world, and goes on with the
reply. -/
theorem World.runIn_query_bind (world : World I provides)
    (operation : { operation : Operation I // within provides operation = true })
    (rest : (precise I provides).Range (.inl operation) → ProcessOver I provides α) :
    world.runIn (liftM ((precise I provides).query (.inl operation)) >>= rest) =
      world.handler operation >>= fun reply => world.runIn (rest reply) :=
  withExits_operation_bind world.handler operation rest

/-- A run with exits ends with an exit at the query of one, whatever follows. -/
theorem World.runIn_exit_bind (world : World I provides) (which : Ending)
    (rest : (precise I provides).Range (.inr which) → ProcessOver I provides α) :
    world.runIn (liftM ((precise I provides).query (.inr which)) >>= rest) =
      pure (.error which) :=
  withExits_exit_bind world.handler which rest

/-- Code kept to the interface of a world, run under it, gives the value of code that gives a
value. -/
@[simp] theorem World.runIn_confine_pure (world : World I provides) (value : α) :
    world.runIn (confine I provides (pure value : Process I α)) = pure (.ok value) := by
  rw [confine_pure, World.runIn_pure]

/-- Code kept to the interface of a world, run under it, answers an operation of the interface
by the world and goes on with the reply. -/
theorem World.runIn_confine_perform_bind (world : World I provides) (operation : Operation I)
    (inside : within provides operation = true)
    (rest : El I.carrier operation.reply → Process I α) :
    world.runIn (confine I provides (perform operation >>= rest)) =
      world.handler ⟨operation, inside⟩ >>= fun reply =>
        world.runIn (confine I provides (rest reply)) := by
  rw [confine_perform_bind operation inside, World.runIn_query_bind]

/-- Code kept to the interface of a world, run under it, ends with an end of the code. -/
@[simp] theorem World.runIn_confine_exit (world : World I provides) (which : Ending) :
    world.runIn (confine I provides (exit which : Process I α)) = pure (.error which) := by
  rw [confine_exit]
  exact World.runIn_exit_bind world which _

end Run

/-! ## Running code with the shared state -/

namespace Execution

variable {keys part : List OperationKey} (base : World I keys) {α β : Type}

theorem withTable_handler (op : { op : Operation I // within keys op = true })
    (sent : List (Sent I)) (state : base.State) :
    ((withTable base).handler op).run ⟨sent, state⟩ =
      (fun result => (result.1, (⟨sent, result.2⟩ : State base))) <$>
        (base.handler op).run state := rfl

/-- A public call changes only the state of the underlying services. -/
theorem public_step (inside : ∀ k, part.contains k = true → keys.contains k = true)
    (op : { op : Operation I // within part op = true })
    (sent : List (Sent I)) (state : base.State) :
    (((withTable base).narrow inside).handler op).run ⟨sent, state⟩ =
      (fun result => (result.1, (⟨sent, result.2⟩ : State base))) <$>
        (base.handler ⟨op.val, inside _ op.property⟩).run state := rfl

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

theorem run_uncovered (op : Operation I)
    (ordinary : within (storeKeys vocabulary) op = false)
    (outside : within keys op = false)
    (rest : El I.carrier op.reply → Process I α) (state : State base) :
    (run base (perform op >>= rest)).run state = pure (.error .fault, state) := by
  rw [run_perform_bind]
  simp [handle, ordinary, outside]

end Execution

theorem Model.initial (model : Model vocabulary) :
    model.world.initial = model.state [] [] (Ideal.together model.ideals).initial := rfl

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

theorem Ideal.single_step (ideal : Ideal I) (op : Operation I)
    (inside : within ([ideal].flatMap (·.provides)) op = true)
    (provided : within ideal.provides op = true) (state : ideal.world.State) :
    ((Ideal.together [ideal]).handler ⟨op, inside⟩).run (ideal.single state) =
      (fun answer => (answer.1, ideal.single answer.2)) <$>
        (ideal.world.handler ⟨op, provided⟩).run state := by
  exact World.or_handler_run_of_left ideal.world (World.none I) ⟨op, inside⟩ provided (state, ())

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
