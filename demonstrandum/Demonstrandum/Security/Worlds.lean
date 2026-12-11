module

public import Demonstrandum.Security.Spec.World
public import Demonstrandum.Semantics.Exits

/-!
# One operation through a world

The world of a model is a nest of worlds side by side (`World.or`), narrowed to what a player
asks (`World.narrow`), with ideal implementations that answer through a lens (`Lens.world`).
Code runs under it kept to its interface (`confine`) and with its exits (`World.runIn`). These
are the equations of one operation through each of them.

Two worlds side by side answer an operation of the left interface by the left world, with the
right state as it was, and any other operation by the right world, with the left state as it
was. A narrowed world answers as the world does, and a world through a lens answers by the
implementation at the typed query that the lens gives. A process kept to an interface performs
an operation of the interface as the query of that operation, and an end as the query of the
end. A run with exits answers the query of an operation by the world and goes on with the
reply, ends with an exit at the query of one, and gives a value where the process does. A run
over a state of nothing, as the state of a world that keeps none, is its value beside that
state.

SKELETON: real.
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

/-! ## A state of nothing -/

/-- A run over a state of nothing is its value beside that state. -/
theorem StateT.run_of_unit {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (computation : StateT Unit m α) :
    computation.run () = (fun value => (value, ())) <$> computation.run' () := by
  rw [StateT.run'_eq, Functor.map_map]
  exact (id_map _).symm

end

end Demonstrandum
