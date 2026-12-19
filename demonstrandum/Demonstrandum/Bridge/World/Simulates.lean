module

public import Demonstrandum.Substrate

/-!
# The law of a package: one equation for each operation, lifted to every program

A package and the theory of what it does are both handlers of a program's operations, each
with a state of its own. The law of a package is one equation for each operation: answered by
the theory from any state of the theory and then projected, the operation is answered as the
package answers it from the projected state (`Simulates`). The theory's state holds what a
property reads (what was heard, what was asked, a log), and the package's state is what the
code keeps; the projection forgets what the code does not keep.

The equation is lifted to every program once, by induction over the free monad
(`Simulates.run`): a program run under the theory and projected at the end is the program run
under the package. So the law of a package is proved for each of its operations, at any state,
and never for a program; and a property of a program run under the package reads the theory's
run of it.

A handler that keeps a state at every operation keeps it over every program: the run from that
state is the program under the handler without a state, with the state beside its value
(`run_of_keeps`).

SKELETON: real.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

/-- A package's handler is simulated by a theory's handler through a projection of states:
from every state of the theory, an operation answered by the theory and then projected is the
operation answered by the package from the projected state. -/
structure Simulates {ι : Type} {spec : OracleSpec.{0, 0} ι} {m : Type → Type} [Monad m]
    {σ τ : Type} (package : QueryImpl spec (StateT σ m)) (theory : QueryImpl spec (StateT τ m))
    (project : τ → σ) : Prop where
  step : ∀ query state,
    Prod.map id project <$> (theory query).run state = (package query).run (project state)

end

public section

/-- The law of a package, lifted to every program: run under the theory and projected at the
end, a program is the program run under the package from the projected state. -/
theorem Simulates.run {ι : Type} {spec : OracleSpec.{0, 0} ι} {m : Type → Type} [Monad m]
    [LawfulMonad m] {σ τ : Type} {package : QueryImpl spec (StateT σ m)}
    {theory : QueryImpl spec (StateT τ m)} {project : τ → σ}
    (law : Simulates package theory project) {α : Type} (program : OracleComp spec α)
    (state : τ) :
    Prod.map id project <$> (simulateQ theory program).run state =
      (simulateQ package program).run (project state) :=
  map_run_simulateQ_eq_of_query_map_eq theory package project law.step program state

/-- **A handler that keeps a state at every operation keeps it over every program**: where each
operation answered from the state is an answer of a handler without a state, with the state
beside it, the run of a program from the state is the program under that handler, with the
state beside its value. -/
theorem run_of_keeps {ι : Type} {spec : OracleSpec.{0, 0} ι} {m : Type → Type} [Monad m]
    [LawfulMonad m] {σ : Type} (stateful : QueryImpl spec (StateT σ m)) (state : σ)
    (plain : QueryImpl spec m)
    (keeps : ∀ query, (stateful query).run state = (·, state) <$> plain query)
    {α : Type} (program : OracleComp spec α) :
    (simulateQ stateful program).run state = (·, state) <$> simulateQ plain program := by
  induction program using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t oa ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, map_bind, keeps, bind_map_left]
    exact bind_congr fun x => ih x

end

end Demonstrandum
