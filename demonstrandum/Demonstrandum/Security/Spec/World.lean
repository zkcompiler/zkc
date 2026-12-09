module

public import Demonstrandum.Probability

/-!
# Worlds and adversaries

A game closes a process: a world answers the operations that the code leaves unbound (coins,
samples, the idealized operations of the model). An adversary is any process over an interface
in the place of a set of roles.

SKELETON: real. Owed: budgets as a predicate on a process (HOLE(security.world.budget)).
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- What answers the operations that `handled` holds of. -/
structure World (I : Interpretation) (handled : Operation I → Prop) where
  State : Type
  initial : State
  handler : QueryImpl (restrict I handled) (StateT State ProbComp)

/-- An adversary: at its inputs, a process over an interface. -/
structure Adversary (I : Interpretation) (interface : List Key) where
  run : List (Val I.carrier) → ProcessOver I interface (Val I.carrier)

/-- How many operations of each key a process may make. -/
abbrev Budget := Key → Nat

end

end Demonstrandum
