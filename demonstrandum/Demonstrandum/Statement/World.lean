module

public import Demonstrandum.Probability
public import Demonstrandum.Semantics.Spec.Exits

/-!
# Worlds and adversaries

A game closes a process: a world answers the operations that the code leaves unbound (coins,
samples, the idealized operations of the model). An adversary is any process over the
operations that it is allowed, in the place of a set of roles; it has no exit.

What answers operations is one kind of thing: a handler with a state of its own that performs
other operations, the probability library's `QueryImpl.Stateful`. The meaning of a package, an
ideal implementation, the sides that answer a side of a run and a challenger are such handlers, and
they are put together by the library's composition: one after another, side by side, and side
by side along a route. A world is such a handler that provides an interface, as a package
does, and performs uniform draws only. It has no exit: what answers an operation cannot fail,
so the library's rules for two handlers apply to two worlds as they are. The route between
two worlds is computed from their interfaces. Holding a claim to the handles that a world
gave is the game's; a world holds nobody to a budget, which is a hypothesis on a player.

An operation that a world answers by drawing is answered at every coin type. An idealized
operation has a typed signature of its own, in which the constructions of the probability
library are stated, and a lens from its nodes into that signature.

The wire and draws are in Demonstrandum.Statement.Sampling. Message lookup is partial
and is handled separately by Demonstrandum.Statement.Execution.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {vocabulary : Vocabulary}

/-- What answers the operations of an interface. -/
structure World (I : Interpretation vocabulary) (provides : List OperationKey) where
  State : Type
  initial : State
  handler : QueryImpl.Stateful unifSpec (restrict I (within provides)) State

/-- The world of no operation. -/
def World.none (I : Interpretation vocabulary) : World I [] where
  State := Unit
  initial := ()
  handler := ⟨fun operation => by
    have inside := operation.property
    simp [within] at inside⟩

/-- A world of an interface answers a part of it. -/
def World.narrow {I : Interpretation vocabulary} {provides part : List OperationKey}
    (world : World I provides) (inside : ∀ key, part.contains key = true → provides.contains key = true) :
    World I part where
  State := world.State
  initial := world.initial
  handler := ⟨fun operation =>
    world.handler ⟨operation.val, inside _ operation.property⟩⟩

/-- The route of the operations of two interfaces together: to the first where it has the
operation, else to the second. -/
def route {I : Interpretation vocabulary} (first second : List OperationKey) :
    QueryImpl.Stateful.ExportRoute (restrict I (within (first ++ second)))
      (restrict I (within first)) (restrict I (within second)) where
  route operation :=
    if inFirst : within first operation.val = true then .inl ⟨⟨operation.val, inFirst⟩, Equiv.refl _⟩
    else .inr ⟨⟨operation.val, by
      have either := operation.property
      simp only [within, List.contains_append, Bool.or_eq_true] at either inFirst ⊢
      exact either.resolve_left inFirst⟩, Equiv.refl _⟩

/-- Two worlds together answer the operations of both interfaces; the first answers what both
have. It is the library's composition side by side, along the route. -/
def World.or {I : Interpretation vocabulary} {first second : List OperationKey}
    (left : World I first) (right : World I second) : World I (first ++ second) where
  State := left.State × right.State
  initial := (left.initial, right.initial)
  handler := QueryImpl.Stateful.parRoute (route first second) left.handler right.handler

/-- The run of a process over an interface under a world of it, from a state of the world:
its outcome, and the state that it leaves. A game whose referee runs code after a player runs
it so, from the state that the player left. -/
def World.runIn {I : Interpretation vocabulary} {provides : List OperationKey}
    (world : World I provides) {α : Type} (process : ProcessOver I provides α) :
    StateT world.State ProbComp (Except Ending α) :=
  (simulateQ (withExits world.handler) process).run

/-- The run of a process over an interface under a world of it: a closed computation of its
outcome. -/
def World.run {I : Interpretation vocabulary} {provides : List OperationKey}
    (world : World I provides) {α : Type} (process : ProcessOver I provides α) :
    ProbComp (Except Ending α) :=
  (world.runIn process).run' world.initial

/-- A node whose key is that of a declaration in scope is of that declaration: a key names
one declaration in every node. -/
theorem declaration_of_key (target declaration : OperationDecl) (naturals : List Nat)
    (types : List GroundTy) (admitted : admits vocabulary declaration naturals types = true)
    (found : vocabulary.operationInScope? target.key = some target)
    (same : [target.key].contains declaration.key = true) : declaration = target := by
  simp only [admits, Bool.and_eq_true, beq_iff_eq] at admitted
  have inScope := admitted.1.1.1
  have key : declaration.key = target.key := by simpa using same
  rw [key, found] at inScope
  exact (Option.some.inj inScope).symm

/-- An operation of a declaration that takes no naturals and no types is given by its arguments. -/
theorem exists_arguments {I : Interpretation vocabulary} {declaration : OperationDecl}
    (none : declaration.statics = ⟨0, []⟩)
    (found : vocabulary.operationInScope? declaration.key = some declaration)
    (operation : Operation I) (inside : within [declaration.key] operation = true) :
    ∃ (admitted : _) (arguments : _), operation = ⟨declaration, [], [], admitted, arguments⟩ := by
  obtain ⟨given, naturals, types, admitted, arguments⟩ := operation
  obtain rfl := declaration_of_key declaration given naturals types admitted found inside
  have sizes := admitted
  simp only [admits, Bool.and_eq_true, beq_iff_eq, none] at sizes
  obtain rfl := List.eq_nil_of_length_eq_zero sizes.1.1.2
  obtain rfl := List.eq_nil_of_length_eq_zero (length_of_admitsTypes _ _ sizes.1.2)
  exact ⟨admitted, arguments, rfl⟩

/-! ## Idealized operations -/

/-- A typed signature for the operations of an interface: each node is one query of the typed
signature. The constructions of the probability library (a lazily sampled random oracle, a
cache, a fork) are used at the typed signature. -/
structure Lens (I : Interpretation vocabulary) (provides : List OperationKey) where
  Index : Type
  typed : OracleSpec Index
  ask : QueryImpl (restrict I (within provides)) (OracleComp typed)

/-- The world that answers through a lens by an implementation of the typed signature. -/
def Lens.world {I : Interpretation vocabulary} {provides : List OperationKey}
    (lens : Lens I provides) {State : Type} (initial : State)
    (implementation : QueryImpl.Stateful unifSpec lens.typed State) : World I provides where
  State := State
  initial := initial
  handler := ⟨fun operation => simulateQ implementation (lens.ask operation)⟩

/-! ## Adversaries -/

/-- An adversary: at its inputs, a process over the operations that `allowed` holds of. It has
no exit: a run with an adversary ends by the code's exits or by the adversary's result. What
it is allowed is a predicate of a node and not only of a name, so it says on which channels
the adversary sends. -/
structure Adversary (I : Interpretation vocabulary) (allowed : Operation I → Bool) where
  run : List (Val I.carrier) → OracleComp (restrict I allowed) (Val I.carrier)

/-- An adversary as a process, to be run with the sides that answer it and under worlds. -/
def Adversary.process {I : Interpretation vocabulary} {allowed : Operation I → Bool}
    (adversary : Adversary I allowed) (inputs : List (Val I.carrier)) :
    Process I (Val I.carrier) :=
  simulateQ (⟨fun operation => perform operation.val⟩ :
    QueryImpl (restrict I allowed) (Process I)) (adversary.run inputs)

end

end Demonstrandum
