module

public import Demonstrandum.Probability

/-!
# Worlds and adversaries

A game closes a process: a world answers the operations that the code leaves unbound (coins,
samples, the idealized operations of the model). An adversary is any process over the
operations that it is allowed, in the place of a set of roles; it has no exit.

What answers operations is one kind of thing: a handler with a state of its own that performs
other operations, the probability library's `QueryImpl.Stateful`. The meaning of a package, an
ideal implementation, a role as the peer of another and a challenger are such handlers, and
they are put together by the library's composition: one after another, side by side, and side
by side along a route. A world is such a handler that provides an interface, as a package
does, and performs uniform draws and the exits: the ideal implementation of an oracle message
rejects a query at a handle that it did not give. The route between two worlds is computed
from their interfaces.

An operation that a world answers by drawing is answered at every coin type. An idealized
operation has a typed signature of its own, in which the constructions of the probability
library are stated, and a lens from its nodes into that signature.

SKELETON: real. Owed: budgets as a predicate on a process, with the library's bound on
queries; that a drawn value is uniform; the lens of a declaration read back from its typed
signature; the law between the cost of code and the queries of its meaning.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {vocabulary : Vocabulary}

/-- What a world performs itself: uniform draws, and the exits. -/
abbrev chance := unifSpec + control

/-- What answers the operations of an interface. -/
structure World (I : Interpretation vocabulary) (provides : List OperationKey) where
  State : Type
  initial : State
  handler : QueryImpl.Stateful chance (restrict I (within provides)) State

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

/-- An implementation over uniform draws as one that a world takes: it performs no exit. -/
def drawing {ι : Type} {spec : OracleSpec ι} {State : Type}
    (implementation : QueryImpl spec (StateT State ProbComp)) :
    QueryImpl.Stateful chance spec State :=
  ⟨fun asked => StateT.mk fun state =>
    (liftM ((implementation asked).run state) : OracleComp chance _)⟩

/-- The run of a process over an interface under a world of it: a closed computation of its
outcome. An exit of the code and an exit of the world both end the run. -/
def World.run {I : Interpretation vocabulary} {provides : List OperationKey}
    (world : World I provides) {α : Type} (process : ProcessOver I provides α) :
    ProbComp (Except Exit α) := do
  let outcome ← (simulateQ (withExits (QueryImpl.id' unifSpec))
    ((simulateQ (withExits world.handler) process).run.run' world.initial)).run
  pure (outcome >>= id)

/-! ## Drawing -/

/-- A sequence drawn item by item. -/
def drawSequence {carrier : Carriers} : (length : Nat) → (item : Fin length → GroundTy) →
    ((position : Fin length) → ProbComp (El carrier (item position))) →
      ProbComp ((position : Fin length) → El carrier (item position))
  | 0, _, _ => pure fun position => position.elim0
  | length + 1, item, each => do
    let first ← each 0
    let others ← drawSequence length (fun position => item position.succ)
      fun position => each position.succ
    return Fin.cases first others

/-- Uniform draws from the primitive coin types of a vocabulary. -/
structure Sampling (I : Interpretation vocabulary) where
  primitive : (key : Key) → coinType vocabulary key = true → SampleableType (I.carrier key)

mutual

/-- A value of a coin type, drawn. -/
def Sampling.draw {I : Interpretation vocabulary} (sampling : Sampling I) :
    (type : GroundTy) → isCoin (coinType vocabulary) type = true → ProbComp (El I.carrier type)
  | .bool, _ => ($ᵗ Bool : ProbComp Bool)
  | .bounded 0, positive => absurd positive (by simp [isCoin])
  | .bounded (bound + 1), _ => ($[0..bound] : ProbComp (Fin (bound + 1)))
  | .primitive key, declared =>
    letI := sampling.primitive key declared
    ($ᵗ I.carrier key : ProbComp (I.carrier key))
  | .sequence length item, all =>
    drawSequence length item fun position =>
      sampling.draw (item position) (List.all_eq_true.mp all position (List.mem_finRange position))
  | .tuple items, all => sampling.drawAll items all
  | .nat, coin | .bytes, coin | .variant _, coin | .handle _ _, coin =>
    absurd coin (by simp [isCoin])
termination_by structural type => type

/-- A value of each coin type of a list, drawn. -/
def Sampling.drawAll {I : Interpretation vocabulary} (sampling : Sampling I) :
    (types : List GroundTy) → isCoinAll (coinType vocabulary) types = true →
      ProbComp (ElAll I.carrier types)
  | [], _ => pure ()
  | type :: rest, all => do
    let first ← sampling.draw type (Bool.and_eq_true_iff.mp all).1
    let others ← sampling.drawAll rest (Bool.and_eq_true_iff.mp all).2
    return (first, others)
termination_by structural types => types

end

/-- The one type of an operation whose only static parameter is a coin type. -/
abbrev coinOf (types : List GroundTy) : GroundTy :=
  ((types.map fun type (_ : List Nat) => type).getD 0 fun _ => .tuple []) []

/-- The type of a node of such an operation is a coin type: the node is admitted. -/
theorem isCoin_coinOf (declaration : OperationDecl) (naturals : List Nat) (types : List GroundTy)
    (one : declaration.statics.types = [.coin])
    (admitted : admits vocabulary declaration naturals types = true) :
    isCoin (coinType vocabulary) (coinOf types) = true := by
  simp only [admits, Bool.and_eq_true, one] at admitted
  have coin := admitted.1.2
  cases types with
  | nil => simp [admitsTypes] at coin
  | cons type rest =>
    cases rest with
    | nil => simpa [admitsTypes, coinOf] using coin
    | cons _ _ => simp [admitsTypes] at coin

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

/-- The world of the verifier's coins: each is drawn from its type. -/
def Sampling.coins {I : Interpretation vocabulary} (sampling : Sampling I) :
    World I [Core.coin.key] where
  State := Unit
  initial := ()
  handler := ⟨fun operation => by
    obtain ⟨⟨declaration, naturals, types, admitted, _⟩, inside⟩ := operation
    have same := declaration_of_key Core.coin declaration naturals types admitted rfl inside
    subst same
    exact liftM (liftM (sampling.draw (coinOf types)
      (isCoin_coinOf Core.coin naturals types rfl admitted)) : OracleComp chance _)⟩

/-- The world of a role's private samples. -/
def Sampling.samples {I : Interpretation vocabulary} (sampling : Sampling I) :
    World I [Core.sample.key] where
  State := Unit
  initial := ()
  handler := ⟨fun operation => by
    obtain ⟨⟨declaration, naturals, types, admitted, _⟩, inside⟩ := operation
    have same := declaration_of_key Core.sample declaration naturals types admitted rfl inside
    subst same
    exact liftM (liftM (sampling.draw (coinOf types)
      (isCoin_coinOf Core.sample naturals types rfl admitted)) : OracleComp chance _)⟩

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
    (implementation : QueryImpl.Stateful chance lens.typed State) : World I provides where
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

/-- An adversary as a process, to be run with a peer and under worlds. -/
def Adversary.process {I : Interpretation vocabulary} {allowed : Operation I → Bool}
    (adversary : Adversary I allowed) (inputs : List (Val I.carrier)) :
    Process I (Val I.carrier) :=
  simulateQ (⟨fun operation => perform operation.val⟩ :
    QueryImpl (restrict I allowed) (Process I)) (adversary.run inputs)

/-- How many operations of each name a process may make. -/
abbrev Budget := OperationKey → Nat

end

end Demonstrandum
