module

public import Demonstrandum.Probability

/-!
# Worlds and adversaries

A game closes a process: a world answers the operations that the code leaves unbound (coins,
samples, the idealized operations of the model). An adversary is any process over an interface
in the place of a set of roles; it has no exit.

A world answers a set of operations, given by a predicate. Worlds of different operations are
put together; a world of more operations answers fewer. An operation that a world answers by
drawing is answered at every coin type. An idealized operation has a typed signature of its
own, in which the constructions of the probability library are stated, and a lens from its
nodes into that signature.

SKELETON: real. Owed: budgets as a predicate on a process; that a drawn value is uniform; the
lens of a declaration read back from its typed signature.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/-- What answers the operations that `handled` holds of. -/
structure World (I : Interpretation) (handled : Operation I → Prop) where
  State : Type
  initial : State
  handler : QueryImpl (restrict I handled) (StateT State ProbComp)

/-- A world of more operations answers fewer. -/
def World.narrow {I : Interpretation} {handled allowed : Operation I → Prop}
    (world : World I handled) (implies : ∀ operation, allowed operation → handled operation) :
    World I allowed where
  State := world.State
  initial := world.initial
  handler := ⟨fun operation => world.handler ⟨operation.val, implies _ operation.property⟩⟩

open Classical in
/-- Two worlds together answer the operations of either; the first answers what both do. -/
noncomputable def World.or {I : Interpretation} {first second : Operation I → Prop}
    (left : World I first) (right : World I second) :
    World I (fun operation => first operation ∨ second operation) where
  State := left.State × right.State
  initial := (left.initial, right.initial)
  handler := ⟨fun operation => do
    let state ← get
    if inFirst : first operation.val then
      let (reply, next) ← liftM ((left.handler ⟨operation.val, inFirst⟩).run state.1)
      set (next, state.2)
      return reply
    else
      let (reply, next) ←
        liftM ((right.handler ⟨operation.val, operation.property.resolve_left inFirst⟩).run state.2)
      set (state.1, next)
      return reply⟩

/-! ## Drawing -/

/-- A sequence drawn item by item. -/
def drawSequence {carrier : Carriers} (item : Nat → GroundTy) :
    (length : Nat) → ((position : Nat) → position < length → ProbComp (El carrier (item position))) →
      ProbComp ((position : Fin length) → El carrier (item position))
  | 0, _ => pure fun position => position.elim0
  | length + 1, each => do
    let last ← each length (Nat.lt_succ_self length)
    let before ← drawSequence item length fun position below =>
      each position (Nat.lt_succ_of_lt below)
    return fun position =>
      if below : position.val < length then before ⟨position.val, below⟩
      else
        cast (congrArg (fun index => El carrier (item index))
          (Nat.eq_of_lt_succ_of_not_lt position.isLt below).symm) last

/-- Uniform draws from the primitive coin types of an interpretation. -/
structure Sampling (I : Interpretation) where
  primitive : (key : Key) → I.coin key = true → SampleableType (I.carrier key)

mutual

/-- A value of a coin type, drawn. -/
def Sampling.draw {I : Interpretation} (sampling : Sampling I) :
    (type : GroundTy) → isCoin I.coin type = true → ProbComp (El I.carrier type)
  | .bool, _ => ($ᵗ Bool : ProbComp Bool)
  | .bounded 0, positive => absurd positive (by simp [isCoin])
  | .bounded (bound + 1), _ => ($[0..bound] : ProbComp (Fin (bound + 1)))
  | .primitive key, declared =>
    letI := sampling.primitive key declared
    ($ᵗ I.carrier key : ProbComp (I.carrier key))
  | .sequence item length, all =>
    drawSequence item length fun position below =>
      sampling.draw (item position)
        (List.all_eq_true.mp all position (List.mem_range.mpr below))
  | .tuple items, all => sampling.drawAll items all
  | .nat, coin | .bytes, coin | .variant _, coin | .handle _ _, coin =>
    absurd coin (by simp [isCoin])
termination_by structural type => type

/-- A value of each coin type of a list, drawn. -/
def Sampling.drawAll {I : Interpretation} (sampling : Sampling I) :
    (types : List GroundTy) → isCoinAll I.coin types = true → ProbComp (ElAll I.carrier types)
  | [], _ => pure ()
  | type :: rest, all => do
    let first ← sampling.draw type (Bool.and_eq_true_iff.mp all).1
    let others ← sampling.drawAll rest (Bool.and_eq_true_iff.mp all).2
    return (first, others)
termination_by structural types => types

end

/-- An operation of `declaration`, whose reply is its first family, a coin family, at static
values that meet it. -/
def Draws {I : Interpretation} (declaration : OperationDecl) (operation : Operation I) : Prop :=
  operation.declaration = declaration ∧ operation.Meets

/-- The world of the verifier's coins: each is drawn from its type. -/
def Sampling.coins {I : Interpretation} (sampling : Sampling I) : World I (Draws Core.coin) where
  State := Unit
  initial := ()
  handler := ⟨fun
    | ⟨⟨_, statics, _⟩, ⟨rfl, meets⟩⟩ =>
      liftM (sampling.draw ((statics.families.getD 0 fun _ => .tuple []) [])
        (meets.coins 0 ⟨0, true⟩ rfl rfl []))⟩

/-- The world of a role's private samples. -/
def Sampling.samples {I : Interpretation} (sampling : Sampling I) :
    World I (Draws Core.sample) where
  State := Unit
  initial := ()
  handler := ⟨fun
    | ⟨⟨_, statics, _⟩, ⟨rfl, meets⟩⟩ =>
      liftM (sampling.draw ((statics.families.getD 0 fun _ => .tuple []) [])
        (meets.coins 0 ⟨0, true⟩ rfl rfl []))⟩

/-! ## Idealized operations -/

/-- A typed signature for the operations that `handled` holds of: each node is one query of
the typed signature. The constructions of the probability library (a lazily sampled random
oracle, a cache, a fork) are used at the typed signature. -/
structure Lens (I : Interpretation) (handled : Operation I → Prop) where
  Index : Type
  typed : OracleSpec Index
  ask : QueryImpl (restrict I handled) (OracleComp typed)

/-- The world that answers through a lens by an implementation of the typed signature. -/
def Lens.world {I : Interpretation} {handled : Operation I → Prop} (lens : Lens I handled)
    {State : Type} (initial : State) (implementation : QueryImpl lens.typed (StateT State ProbComp)) :
    World I handled where
  State := State
  initial := initial
  handler := ⟨fun operation => simulateQ implementation (lens.ask operation)⟩

/-! ## Adversaries -/

/-- An adversary: at its inputs, a process over the operations that `allowed` holds of. It has
no exit: a run with an adversary ends by the code's exits or by the adversary's result. -/
structure Adversary (I : Interpretation) (allowed : Operation I → Prop) where
  run : List (Val I.carrier) → OracleComp (restrict I allowed) (Val I.carrier)

/-- How many operations of each name a process may make. -/
abbrev Budget := OperationKey → Nat

end

end Demonstrandum
