module

public import Demonstrandum.Probability
public import Demonstrandum.Semantics.Spec.Exits
public import Demonstrandum.Semantics.Spec.Kind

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

SKELETON: real. Owed: that a drawn value is uniform; that code checked at a role's program
asks the store only through a handle that a send of the run replied, so that the store's
answer by choice is never reached; the lens of a declaration read back from its typed
signature; the counts of a world's classes read from the cost of code (that a meaning
performs within its cost is `Demonstrandum.meaning_within_cost`).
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

/-! ## Drawing -/

/-- Uniform draws from the primitive coin types of a vocabulary. -/
structure Sampling (I : Interpretation vocabulary) where
  primitive : (key : Key) → vocabulary.coinType key = true → SampleableType (I.carrier key)

mutual

/-- A value of a coin type, drawn. -/
def Sampling.draw {I : Interpretation vocabulary} (sampling : Sampling I) :
    (type : GroundTy) → type.isCoin vocabulary.coinType = true → ProbComp (El I.carrier type)
  | .bool, _ => ($ᵗ Bool : ProbComp Bool)
  | .bounded 0, positive => absurd positive (by simp [GroundTy.isCoin])
  | .bounded (bound + 1), _ => ($[0..bound] : ProbComp (Fin (bound + 1)))
  | .primitive key, declared =>
    letI := sampling.primitive key declared
    ($ᵗ I.carrier key : ProbComp (I.carrier key))
  | .sequence length item, all =>
    collect length fun position =>
      sampling.draw (item position) (everyPosition_eq_true.mp all position)
  | .tuple items, all => sampling.drawAll items all
  | .nat, coin | .bytes, coin | .variant _, coin | .handle _ _ _, coin =>
    absurd coin (by simp [GroundTy.isCoin])
termination_by structural type => type

/-- A value of each coin type of a list, drawn. -/
def Sampling.drawAll {I : Interpretation vocabulary} (sampling : Sampling I) :
    (types : List GroundTy) → GroundTy.isCoinAll vocabulary.coinType types = true →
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
    GroundTy.isCoin vocabulary.coinType (coinOf types) = true := by
  simp only [admits, Bool.and_eq_true, one] at admitted
  have coin := admitted.1.2
  cases types with
  | nil => simp [admitsTypes] at coin
  | cons type rest =>
    cases rest with
    | nil =>
      simp only [admitsTypes, ofClass, Bool.and_true, Bool.and_eq_true] at coin
      exact coin.2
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

/-- The world of an operation that is answered by a draw from its one type, a coin type. -/
def Sampling.drawn {I : Interpretation vocabulary} (sampling : Sampling I)
    (declaration : OperationDecl) (one : declaration.statics.types = [.coin])
    (reply : declaration.reply = Core.T)
    (found : vocabulary.operationInScope? declaration.key = some declaration) :
    World I [declaration.key] where
  State := Unit
  initial := ()
  handler := ⟨fun operation => by
    obtain ⟨⟨actual, naturals, types, admitted, _⟩, inside⟩ := operation
    have same := declaration_of_key declaration actual naturals types admitted found inside
    subst same
    show StateT Unit ProbComp
      (El I.carrier ((Statics.ofTypes naturals types).ground actual.reply))
    rw [reply]
    exact liftM (sampling.draw (coinOf types) (isCoin_coinOf actual naturals types one admitted))⟩

/-- The world of the verifier's coins: each is drawn from its type. -/
def Sampling.coins {I : Interpretation vocabulary} (sampling : Sampling I) :
    World I [Core.coin.key] :=
  sampling.drawn Core.coin rfl rfl rfl

/-- The world of a role's private samples. -/
def Sampling.samples {I : Interpretation vocabulary} (sampling : Sampling I) :
    World I [Core.sample.key] :=
  sampling.drawn Core.sample rfl rfl rfl

/-! ## The wire -/

/-- The world of the wire: what a role says in public is on the public transcript, and its
operation has no other answer. The state is what was said, in order, in the universal form.
A run of all the roles of an interaction still performs what they say in public, once each;
this world is what closes those nodes. A coin is the verifier's draw and an oracle message
is its store's: they are other worlds. -/
def World.wire (I : Interpretation vocabulary) : World I [Core.send.key] where
  State := List (Val I.carrier)
  initial := []
  handler := ⟨fun operation => by
    obtain ⟨⟨actual, naturals, types, admitted, arguments⟩, inside⟩ := operation
    have same := declaration_of_key Core.send actual naturals types admitted rfl inside
    subst same
    exact StateT.mk fun said =>
      pure ((), said ++ (encodeAll I.carrier _ arguments).head?.toList)⟩

/-! ## The store of the oracle messages

An oracle message is sent once and asked through its handle. The store is the ideal
implementation of every kind of a vocabulary: it holds what was sent, a send answers a handle
that names the message by its place among the messages sent, and a query answers by the read
of the kind (`Interpretation.read`), which is the one holder of what a query answers. So the
store is no choice of a model: it is built from the interpretation.

A handle is typed by its label, and the store reads a message at the label of the handle
that asks. A query whose handle names no message of its label has no answer to be read: the
handle was not the reply of a send in this run. Code has no such handle (a handle is the
reply of a send or of a receipt of a kind and of nothing else), but a process written by hand
may, and a world answers every node; the store then answers some value of the reply type,
which is not computed. -/

/-- The operations that the store answers: the send and the query of each kind. The receipt
of a kind is no node of a run of all the roles: the side that hears gets the reply of the
send. -/
def storeKeys (vocabulary : Vocabulary) : List OperationKey :=
  vocabulary.kinds.flatMap fun kind => [.ofKind kind.key .send, .ofKind kind.key .query]

/-- A message that was sent: its label and its payload. -/
abbrev Sent (I : Interpretation vocabulary) : Type := (label : OracleLabel) × PayloadOf I label

/-- What a send adds to the messages sent, and the handle value that it replies: the name is
the place of the message. None where the payload does not read at the label. -/
def Sent.add (I : Interpretation vocabulary) (sent : List (Sent I)) (label : OracleLabel)
    (payload : Val I.carrier) : Option (Val I.carrier × List (Sent I)) :=
  (decode I.carrier (label.payload vocabulary) payload).map fun typed =>
    (.handle label.kind label.naturals label.types sent.length, sent ++ [⟨label, typed⟩])

/-- The answer to a query at a label and a name, by the read of the kind. None where the
name is of no message of the label, or the position does not read at the label. -/
def Sent.answer (I : Interpretation vocabulary) (sent : List (Sent I)) (label : OracleLabel)
    (name : Nat) (position : Val I.carrier) : Option (Val I.carrier) :=
  match sent[name]?, decode I.carrier (label.index vocabulary) position with
  | some ⟨held, payload⟩, some index =>
    if same : held = label then
      some (encode I.carrier _ (I.read label (same ▸ payload) index))
    else none
  | _, _ => none

/-- What the store does at a node, on universal values: the reply and the messages sent
after it. None where the node is no send and no query of a kind, or has no answer to be
read. -/
def Sent.step (I : Interpretation vocabulary) (sent : List (Sent I)) (operation : Operation I) :
    Option (Val I.carrier × List (Sent I)) :=
  match operation.declaration.key, encodeAll I.carrier _ operation.arguments with
  | .ofKind kind .send, [payload] =>
    Sent.add I sent ⟨kind, operation.naturals, operation.types⟩ payload
  | .ofKind _ .query, [.handle kind naturals types name, position] =>
    (Sent.answer I sent ⟨kind, naturals, types⟩ name position).map (·, sent)
  | _, _ => none

/-- The store: the world of the sends and the queries of every kind of the vocabulary. -/
noncomputable def World.store (I : Interpretation vocabulary) : World I (storeKeys vocabulary) where
  State := List (Sent I)
  initial := []
  handler := ⟨fun operation => StateT.mk fun sent =>
    pure (((Sent.step I sent operation.val).bind fun step =>
        (decode I.carrier operation.val.reply step.1).map (·, step.2)).getD
      (Classical.choice (nonempty_of_hasValue I _ operation.val.hasReply), sent))⟩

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
