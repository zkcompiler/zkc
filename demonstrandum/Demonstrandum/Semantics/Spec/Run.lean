module

public import Demonstrandum.Semantics.Spec.Eval
public import Demonstrandum.Semantics.Spec.Exits

/-!
# The run of an interaction

The program of a set of roles is a process. Some of its nodes concern the roles outside: it
says something in public or hears it, and it sends to a role outside in private or gets what
one sent. Every other node is its own.

The run of two sides is one construction. A process of one side becomes what answers the
other: a handler whose state is what is left of the process, the library's handler with a
state. Asked at a node that concerns it, it runs its process up to the next node that
concerns the asker, and the two nodes meet: what is said in public is performed once, as the
operation of the one who says it, and both go on; a private send gives its value to the one
who gets it and performs nothing. Two nodes that do not meet end the run by a rejection: a
side that is asked out of turn rejects. What a side hears is read at the type of its own
node, whatever type the other side said it at: a value that does not read there ends the run
by a rejection.

So an honest prover with an honest verifier, an adversary with an honest verifier and an
honest prover with an adversary are one shape, `link`. What the two sides say in public is
still a node of their run, and so is a private send to a role outside both.

A run is of two sides, and a side is a set of roles with one program. Three programs that are
run by `link` twice have no one run: the result depends on which two are put together first.
Two roles that say nothing to each other, put together, come in one order, the nodes of the
one that asks first; where the third takes their nodes in another order the run is a
rejection, though all three are honest. So `link` is not the run of roles that are deployed
apart from each other, which is not defined here.

The order of the run: between two nodes that concern the other side, the asker's own nodes
come first. So the run of the programs of two sets of roles of a description and the program
of their union may differ in the order of the two sides' own operations, and are not equal as
processes.

SKELETON: real. Owed, with the interpreter: the law that relates the two. It is an equality
of outcomes: under every world whose answers to the own operations of the two sides commute,
the run of the two programs and the program of the union have the same outcome.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-- An operation, performed. -/
def perform (operation : Operation I) : Process I (El I.carrier operation.reply) :=
  liftM ((signature I).query (.inl operation))

/-- An exit: the run ends here, at any type. -/
def exit (which : Exit) {α : Type} : Process I α :=
  (liftM ((signature I).query (.inr which)) : Process I Empty) >>= fun impossible =>
    nomatch impossible

/-- A universal value read at a type; a rejection where there is none or it does not read. -/
def readAt (type : GroundTy) (value : Option (Val I.carrier)) : Process I (El I.carrier type) :=
  match value.bind (decode I.carrier type) with
  | some typed => pure typed
  | none => exit .reject

/-- The first value that a node carries. -/
def Operation.given (operation : Operation I) : Option (Val I.carrier) :=
  (encodeAll I.carrier _ operation.arguments).head?

/-- What the roles outside hear of a node that says something, at its reply. -/
def Operation.said (operation : Operation I) (reply : El I.carrier operation.reply) :
    Core.Said → Option (Val I.carrier)
  | .given => operation.given
  | .reply => some (encode I.carrier _ reply)

/-! ## The nodes that concern the other side -/

/-- How a node of one side concerns the other. -/
inductive Crossing where
  /-- It says something in public, which the other hears by the operation `hearing`. -/
  | says (hearing : OperationKey) (said : Core.Said)
  /-- It hears what a role outside it says in public. -/
  | hears
  /-- It sends to a role of the other side in private. -/
  | tells
  /-- It gets what a role of the other side sent to it in private. -/
  | told

/-- How a node of the side that plays the roles at the addresses `own` concerns the side that
plays those at `other`; none for a node of its own. A private send concerns the other side
where its channel runs between the two. -/
def crossing (own other : List Nat) (operation : Operation I) : Option Crossing :=
  match Core.publicPart operation.declaration.key with
  | some (.says hearing said) => some (.says hearing said)
  | some .hears => some .hears
  | none =>
    match operation.naturals with
    | [sender, receiver] =>
      if operation.declaration.key = Core.sendTo.key && own.contains sender &&
          other.contains receiver then some .tells
      else if operation.declaration.key = Core.receiveFrom.key && other.contains sender &&
          own.contains receiver then some .told
      else none
    | _ => none

/-- Two nodes meet, one of each side: what the run performs, and the reply of each. None
where they do not meet. What is said in public is performed as the node of the one who says
it; what both hear is performed once; a private send performs nothing. Whether two nodes
meet is decided by their keys and, for a private send, its channel; the value that crosses
is then read at the type of the node that hears it. -/
def meet (own other : List Nat) (asked standing : Operation I) :
    Option (Process I (El I.carrier asked.reply × El I.carrier standing.reply)) :=
  match crossing own other asked, crossing other own standing with
  | some (.says hearing said), some .hears =>
    if standing.declaration.key = hearing then some do
      let reply ← perform asked
      let heard ← readAt standing.reply (asked.said reply said)
      pure (reply, heard)
    else none
  | some .hears, some (.says hearing said) =>
    if asked.declaration.key = hearing then some do
      let reply ← perform standing
      let heard ← readAt asked.reply (standing.said reply said)
      pure (heard, reply)
    else none
  | some .hears, some .hears =>
    if asked.declaration.key = standing.declaration.key then some do
      let reply ← perform asked
      let same ← readAt standing.reply (some (encode I.carrier _ reply))
      pure (reply, same)
    else none
  | some .tells, some .told =>
    if asked.naturals = standing.naturals then some do
      let nothing ← readAt asked.reply (some (.tuple []))
      let given ← readAt standing.reply asked.given
      pure (nothing, given)
    else none
  | some .told, some .tells =>
    if asked.naturals = standing.naturals then some do
      let given ← readAt asked.reply standing.given
      let nothing ← readAt standing.reply (some (.tuple []))
      pure (given, nothing)
    else none
  | _, _ => none

/-! ## A process as what answers the other side -/

/-- Where a process stands: at its result, or at a node that concerns the other side. -/
inductive Standing (I : Interpretation vocabulary) (α : Type) where
  | done (result : α)
  | asks (operation : Operation I) (next : El I.carrier operation.reply → Process I α)

/-- A process run up to its next node that concerns the other side: its own nodes are
performed, and an exit ends the run. -/
def advance (own other : List Nat) {α : Type} : Process I α → Process I (Standing I α) :=
  OracleComp.construct (C := fun _ => Process I (Standing I α))
    (fun result => pure (.done result))
    (fun asked next rest =>
      match asked with
      | .inl operation =>
        match crossing own other operation with
        | some _ => pure (.asks operation next)
        | none => perform operation >>= rest
      | .inr which => exit which)

/-- A process of the side at `own` as what answers the side at `other`: its state is what is
left of the process. A node of the asker that does not concern this side passes through. At
one that does, the process runs up to its own next such node and the two meet; where they do
not, or the process has ended, the run ends by a rejection. -/
def peer (own other : List Nat) {β : Type} :
    QueryImpl.Stateful (signature I) (signature I) (Process I β) :=
  ⟨fun
    | .inr which => liftM (exit which : Process I Empty)
    | .inl asked =>
      match crossing other own asked with
      | none => liftM (perform asked)
      | some _ => StateT.mk fun partner => do
        match ← advance own other partner with
        | .done _ => exit .reject
        | .asks standing next =>
          match meet other own asked standing with
          | none => exit .reject
          | some exchange => do
            let (toAsked, toStanding) ← exchange
            pure (toAsked, next toStanding)⟩

/-- The run of two sides: the first, which plays the roles at the addresses `left`, asks; the
second, at `right`, answers as its peer. The result is the results of both. After the first
ends, the second runs to its end; a node of it that still concerns the first is a rejection. -/
def link (left right : List Nat) {α β : Type} (first : Process I α) (second : Process I β) :
    Process I (α × β) := do
  let (result, rest) ← (peer right left).runState second first
  match ← advance right left rest with
  | .done other => pure (result, other)
  | .asks _ _ => exit .reject

end

end Demonstrandum
