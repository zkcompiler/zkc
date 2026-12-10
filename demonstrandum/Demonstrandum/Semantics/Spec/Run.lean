module

public import Demonstrandum.Semantics.Spec.Eval
public import Demonstrandum.Semantics.Spec.Exits

/-!
# The run of an interaction

The program of a set of roles is a process. Some of its nodes concern roles outside it: it
says something in public or hears it, and it sends to a role outside in private or gets what
one sent. Every other node is its own.

A side is a set of roles with the one program of the set. A run is of one side that asks and
of the sides that answer it. The side that asks is folded by the library's fold; the sides
that answer are the state of one handler, the library's handler with a state. Asked at a node
that concerns a side, the handler runs that side up to its next node that concerns a side
that waits, and the two nodes meet:

- what is said in public is performed once, as the operation of the one who says it, when
  every other side stands at the node that hears it, and each goes on with it;
- a private send gives its value to the side that gets it and performs nothing.

A side that is asked may need another side first: it sends to it, or gets from it. Then it
asks that side in turn and waits meanwhile, and a side that waits is not asked. A chain of
sides that wait holds each side once, so the number of sides bounds it. Nothing here orders
the sides by a schedule: what happens next is what the side that asks needs.

A send and its getting are one event, and so is what is said in public with its hearing by
every other side: no value waits on a channel. So a side that sends before the other side is
at the node that gets it is out of turn. A run in which values wait is not modelled. Nothing
is lost for the programs of one description, which take their steps in one order; and a
player gains nothing by a send that waits, since the side that gets it reads it only when it
is at that node.

Two nodes that do not meet end the run by a rejection, and so does a node toward a side that
has ended: a side that is asked out of turn rejects. What a side hears is read at the type of
its own node, whatever type the other side said it at: a value that does not read there ends
the run by a rejection. A private send is of the side that holds its sender: a side that
names a sender of another side sends nothing.

So an honest prover with an honest verifier, an adversary with an honest verifier and an
honest prover with an adversary are one shape, `link`: the run with one side that answers.
What the sides say in public is still a node of their run, and so is a private send to a role
outside all of them.

Which roles are one side is a choice with a meaning. The one program of two roles takes their
steps in the order of the description. Two sides apart are each asked when the one that asks
needs them: a player against two honest roles that are deployed apart may have the answer of
the second before it sends to the first, which the one program of both refuses as out of
turn. A game says which honest roles are one side.

The order of the run: between two nodes that concern another side, the own nodes of the side
that asks come first. So the run of the programs of several sets of roles of a description
and the program of their union may differ in the order of the sides' own operations, and are
not equal as processes.

SKELETON: real. Owed, with the interpreter: the law that relates the two, for programs of
one description. It is an equality of outcomes: under every world whose answers to the own
operations of the sides commute, the run of the programs and the program of the union have
the same outcome.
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

/-! ## Whom a node concerns -/

/-- Whom a node of a side concerns. -/
inductive Concern where
  /-- Nobody else: it is the side's own. -/
  | own
  /-- Every side: something is said in public. -/
  | everyone (part : Core.Public)
  /-- The role at the other end of its channel: a private send by a role of the side, or the
  getting of one by a role of the side. -/
  | role (address : Nat)

/-- Whom a node of the side that plays the roles at the addresses `own` concerns. A private
send concerns another side where the side holds its sender and not its receiver, and the
getting of one where it holds the receiver and not the sender. Any other node on a channel is
the side's own, and nothing is given by it: one whose end the side does not hold, and one
between two roles that it holds both, which the program of a set of roles never has (there
such a send is a binding). -/
def concern (own : List Nat) (operation : Operation I) : Concern :=
  match Core.publicPart operation.declaration.key with
  | some part => .everyone part
  | none =>
    match operation.naturals with
    | [sender, receiver] =>
      if operation.declaration.key = Core.sendTo.key && own.contains sender &&
          !own.contains receiver then .role receiver
      else if operation.declaration.key = Core.receiveFrom.key && own.contains receiver &&
          !own.contains sender then .role sender
      else .own
    | _ => .own

/-- A private send and the node that gets it, on one channel: the reply of each. None where
the two are not a send and its getting on one channel. Nothing is performed; the value is
read at the type of the node that gets it. -/
def handOver (asked standing : Operation I) :
    Option (Process I (El I.carrier asked.reply × El I.carrier standing.reply)) :=
  if asked.naturals = standing.naturals then
    if asked.declaration.key = Core.sendTo.key &&
        standing.declaration.key = Core.receiveFrom.key then some do
      let nothing ← readAt asked.reply (some (.tuple []))
      let given ← readAt standing.reply asked.given
      pure (nothing, given)
    else if asked.declaration.key = Core.receiveFrom.key &&
        standing.declaration.key = Core.sendTo.key then some do
      let given ← readAt asked.reply standing.given
      let nothing ← readAt standing.reply (some (.tuple []))
      pure (given, nothing)
    else none
  else none

/-! ## The sides that answer -/

/-- The sides that answer: the addresses of the roles of each, and what is left of its
process; none while the side waits for an answer of its own. -/
abbrev Sides (I : Interpretation vocabulary) (β : Type) :=
  List (List Nat × Option (Process I β))

variable {β : Type}

/-- The place of the side that holds an address. -/
def Sides.holder : Sides I β → Nat → Option Nat
  | [], _ => none
  | (own, _) :: rest, address =>
    if own.contains address then some 0 else (Sides.holder rest address).map (· + 1)

/-- The side at a place that does not wait: its addresses and its process, and the sides with
that side waiting. -/
def Sides.take : Sides I β → Nat → Option (List Nat × Process I β × Sides I β)
  | [], _ => none
  | (own, slot) :: rest, 0 => slot.map fun process => (own, process, (own, none) :: rest)
  | side :: rest, index + 1 =>
    (Sides.take rest index).map fun (own, process, others) => (own, process, side :: others)

/-- The sides with the side at a place going on as a process. -/
def Sides.put : Sides I β → Nat → Process I β → Sides I β
  | [], _, _ => []
  | (own, _) :: rest, 0, process => (own, some process) :: rest
  | side :: rest, index + 1, process => side :: Sides.put rest index process

/-- A computation of what answers: over the sides, performing operations. -/
abbrev Answering (I : Interpretation vocabulary) (β : Type) := StateT (Sides I β) (Process I)

/-- The run ends by a rejection. -/
def refuse {α : Type} : Answering I β α := liftM (exit .reject : Process I α)

/-- What answers a node, given the addresses of the side that asks it. -/
abbrev Answer (I : Interpretation vocabulary) (β : Type) :=
  (asker : List Nat) → (asked : Operation I) → Answering I β (El I.carrier asked.reply)

/-- Where a process stands: at its result, or at a node that concerns a side that waits. -/
inductive Standing (I : Interpretation vocabulary) (α : Type) where
  | done (result : α)
  | asks (operation : Operation I) (next : El I.carrier operation.reply → Process I α)

/-- A side run up to where it stands. Its own nodes are performed, and so is a private send to
a role that no side holds; an exit ends the run. A node toward a side that does not wait is
asked of it by `inner`, and the side goes on with the answer. It stands at a node that
concerns everyone, at one toward a side that waits, and at one toward the side at `outer`,
which asks first and waits throughout. -/
def advance (outer own : List Nat) (inner : Answer I β) :
    Process I β → Answering I β (Standing I β) :=
  OracleComp.construct (C := fun _ => Answering I β (Standing I β))
    (fun result => pure (.done result))
    (fun asked next rest =>
      match asked with
      | .inl operation =>
        match concern own operation with
        | .own => liftM (perform operation) >>= rest
        | .everyone _ => pure (.asks operation next)
        | .role address => StateT.mk fun sides =>
          match sides.holder address with
          | none =>
            if outer.contains address then pure (.asks operation next, sides)
            else (liftM (perform operation) >>= rest).run sides
          | some index =>
            match sides.take index with
            | none => pure (.asks operation next, sides)
            | some _ => (inner own operation >>= rest).run sides
      | .inr which => liftM (exit which : Process I (Standing I β)))

/-! ## What is said in public -/

/-- A side where it stands, with its place and its addresses. -/
abbrev Stood (I : Interpretation vocabulary) (β : Type) := Nat × List Nat × Standing I β

/-- Every side that does not wait, from a place on, each run up to where it stands. Each
waits from then on, until what is said is given to it. -/
def standFrom (run : List Nat → Process I β → Answering I β (Standing I β)) :
    (remaining index : Nat) → Answering I β (List (Stood I β))
  | 0, _ => pure []
  | remaining + 1, index => StateT.mk fun sides =>
    match sides.take index with
    | none => (standFrom run remaining (index + 1)).run sides
    | some (own, process, others) => (do
        let standing ← run own process
        let rest ← standFrom run remaining (index + 1)
        pure ((index, own, standing) :: rest)).run others

/-- A side that stands at the node that hears by the operation `key`: its place, and how it
goes on with what it hears, read at the type of its own node. None for a side that stands
elsewhere or has ended. -/
def hearer (key : OperationKey) :
    Stood I β → Option (Nat × (Option (Val I.carrier) → Process I (Process I β)))
  | (index, own, .asks standing next) =>
    match concern own standing with
    | .everyone .hears =>
      if standing.declaration.key = key then
        some (index, fun value => next <$> readAt standing.reply value)
      else none
    | _ => none
  | (_, _, .done _) => none

/-- Each side that hears goes on with the value. -/
def giveAll (value : Option (Val I.carrier)) :
    List (Nat × (Option (Val I.carrier) → Process I (Process I β))) → Answering I β Unit
  | [] => pure ()
  | (index, goOn) :: rest => do
    let process ← liftM (goOn value)
    modify (Sides.put · index process)
    giveAll value rest

/-- Whether a side stands at a node that says something in public. -/
def isSayer : Stood I β → Bool
  | (_, own, .asks standing _) =>
    match concern own standing with
    | .everyone (.says _ _) => true
    | _ => false
  | _ => false

/-- What is said in public, among the side that asks and every side that answers, each where
it stands. One says and every other hears by the operation of what is said: the node of the
one that says is performed, once. Or none of them says and all hear a role outside by one
operation: that operation is performed, once. Anything else is a rejection, and then nothing
is performed. -/
def broadcast (asked : Operation I) (part : Core.Public) (stood : List (Stood I β)) :
    Answering I β (El I.carrier asked.reply) :=
  match part with
  | .says hearing said =>
    match stood.mapM (hearer hearing) with
    | none => refuse
    | some hearers => do
      let reply ← liftM (perform asked)
      giveAll (asked.said reply said) hearers
      pure reply
  | .hears =>
    match stood.partition isSayer with
    | ([], all) =>
      match all.mapM (hearer asked.declaration.key) with
      | none => refuse
      | some hearers => do
        let reply ← liftM (perform asked)
        giveAll (some (encode I.carrier _ reply)) hearers
        pure reply
    | ([(index, own, .asks standing next)], others) =>
      match concern own standing with
      | .everyone (.says hearing said) =>
        if asked.declaration.key = hearing then
          match others.mapM (hearer hearing) with
          | none => refuse
          | some hearers => do
            let reply ← liftM (perform standing)
            let heard ← liftM (readAt asked.reply (standing.said reply said))
            modify (Sides.put · index (next reply))
            giveAll (standing.said reply said) hearers
            pure heard
        else refuse
      | _ => refuse
    | _ => refuse

/-! ## The handler -/

/-- The sides answer a node. A node of the asker's own is performed, and so is a private send
to a role that no side holds. What is said in public is among all of them. A private send is
between the asker and the side that holds the other end of its channel: that side is run up
to where it stands, asking the others by `inner` on its way, and the two nodes hand over. -/
def answerWith (outer : List Nat) (inner : Answer I β) : Answer I β :=
  fun asker asked =>
    match concern asker asked with
    | .own => liftM (perform asked)
    | .everyone part => StateT.mk fun sides => (do
        let stood ← standFrom (fun own => advance outer own inner) sides.length 0
        broadcast asked part stood).run sides
    | .role address => StateT.mk fun sides =>
      match sides.holder address with
      | none => (liftM (perform asked) : Answering I β _).run sides
      | some index =>
        match sides.take index with
        | none => (refuse : Answering I β _).run sides
        | some (own, process, others) => (do
            match ← advance outer own inner process with
            | .done _ => refuse
            | .asks standing next =>
              match concern own standing with
              | .role back =>
                if asker.contains back then
                  match handOver asked standing with
                  | none => refuse
                  | some exchange => do
                    let (toAsked, toStanding) ← liftM exchange
                    modify (Sides.put · index (next toStanding))
                    pure toAsked
                else refuse
              | _ => refuse).run others

/-- The sides answer, where a side that is asked may ask in turn through a chain of `depth`
more sides. With none left to ask in turn, a side that needs another is not answered. -/
def answer (outer : List Nat) : (depth : Nat) → Answer I β
  | 0 => answerWith outer fun _ _ => refuse
  | depth + 1 => answerWith outer (answer outer depth)

/-- The sides as what answers the side at the addresses `outer`: the library's handler with a
state, whose state is the sides. -/
def peers (outer : List Nat) (depth : Nat) :
    QueryImpl.Stateful (signature I) (signature I) (Sides I β) :=
  ⟨fun
    | .inr which => liftM (exit which : Process I Empty)
    | .inl asked => answer outer depth outer asked⟩

/-- A side run to its end, after the side that asked has ended: the others answer it. A
rejection where it stands at a node that nobody answers any more. -/
def finishAt (outer : List Nat) (depth index : Nat) : Answering I β β :=
  StateT.mk fun sides =>
    match sides.take index with
    | none => (refuse : Answering I β _).run sides
    | some (own, process, others) => (do
        match ← advance outer own (answer outer depth) process with
        | .done result =>
          modify (Sides.put · index (pure result))
          pure result
        | .asks _ _ => refuse).run others

/-- The sides from a place on, each run to its end, in order. -/
def finishFrom (outer : List Nat) (depth : Nat) :
    (remaining index : Nat) → Answering I β (List β)
  | 0, _ => pure []
  | remaining + 1, index => do
    let result ← finishAt outer depth index
    let rest ← finishFrom outer depth remaining (index + 1)
    pure (result :: rest)

/-! ## The run -/

/-- The run of the side that plays the roles at the addresses `outer` with the sides that
answer it, each with its addresses. The result is the result of the first and those of the
sides, in their order. After the first ends, each side runs to its end. -/
def run {α : Type} (outer : List Nat) (first : Process I α)
    (sides : List (List Nat × Process I β)) : Process I (α × List β) := do
  let (result, rest) ← (peers outer sides.length).runState
    (sides.map fun side => (side.1, some side.2)) first
  let (results, _) ← (finishFrom outer sides.length sides.length 0).run rest
  pure (result, results)

/-- The run of two sides: the run with one side that answers. The first, at the addresses
`left`, asks; the second, at `right`, answers. The result is the results of both. -/
def link (left right : List Nat) {α : Type} (first : Process I α) (second : Process I β) :
    Process I (α × β) := do
  let (result, rest) ← (peers left 1).runState [(right, some second)] first
  let (other, _) ← (finishAt left 1 0).run rest
  pure (result, other)

end

end Demonstrandum
