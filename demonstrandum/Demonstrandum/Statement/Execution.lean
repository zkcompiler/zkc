module

public import Demonstrandum.Statement.Messages
public import Quod.Datum.Resolved
public import Demonstrandum.Statement.World

/-!
# Running code with a message table and total services

Players use a narrow view of the total services. They cannot inspect or replace the
table. Code also has sends and queries. A bad lookup or an operation with no route
is a fault. Exits surround the state transformer so a fault, stop or rejection
keeps the prefix already executed.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {vocabulary : Vocabulary}

namespace Execution

variable {I : Interpretation vocabulary} {keys : List OperationKey} {α : Type}

def ordinary : OperationKey → Bool
  | .declared _ => true
  | .ofKind _ _ => false

/-- Ordinary services cannot take over a kind operation. Each declared
operation must route either to the table or to a total service. -/
def covers (v : Vocabulary) (keys : List OperationKey) (r : Resolved) : Bool :=
  keys.all ordinary && r.signature.interface.keys.all ((storeKeys v ++ keys).contains ·)

/-- The only state shared with the player is the state of the services. -/
structure State (services : World I keys) where
  sent : List (Sent I)
  services : services.State

/-- Decode the actual table reply at the operation's dependent result type. -/
def step (op : Operation I) (sent : List (Sent I)) :
    Option (El I.carrier op.reply × List (Sent I)) := do
  let (reply, updated) ← Sent.step I sent op
  let value ← decode I.carrier op.reply reply
  return (value, updated)

/-- Commit a table change only with a well-typed answer. -/
def finish (sent : List (Sent I)) : Option (α × List (Sent I)) → Except Ending α × List (Sent I)
  | none => (.error .fault, sent)
  | some (value, updated) => (.ok value, updated)

variable (services : World I keys)

def initial : State services := ⟨[], services.initial⟩

/-- Lift a total service to the common state. Narrowing this world gives the public
handler of a game. No operation on this interface can change the table. -/
def withTable : World I keys where
  State := State services
  initial := initial services
  handler := ⟨fun op => StateT.mk fun state =>
    (fun result => (result.1, ⟨state.sent, result.2⟩)) <$>
      (services.handler op).run state.services⟩

/-- Dispatch after any package-local handlers have run. The table takes priority,
including when the lookup fails. -/
def handle : QueryImpl (operations I) (ExceptT Ending (StateT (State services) ProbComp)) :=
  ⟨fun op =>
    if within (storeKeys vocabulary) op then
      ExceptT.mk <| StateT.mk fun state =>
        let result := finish state.sent (step op state.sent)
        pure (result.1, ⟨result.2, state.services⟩)
    else if inside : within keys op = true then
      ExceptT.mk <| Except.ok <$> (withTable services).handler ⟨op, inside⟩
    else ExceptT.mk <| pure (.error .fault)⟩

/-- Run a process. A refused operation has no continuation. -/
def run (process : Process I α) : StateT (State services) ProbComp (Except Ending α) :=
  let serve : QueryImpl (signature I) (ExceptT Ending (StateT (State services) ProbComp)) :=
    handle services + exitControl (StateT (State services) ProbComp)
  (simulateQ serve process).run

/-- Observe an execution from the initial state, discarding the final state. -/
def observe (process : Process I α) : ProbComp (Except Ending α) :=
  (run services process).run' (initial services)

end Execution

end

end Demonstrandum
