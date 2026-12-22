module

import Quod.Datum.Check.Code
import Demonstrandum.Statement.Games
import Demonstrandum.Semantics.Spec.Run
import Demonstrandum.Semantics.Kind
import Demonstrandum.Bridge.World.Safety
import DemonstrandumTests.Support.Unwritten
import DemonstrandumTests.Support.KernelRfl

/-! The store of the oracle messages: the world of a model answers the send and the query of
each kind of its vocabulary, so a run that sends an oracle message is closed by the model. -/

namespace DemonstrandumTests.Statement.Store

open Demonstrandum Quod.Datum OracleSpec OracleComp

/-- Booleans, as many as a natural says, read from the end. -/
def word : KindDecl where
  key := key% "word"
  statics := ⟨1, []⟩
  payload := .sequence .bool (.parameter 0)
  index := .bounded (.parameter 0)
  answer := .bool
  read := key% "word.last"
  readArgs := ⟨[.parameter 0], []⟩

def wordLast : FunctionDecl :=
  ⟨key% "word.last", ⟨1, []⟩, [.sequence .bool (.parameter 0), .bounded (.parameter 0)], .bool,
    false, false⟩

/-- Items of a type, as many as a natural says, read by the core function. -/
def table : KindDecl where
  key := key% "table"
  statics := ⟨1, [.data]⟩
  payload := .sequence (.parameter 0 []) (.parameter 0)
  index := .bounded (.parameter 0)
  answer := .parameter 0 []
  read := Core.sequenceItem.key
  readArgs := ⟨[.parameter 0], [.parameter 0 []]⟩

abbrev vocabulary : Vocabulary := ⟨[], [wordLast], [], [word, table]⟩

def interpretation : Interpretation vocabulary where
  checked := rfl
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  functions :=
    ((.total fun statics arguments =>
        arguments.1 ⟨(Size.parameter 0).eval statics.values.naturals [] - 1 - arguments.2.1.val,
          by have below := arguments.2.1.isLt; omega⟩ :
      FunctionMeaning (fun _ => Unit) wordLast), ())
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check rfl

def sampling : Sampling interpretation where
  primitive := fun key isCoin => absurd isCoin (by
    simp [Vocabulary.coinType, Vocabulary.type?])

/-- The model: no ideal implementation of its own and no problem. -/
def model : Model vocabulary := ⟨interpretation, sampling, [], []⟩

def sendWord (bits : Fin 3 → Bool) : Operation interpretation :=
  ⟨word.operation .send, [3], [], rfl, (bits, ())⟩

def sendTable (items : Fin 2 → Nat) : Operation interpretation :=
  ⟨table.operation .send, [2], [.nat], rfl, (items, ())⟩

def askWord (handle : Handle key% "word" [3] []) (index : Fin 3) : Operation interpretation :=
  ⟨word.operation .query, [3], [], rfl, (handle, index, ())⟩

def askTable (handle : Handle key% "table" [2] [.nat]) (index : Fin 2) :
    Operation interpretation :=
  ⟨table.operation .query, [2], [.nat], rfl, (handle, index, ())⟩

-- A receipt keeps both static arguments, including the element type of the table.
example (n : Nat) (type : GroundTy) (data : ofClass vocabulary.coinType .data type = true) :
    let receipt : Operation interpretation :=
      ⟨table.operation .receive, [n], [type], by
        change true && true && (ofClass vocabulary.coinType .data type && true) && true = true
        rw [data]
        rfl, ()⟩
    receipt.reply = .handle key% "table" [n] [type] := by
  intro receipt
  exact receipt.receive_shape (key := key% "table") rfl

/-- Two messages of two labels are sent, and the second is asked before the first. -/
def run (bits : Fin 3 → Bool) (items : Fin 2 → Nat) : Process interpretation (Nat × Bool) := do
  let first : Handle key% "word" [3] [] ← perform (sendWord bits)
  let second : Handle key% "table" [2] [.nat] ← perform (sendTable items)
  let item : Nat ← perform (askTable second 1)
  let bit : Bool ← perform (askWord first 0)
  pure (item, bit)

-- What the model answers: the wire, the draws, and the send and the query of each kind.
example : model.provides =
    [Core.send.key, Core.coin.key, Core.sample.key,
      .ofKind key% "word" .send, .ofKind key% "word" .query,
      .ofKind key% "table" .send, .ofKind key% "table" .query] := rfl

-- The run is closed by the model's world. Each query is answered by the read of its kind
-- from the message that its handle names: the table by the core function, the word by the
-- unit's function, which reads from the end.
example (bits : Fin 3 → Bool) (items : Fin 2 → Nat) :
    Execution.observe model.services (run bits items) =
      pure (.ok (items 1, bits 2)) := by
  kernel_rfl

/-- The messages that the run has sent when it asks. -/
def sent (bits : Fin 3 → Bool) (items : Fin 2 → Nat) : List (Sent interpretation) :=
  [⟨⟨key% "word", [3], []⟩, bits⟩, ⟨⟨key% "table", [2], [.nat]⟩, items⟩]

-- A send replies the handle of the message's place among the messages sent, at the label
-- of the send, and adds one message.
example (bits : Fin 3 → Bool) (items : Fin 2 → Nat) :
    (Sent.step interpretation [⟨⟨key% "word", [3], []⟩, bits⟩] (sendTable items)).map
        (fun step => (step.1, step.2.length)) =
      some (.handle key% "table" [2] [.nat] 1, 2) := by
  kernel_rfl

-- A query is read at the label of the handle that asks. A name of a message of another
-- label, at another length of the same kind, or of no message, has no answer to be read.
example (bits : Fin 3 → Bool) (items : Fin 2 → Nat) :
    (OracleQuery.ofValue interpretation ⟨key% "table", [2], [.nat]⟩ rfl 1 (.nat 0)).bind
      (Sent.answer interpretation (sent bits items)) =
      some (.nat (items 0)) := by
  kernel_rfl
example (bits : Fin 3 → Bool) (items : Fin 2 → Nat) :
    (OracleQuery.ofValue interpretation ⟨key% "table", [2], [.nat]⟩ rfl 0 (.nat 0)).bind
      (Sent.answer interpretation (sent bits items)) =
      none := by
  kernel_rfl
example (bits : Fin 3 → Bool) (items : Fin 2 → Nat) :
    (OracleQuery.ofValue interpretation ⟨key% "word", [2], []⟩ rfl 0 (.nat 0)).bind
      (Sent.answer interpretation (sent bits items)) = none := by
  kernel_rfl
example (bits : Fin 3 → Bool) (items : Fin 2 → Nat) :
    (OracleQuery.ofValue interpretation ⟨key% "word", [3], []⟩ rfl 2 (.nat 0)).bind
      (Sent.answer interpretation (sent bits items)) = none := by
  kernel_rfl

-- A position that is not one of the label has no answer either.
example (bits : Fin 3 → Bool) (items : Fin 2 → Nat) :
    (OracleQuery.ofValue interpretation ⟨key% "word", [3], []⟩ rfl 0 (.nat 3)).bind
      (Sent.answer interpretation (sent bits items)) = none := by
  kernel_rfl

/-! ## A run of two sides

One side sends a word and the other gets it and asks it. In the run of both, the receipt is
no node: the side that hears gets the reply of the send. So the model's world closes the run
with the send and the query alone. -/

/-- The side that sends. -/
def sender (bits : Fin 3 → Bool) : Process interpretation Unit := do
  let _ : Handle key% "word" [3] [] ← perform (sendWord bits)
  pure ()

/-- The side that gets the word and asks its first position. -/
def asker : Process interpretation Bool := do
  let handle : Handle key% "word" [3] [] ←
    perform (⟨word.operation .receive, [3], [], rfl, ()⟩ : Operation interpretation)
  perform (askWord handle 0)

example (bits : Fin 3 → Bool) :
    Execution.observe model.services (link [0] [1] (sender bits) asker) =
      pure (.ok ((), bits 2)) := by
  kernel_rfl

-- A side alone, whose receipt nothing replies, is not closed: the receipt of a kind is no
-- operation of the model's world.
example : Execution.observe model.services asker =
    pure (.error .fault) := by
  kernel_rfl

/-! ## The ideal interaction of the theory

The theory's ideal interaction of a verifier's program reads a payload by the same read. -/

/-- The verifier gets a word of three Booleans and hears a Boolean in plain. -/
def verifier : Process interpretation (Handle key% "word" [3] [] × Bool) := do
  let handle : Handle key% "word" [3] [] ←
    perform (⟨word.operation .receive, [3], [], rfl, ()⟩ : Operation interpretation)
  let plain : Bool ←
    perform (⟨Core.receive, [], [.bool], rfl, ()⟩ : Operation interpretation)
  pure (handle, plain)

/-- The decision asks the word at its first position, and gives whether the answer is what
was heard in plain. -/
def decision (view : Handle key% "word" [3] [] × Bool) : Process interpretation Bool := do
  let answer : Bool ← perform (askWord view.1 0)
  pure (answer == view.2)

/-- The ideal interaction of the verifier, with no salt. -/
def ideal := idealInteraction interpretation (fun _ => Unit) (fun (_ : Unit) => verifier)
  fun _ view => decision view

-- Its decision reads the payload by the read of the kind: the word's first position is read
-- from the end.
example (bits : Fin 3 → Bool) (plain : Bool) :
    ideal.accepts () ((⟨0⟩, plain), [⟨⟨key% "word", [3], []⟩, ((), bits)⟩])
      (bits 2 == plain) := by
  show _ = _
  kernel_rfl

-- The same decision in a run, under the model's world, after the same word was sent: the
-- store answers by the same read.
example (bits : Fin 3 → Bool) (plain : Bool) :
    Execution.observe model.services (do
      let handle : Handle key% "word" [3] [] ← perform (sendWord bits)
      decision (handle, plain)) = pure (.ok (bits 2 == plain)) := by
  kernel_rfl

/-! ## A checked entry with a dependent query -/

def lookupEntry : Resolved :=
  .mk {
    vocabulary := vocabulary
    families := []
    interfaces := []
    slots := []
    packages := []
    signature := ⟨1, [.sequence .nat (.parameter 0), .bounded (.parameter 0)], .nat,
      ⟨[(table.operation .send).key, (table.operation .query).key], []⟩⟩
    body := .mk [
      .op (.handle table.key [.parameter 0] [.nat]) (table.operation .send).key
        ⟨[.parameter 0], [.nat]⟩ [1],
      .op .nat (table.operation .query).key ⟨[.parameter 0], [.nat]⟩ [0, 1]] 0
  } 0 [] [] [] []

example : lookupEntry.checked vocabulary = true := by decide +kernel

example (first second : Nat) :
    (model.runs lookupEntry [2] [.sequence #[.nat first, .nat second], .nat 1]).run'
      model.world.initial = pure (.ok (.nat second)) := by kernel_rfl

-- The support bound applies to every starting table and service state.
example (first second : Nat) (initial final : model.world.State) :
    (.error .fault, final) ∉ support ((model.runs lookupEntry [2]
      [.sequence #[.nat first, .nat second], .nat 1]).run initial) := by
  exact model.runs_no_fault initial false _ (by decide +kernel) (by decide +kernel) _ _ rfl
    (by unfold ReadsAll; kernel_rfl) rfl rfl final

-- Receiving in isolation has no route through the message table.
example : Execution.covers vocabulary model.serviceKeys
    (.mk { vocabulary := vocabulary, families := [], interfaces := [], slots := [], packages := []
           signature := ⟨0, [], .bool, ⟨[Core.receive.key], []⟩⟩
           body := .mk [.op .bool Core.receive.key ⟨[], [.bool]⟩ []] 0 }
      0 [] [] [] []) = false := rfl

/-! ## Faults, exits and writable processes -/

def followedBy (items : Fin 2 → Nat) (next : Process interpretation Bool) :
    Process interpretation Bool := do
  let _ ← perform (sendTable items)
  next

def tableState (items : Fin 2 → Nat) : Execution.State model.services :=
  ⟨[⟨⟨table.key, [2], [.nat]⟩, items⟩], model.services.initial⟩

theorem afterSend (items : Fin 2 → Nat) (next : Process interpretation Bool) :
    (Execution.run model.services (followedBy items next)).run (Execution.initial model.services) =
      (Execution.run model.services next).run (tableState items) := by
  obtain ⟨_, _, sent⟩ := Execution.step_send (op := sendTable items) (key := table.key) rfl []
    items rfl
  refine (Execution.run_table_bind (op := sendTable items) model.services rfl (fun _ => next)
    (Execution.initial model.services)).trans ?_
  rw [show Execution.step (sendTable items) (Execution.initial model.services).sent = _ from sent]
  rfl

-- The second send would change the table if the continuation ran.
example (items : Fin 2 → Nat) :
    (Execution.run model.services (followedBy items (do
      let _ ← perform (askWord ⟨0⟩ 2)
      followedBy items (pure true)))).run (Execution.initial model.services) =
        pure (.error .fault, tableState items) := by
  rw [afterSend]
  kernel_rfl

example (items : Fin 2 → Nat) (which : Ending) :
    (Execution.run model.services (followedBy items (exit which))).run
      (Execution.initial model.services) = pure (.error which, tableState items) := by
  rw [afterSend]
  kernel_rfl

def badLength : Operation interpretation :=
  ⟨table.operation .query, [3], [.nat], rfl, (⟨0⟩, (0 : Fin 3), ())⟩

def badType : Operation interpretation :=
  ⟨table.operation .query, [2], [.bool], rfl, (⟨0⟩, (0 : Fin 2), ())⟩

example (items : Fin 2 → Nat) :
    Execution.observe model.services (followedBy items (perform badLength >>= fun _ => pure true)) =
      pure (.error .fault) := by kernel_rfl

example (items : Fin 2 → Nat) :
    Execution.observe model.services (followedBy items (perform badType >>= fun _ => pure true)) =
      pure (.error .fault) := by kernel_rfl

-- A sender can succeed in code. The ideal decision has no write operation.
example (items : Fin 2 → Nat) :
    Execution.observe model.services (followedBy items (pure true)) = pure (.ok true) := by
  kernel_rfl

example (items : Fin 2 → Nat) :
    ¬ (idealInteraction interpretation (fun _ => Unit)
      (fun _ : Unit => (pure () : Process interpretation Unit))
      (fun _ _ => followedBy items (pure true))).accepts () ((), []) true := by
  change none ≠ some true
  simp

end DemonstrandumTests.Statement.Store
