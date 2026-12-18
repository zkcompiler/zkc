module

import Demonstrandum.Bridge.Program.Decision
import Demonstrandum.Semantics.Checked.Safe
import Demonstrandum.Semantics.Types.Size
import DemonstrandumTests.Support.KernelRfl

/-! The interaction at names of a verifier's program and its decision, on processes written
by hand over a kind of oracle message. The program hears a handle only as an oracle message
with its label; its decision's query through the handle is a query at the label and the name,
at a typed position; a rejection of the decision is a rejection, and a stop is no output. -/

namespace DemonstrandumTests.Bridge.Program.Named

open Demonstrandum Quod.Datum

/-- A kind of oracle message: Booleans, as many as its natural says, asked one at a time. -/
def word : KindDecl where
  key := key% "word"
  statics := ⟨1, []⟩
  payload := .sequence .bool (.parameter 0)
  index := .bounded (.parameter 0)
  answer := .bool
  read := key% "word.at"
  readArgs := ⟨[.parameter 0], []⟩

/-- A kind with a type parameter: items of that type, as many as its natural says. -/
def table : KindDecl where
  key := key% "table"
  statics := ⟨1, [.data]⟩
  payload := .sequence (.parameter 0 []) (.parameter 0)
  index := .bounded (.parameter 0)
  answer := .parameter 0 []
  read := Core.sequenceItem.key
  readArgs := ⟨[.parameter 0], [.parameter 0 []]⟩

/-- The read of a word: its Boolean at a position. A word has no type parameter, so its read
is a function of its own unit, written over the word's one natural. -/
def wordAt : FunctionDecl :=
  ⟨key% "word.at", ⟨1, []⟩, [.sequence .bool (.parameter 0), .bounded (.parameter 0)], .bool,
    false, false⟩

abbrev vocabulary : Vocabulary := ⟨[], [wordAt], [], [word, table]⟩

-- The vocabulary is one of a unit, so it has an interpretation: each kind is read by a
-- function in scope.
example : vocabulary.check = .ok () := rfl

variable (I : Interpretation vocabulary)

def gets (length : Nat) : Operation I := ⟨word.operation .receive, [length], [], rfl, ()⟩
def hear : Operation I := ⟨Core.receive, [], [.bool], rfl, ()⟩
def draw : Operation I := ⟨Core.coin, [], [.bool], rfl, ()⟩

/-- The query of a word at a length, through a handle at that length, at a position below it:
the node's handle is the handle's name, and its position is the position at the length that
the kind's size has there. -/
def asks (length : Nat) (handle : Handle key% "word" [length] []) (index : Fin length) :
    Operation I :=
  ⟨word.operation .query, [length], [], rfl,
    (⟨handle.name⟩, Fin.cast (Size.eval_parameter [length] [] 0).symm index, ())⟩

/-- The label of a word of two Booleans. -/
def two : OracleLabel := ⟨key% "word", [2], []⟩

-- The label decides the types of a position and of an answer.
example : two.index vocabulary = .bounded 2 := rfl
example : two.answer vocabulary = .bool := rfl
-- At a kind with a type parameter the label's type decides the answer's.
example : (OracleLabel.mk key% "table" [3] [.nat]).index vocabulary = .bounded 3 := rfl
example : (OracleLabel.mk key% "table" [3] [.nat]).answer vocabulary = .nat := rfl
example : (OracleLabel.mk key% "table" [3] [.bool]).answer vocabulary = .bool := rfl
-- A label of a kind that the vocabulary has not has no position.
example : (OracleLabel.mk key% "absent" [] []).index vocabulary = .variant [] := rfl

/-! ## The hearing -/

/-- The verifier gets a word of two Booleans, hears a Boolean in plain and says a coin. Its
view is the handle and the two bits. -/
def verifier : Process I (Handle key% "word" [2] [] × Bool × Bool) := do
  let handle : Handle key% "word" [2] [] ← perform (gets I 2)
  let plain : Bool ← perform (hear I)
  let coin : Bool ← perform (draw I)
  pure (handle, plain, coin)

/-- The decision asks the word at its second position, and gives whether the answer is what
was heard in plain. -/
def decision (view : Handle key% "word" [2] [] × Bool × Bool) : Process I Bool := do
  let answer : Bool ← perform (asks I 2 view.1 1)
  pure (answer == view.2.1)

/-- A decision that asks and then rejects. -/
def rejecting (view : Handle key% "word" [2] [] × Bool × Bool) : Process I Bool := do
  let _ : Bool ← perform (asks I 2 view.1 1)
  exit .reject

/-- The interaction at names, of the one claim. -/
def interaction := namedInteraction I (fun (_ : Unit) => verifier I) fun _ view => decision I view

/-- How a hearing process stands. -/
inductive Stands where
  | done (name : Nat × Bool × Bool)
  | rejects
  | hears
  | says

/-- How a hearing process at names stands after what is heard and the bits said as coins. -/
def stands : Hearing (Heard (Val I.carrier) OracleLabel (Name OracleLabel))
    (CoinTypeOf vocabulary) (CoinOf I) (Handle key% "word" [2] [] × Bool × Bool) →
    List (Heard (Val I.carrier) OracleLabel (Name OracleLabel) ⊕ Bool) → Stands
  | .done view, [] => .done (view.1.name, view.2)
  | .reject, [] => .rejects
  | .hear _, [] => .hears
  | .coin _ _, [] => .says
  | .hear next, .inl message :: rest => stands (next message) rest
  | .coin ⟨.bool, _⟩ next, .inr value :: rest => stands (next value) rest
  | _, _ :: _ => .rejects

-- An oracle message of the label that the program gets is heard as the handle of its name.
example : stands I ((interaction I).hearing ())
    [.inl (.oracle two 7), .inl (.plain (.bool true)), .inr false] =
    .done (7, true, false) := by kernel_rfl

-- An oracle message of another label does not read at the program's node: a rejection.
example : stands I ((interaction I).hearing ()) [.inl (.oracle ⟨key% "word", [3], []⟩ 7)] =
    .rejects := by kernel_rfl

-- Hearing still includes unregistered labels. Such a message remains a rejection.
example : stands I ((interaction I).hearing ()) [.inl (.oracle ⟨key% "absent", [2], []⟩ 7)] =
    .rejects := by kernel_rfl

-- A handle value said in plain is a rejection where the program gets an oracle message: a
-- handle enters a hearing as an oracle message only.
example : stands I ((interaction I).hearing ()) [.inl (.plain (.handle key% "word" [2] [] 7))] =
    .rejects := by kernel_rfl

-- A plain value holds a handle at any depth, and then it is not heard.
example : (Val.tuple [.bool true, .sequence #[.handle key% "word" [2] [] 7]] :
    Val I.carrier).holdsHandle = true := rfl
example : heardValue I (.plain (.inject 1 (.tuple [.handle key% "word" [2] [] 7]))) = none := rfl
example : heardValue I (.plain (.tuple [.bool true, .sequence #[.nat 3]])) =
    some (.tuple [.bool true, .sequence #[.nat 3]]) := rfl

/-! ## The decision -/

/-- The query at the second position of the word of a name. -/
def second (name : Nat) : OracleComp (Asks I) Bool :=
  liftM ((Asks I).query ⟨two, name, (1 : Fin 2), rfl⟩)

-- The decision's query through the handle is the query at the handle's label and name, at
-- the position as a value of the label's type.
example : ((interaction I).decision () (⟨7⟩, true, false)).run = (do
    let answer ← second I 7
    pure (some (answer == true))) := rfl

-- A rejection of the decision is a rejection.
example : ((namedInteraction I (fun (_ : Unit) => verifier I) fun _ view => rejecting I view).decision
    () (⟨7⟩, true, false)).run = (do
    let _ ← second I 7
    pure none) := rfl

/-- A query of a table of three naturals. -/
def asksTable (handle : Handle key% "table" [3] [.nat]) (index : Fin 3) : Operation I :=
  ⟨table.operation .query, [3], [.nat], rfl, (handle, index, ())⟩

-- A query through a handle of a kind with a type parameter is at the label with that type,
-- and its answer is of the label's answer type.
example : (decidingOf I (perform (asksTable I ⟨4⟩ 2))).run = (do
    let answer : Nat ← liftM ((Asks I).query ⟨⟨key% "table", [3], [.nat]⟩, 4, (2 : Fin 3), rfl⟩)
    pure (some answer)) := rfl

/-- A decision that stops. -/
def stopping (_ : Handle key% "word" [2] [] × Bool × Bool) : Process I Bool := exit .stop

/-- A decision that does what a decision does not: it draws a coin. -/
def drawing (_ : Handle key% "word" [2] [] × Bool × Bool) : Process I Bool := perform (draw I)

-- A stop of the decision, and an operation that is no query, are failures, as a rejection is:
-- the decision is read strictly.
example : ((namedInteraction I (fun (_ : Unit) => verifier I) fun _ view => stopping I view).decision
    () (⟨7⟩, true, false)).run = pure none := rfl
example : ((namedInteraction I (fun (_ : Unit) => verifier I) fun _ view => drawing I view).decision
    () (⟨7⟩, true, false)).run = pure none := rfl

/-! ## Adaptive decisions over stored handles -/

def numbers : OracleLabel := ⟨table.key, [3], [.nat]⟩

def entries (bits : Fin 2 → Bool) (values : Fin 3 → Nat) : List (Sent I) :=
  [⟨two, bits⟩, ⟨numbers, values⟩]

def adaptive : Process I Nat := do
  let bit : Bool ← perform (asks I 2 ⟨0⟩ 1)
  let value : Nat ← perform (asksTable I ⟨1⟩ (if bit then 2 else 0))
  pure value

theorem usesEntries (bits : Fin 2 → Bool) (values : Fin 3 → Nat) :
    ReadsFrom (entries I bits values) (adaptive I) := by
  apply ReadsFrom.query (op := asks I 2 ⟨0⟩ 1)
    (request := ⟨two, 0, (1 : Fin 2), rfl⟩) rfl (payload := bits) rfl
  let bit : Bool := I.read two bits ⟨(1 : Fin 2), rfl⟩
  let pos : Fin 3 := if bit then 2 else 0
  have query := (asksTable I ⟨1⟩ pos).query_of_arguments (key := table.key) rfl 1 pos rfl
  exact ReadsFrom.perform query (payload := values) rfl

-- Both queries may be used again later, without re-sending the messages.
example (bits : Fin 2 → Bool) (values : Fin 3 → Nat) :
    ReadsFrom (entries I bits values) (adaptive I >>= fun _ => adaptive I) :=
  (usesEntries I bits values).bind (fun _ => usesEntries I bits values)

-- Any salts and any later messages are allowed, including a different extension in
-- the real and the ideal experiment.
example (bits : Fin 2 → Bool) (values : Fin 3 → Nat) (later : List (Sent I))
    (tail : Handles OracleLabel (Salted (fun _ => Nat) (PayloadOf I))) (a b : Nat) :
    ∃ result,
      (Execution.run (World.none I) (adaptive I)).run ⟨entries I bits values ++ later, ()⟩ =
        pure (result, ⟨entries I bits values ++ later, ()⟩) ∧
      (accepts result = true ↔ ∃ value,
        (idealInteraction I (fun _ => Nat) (fun _ : Unit => pure ())
          (fun _ _ => adaptive I)).accepts ()
          ((), ⟨two, a, bits⟩ :: ⟨numbers, b, values⟩ :: tail) value) := by
  have access := usesEntries I bits values
  have outputs := access.idealInteraction (S := fun _ => Nat)
    (fun _ : Unit => (pure () : Process I Unit)) (fun _ _ => adaptive I) () ()
    (⟨two, a, bits⟩ :: ⟨numbers, b, values⟩ :: tail) ⟨Sent.ofHandles tail, rfl⟩
  exact ⟨_, access.run (World.none I) () later, decisionResult_accepts _ _ outputs⟩

-- A dangling handle on a path that the table rules out does not matter.
def conditional : Process I Bool := do
  let value : Nat ← perform (asksTable I ⟨0⟩ 2)
  if value == 0 then pure true else perform (asks I 2 ⟨7⟩ 0)

example : ReadsFrom (I := I) [⟨numbers, fun _ : Fin 3 => (0 : Nat)⟩] (conditional I) := by
  apply ReadsFrom.query (op := asksTable I ⟨0⟩ 2)
    (request := ⟨numbers, 0, (2 : Fin 3), rfl⟩) rfl (payload := fun _ : Fin 3 => (0 : Nat)) rfl
  exact .pure true

-- In contrast, an actual lookup of a missing name or a wrong label rejects at the
-- ideal table. Execution faults even if the continuation ignores the answer.
def ignoring : Process I Bool := do
  let _ : Bool ← perform (asks I 2 ⟨0⟩ 1)
  pure true

def atNames :=
  idealInteraction I (fun _ => Unit) (fun _ : Unit => (pure () : Process I Unit))
    (fun _ _ => ignoring I)

theorem absent (output : Bool) :
    ¬ (atNames I).accepts () ((), []) output := by
  change none ≠ some output
  simp

example (output : Bool) (values : Fin 3 → Nat) :
    ¬ (atNames I).accepts () ((), [⟨numbers, (), values⟩]) output := by
  change none ≠ some output
  simp

theorem missing :
    Execution.observe (World.none I) (ignoring I) = pure (.error .fault) := by kernel_rfl

example (values : Fin 3 → Nat) :
    (Execution.run (World.none I) (ignoring I)).run ⟨[⟨numbers, values⟩], ()⟩ =
      pure (.error .fault, ⟨[⟨numbers, values⟩], ()⟩) := by kernel_rfl

-- The same typed handle succeeds on one table and fails on another.
theorem validName (bits : Fin 2 → Bool) :
    (atNames I).accepts () ((), [⟨two, (), bits⟩]) true := by
  apply (idealInteraction_accepts_value_iff (I := I) (Salt := fun _ => Unit)
    [⟨two, (), bits⟩] (fun _ : Unit => pure ()) (fun _ _ => ignoring I) () () true).mpr
  kernel_rfl

example (handles : Handles OracleLabel (Salted (fun _ => Unit) (PayloadOf I))) (value : Bool)
    (accepted : (atNames I).accepts () ((), handles) value) :
    ReadsFrom (Sent.ofHandles handles) (ignoring I) ∧
      (Execution.run (World.none I) (ignoring I)).run ⟨Sent.ofHandles handles, ()⟩ =
        pure (.ok value, ⟨Sent.ofHandles handles, ()⟩) := by
  have success := (idealInteraction_accepts_value_iff handles (fun _ : Unit => pure ())
    (fun _ _ => ignoring I) () () value).mp accepted
  have access := Execution.access_of_return success
  exact ⟨access, by simpa [success] using access.run (World.none I) () []⟩

/-- Whether a process starts by performing an operation. -/
def performsFirst {α : Type} : Process I α → Bool :=
  OracleComp.construct (C := fun _ => Bool) (fun _ => false)
    fun node _ _ =>
      match node with
      | .inl _ => true
      | .inr _ => false

-- The control of reading from a store: the decision that asks the first message does not read
-- from the store with no message. It is no value and no exit, and no message is held.
example : ¬ ReadsFrom (I := I) [] (ignoring I) := by
  intro access
  generalize same : ignoring I = process at access
  have first : performsFirst I process = true := same ▸ rfl
  cases access with
  | pure value => exact Bool.false_ne_true first
  | exit which => exact Bool.false_ne_true first
  | query asked held next => simp at held

-- At this bad address the ideal interaction accepts no output, and the run faults, which is no
-- acceptance; it is no rejection either, which the strict reading does not see.
example : notRejected (Execution.decideAt [] (ignoring I)) = true ∧
    accepts (Execution.decideAt [] (ignoring I)) = false := by
  exact ⟨rfl, rfl⟩

/-! ## A typed handle can still name no message

The definition below ignores the reply, just like `ignoring`. The handle has the
right kind and size. The type alone says nothing about the contents of this store. -/

def ignoreReply : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.handle word.key [.literal 2] [], .bounded (.literal 2)],
    .bool, ⟨[(word.operation .query).key], []⟩⟩
  body := .mk [.op .bool (word.operation .query).key ⟨[.literal 2], []⟩ [1, 0],
    .compute .bool (.boolean true)] 0

def code : Resolved := .mk ignoreReply 0 [] [] [] []

example : code.checked vocabulary = true ∧ code.linked vocabulary = true ∧
    code.signature.interface.keys.all InterfaceBound.queries.admits = true := by decide +kernel

def arguments : List (Val I.carrier) := [.handle word.key [2] [] 0, .nat 1]

example : ReadsAll I (groundAll [] [] [] code.signature.parameters) (arguments I) := rfl

example : meaning I code [] (arguments I) = (ignoring I >>= fun b => pure (Val.bool b)) := by
  kernel_rfl

example :
    Execution.observe (World.none I) (meaning I code [] (arguments I)) =
      pure (.error .fault) := by
  kernel_rfl

example (output : Val I.carrier) :
    ¬ (idealInteraction I (fun _ => Unit) (fun _ : Unit => pure ())
      (fun _ _ => meaning I code [] (arguments I))).accepts () ((), []) output := by
  change none ≠ some output
  simp

end DemonstrandumTests.Bridge.Program.Named
