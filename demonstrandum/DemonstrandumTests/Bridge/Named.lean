module

import Demonstrandum.Bridge.Reading
import Demonstrandum.Semantics.Types.Size
import DemonstrandumTests.Support.KernelRfl

/-! The interaction at names of a verifier's program and its decision, on processes written
by hand over a kind of oracle message. The program hears a handle only as an oracle message
with its label; its decision's query through the handle is a query at the label and the name,
at a typed position; a rejection of the decision is a rejection, and a stop is no output. -/

namespace DemonstrandumTests.Bridge.Named

open Demonstrandum Quod.Datum

/-- A kind of oracle message: Booleans, as many as its natural says, asked one at a time. -/
def word : KindDecl where
  key := key% "word"
  statics := ⟨1, []⟩
  payload := .sequence .bool (.parameter 0)
  index := .bounded (.parameter 0)
  answer := .bool
  read := key% "word.at"

/-- A kind with a type parameter: items of that type, as many as its natural says. -/
def table : KindDecl where
  key := key% "table"
  statics := ⟨1, [.data]⟩
  payload := .sequence (.parameter 0 []) (.parameter 0)
  index := .bounded (.parameter 0)
  answer := .parameter 0 []
  read := Core.sequenceItem.key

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
  | done (name : Option (Nat × Bool × Bool))
  | rejects
  | hears
  | says

/-- How a hearing process at names stands after what is heard and the bits said as coins. -/
def stands : Hearing (Heard (Val I.carrier) OracleLabel (Name OracleLabel))
    (CoinTypeOf vocabulary) (CoinOf I) (Option (Handle key% "word" [2] [] × Bool × Bool)) →
    List (Heard (Val I.carrier) OracleLabel (Name OracleLabel) ⊕ Bool) → Stands
  | .done view, [] => .done (view.map fun view => (view.1.name, view.2))
  | .reject, [] => .rejects
  | .hear _, [] => .hears
  | .coin _ _, [] => .says
  | .hear next, .inl message :: rest => stands (next message) rest
  | .coin ⟨.bool, _⟩ next, .inr value :: rest => stands (next value) rest
  | _, _ :: _ => .rejects

-- An oracle message of the label that the program gets is heard as the handle of its name.
example : stands I ((interaction I).hearing ())
    [.inl (.oracle two 7), .inl (.plain (.bool true)), .inr false] =
    .done (some (7, true, false)) := by kernel_rfl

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
example : ((interaction I).decision () (some (⟨7⟩, true, false))).run = (do
    let answer ← second I 7
    pure (some (some (answer == true)))) := rfl

-- A rejection of the decision is a rejection.
example : ((namedInteraction I (fun (_ : Unit) => verifier I) fun _ view => rejecting I view).decision
    () (some (⟨7⟩, true, false))).run = (do
    let _ ← second I 7
    pure none) := rfl

/-- A query of a table of three naturals. -/
def asksTable (handle : Handle key% "table" [3] [.nat]) (index : Fin 3) : Operation I :=
  ⟨table.operation .query, [3], [.nat], rfl, (handle, index, ())⟩

-- A query through a handle of a kind with a type parameter is at the label with that type,
-- and its answer is of the label's answer type.
example : (decidingOf I (perform (asksTable I ⟨4⟩ 2))).run = (do
    let answer : Nat ← liftM ((Asks I).query ⟨⟨key% "table", [3], [.nat]⟩, 4, (2 : Fin 3), rfl⟩)
    pure (some (some answer))) := rfl

-- A program that ended with no view has a decision of no output, which is no rejection.
example : ((interaction I).decision () none).run = pure (some none) := rfl

/-- A decision that stops. -/
def stopping (_ : Handle key% "word" [2] [] × Bool × Bool) : Process I Bool := exit .stop

/-- A decision that does what a decision does not: it draws a coin. -/
def drawing (_ : Handle key% "word" [2] [] × Bool × Bool) : Process I Bool := perform (draw I)

-- A stop of the decision, and an operation that is no query, are no output; neither is a
-- rejection.
example : ((namedInteraction I (fun (_ : Unit) => verifier I) fun _ view => stopping I view).decision
    () (some (⟨7⟩, true, false))).run = pure (some none) := rfl
example : ((namedInteraction I (fun (_ : Unit) => verifier I) fun _ view => drawing I view).decision
    () (some (⟨7⟩, true, false))).run = pure (some none) := rfl

end DemonstrandumTests.Bridge.Named
