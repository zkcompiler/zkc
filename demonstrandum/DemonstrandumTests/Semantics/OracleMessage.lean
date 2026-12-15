module

import Demonstrandum.Semantics.Spec.Run
import Demonstrandum.Semantics.Spec.Exits
import Demonstrandum.Semantics.Types.Size

/-! An oracle message in a run. The send of a kind is said in public: it is performed once, as
the operation of the side that sends, and the side that hears gets the handle that was
replied. A query through the handle is an operation of the side that asks it: nothing of the
payload crosses between the sides. What answers the send and the query is outside the run. -/

namespace DemonstrandumTests.Semantics.OracleMessage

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

/-- The read of a word: its Boolean at a position. A word has no type parameter, so its read
is a function of its own unit, written over the word's one natural. -/
def wordAt : FunctionDecl :=
  ⟨key% "word.at", ⟨1, []⟩, [.sequence .bool (.parameter 0), .bounded (.parameter 0)], .bool,
    false, false⟩

abbrev vocabulary : Vocabulary := ⟨[], [wordAt], [], [word]⟩

-- The vocabulary is one of a unit, so it has an interpretation.
example : vocabulary.check = .ok () := rfl

variable (I : Interpretation vocabulary)

def sends (payload : Fin 2 → Bool) : Operation I :=
  ⟨word.operation .send, [2], [], rfl, (payload, ())⟩

def gets (length : Nat) : Operation I := ⟨word.operation .receive, [length], [], rfl, ()⟩

/-- The query of a word at a length, through a handle at that length, at a position below it:
the node's handle is the handle's name, and its position is the position at the length that
the kind's size has there. -/
def asks (length : Nat) (handle : Handle key% "word" [length] []) (index : Fin length) :
    Operation I :=
  ⟨word.operation .query, [length], [], rfl,
    (⟨handle.name⟩, Fin.cast (Size.eval_parameter [length] [] 0).symm index, ())⟩

def sender (payload : Fin 2 → Bool) : Process I Unit := do
  let _ : Handle key% "word" [2] [] ← perform (sends I payload)
  pure ()

def asker : Process I Bool := do
  let handle : Handle key% "word" [2] [] ← perform (gets I 2)
  perform (asks I 2 handle 1)

-- The send is one operation of the run, with the payload in it; the handle that it replies
-- is what the other side gets, and that side's query is an operation of the run.
example (payload : Fin 2 → Bool) : link [0] [1] (sender I payload) (asker I) = (do
    let handle : Handle key% "word" [2] [] ← perform (sends I payload)
    let answer : Bool ← perform (asks I 2 handle 1)
    pure ((), answer)) := rfl

/-- A side that gets the handle at another length than it was sent at. -/
def askerAtThree : Process I Bool := do
  let handle : Handle key% "word" [3] [] ← perform (gets I 3)
  perform (asks I 3 handle 2)

-- A handle value holds the kind and the naturals that it was sent at, and it reads at them
-- only: a side that gets it at another length rejects, as for any value that does not read
-- at the type of the node that hears it. So no query asks a message at another length than
-- its own.
example (payload : Fin 2 → Bool) :
    (simulateQ (exits I) (link [0] [1] (sender I payload) (askerAtThree I))).run = (do
    let _ ← liftM ((operations I).query (sends I payload))
    pure (.error .reject)) := rfl

/-! ## A kind with a type of its items -/

/-- A kind of oracle message with a type parameter: items of that type, as many as its
natural says. -/
def table : KindDecl where
  key := key% "table"
  statics := ⟨1, [.data]⟩
  payload := .sequence (.parameter 0 []) (.parameter 0)
  index := .bounded (.parameter 0)
  answer := .parameter 0 []
  read := Core.sequenceItem.key
  readArgs := ⟨[.parameter 0], [.parameter 0 []]⟩

abbrev withTable : Vocabulary := ⟨[], [], [], [table]⟩

example : withTable.check = .ok () := rfl

variable (J : Interpretation withTable)

def sendsBooleans (payload : Fin 2 → Bool) : Operation J :=
  ⟨table.operation .send, [2], [.bool], rfl, (payload, ())⟩

def getsAt (type : GroundTy) (admitted : admits withTable (table.operation .receive) [2] [type] = true) :
    Operation J :=
  ⟨table.operation .receive, [2], [type], admitted, ()⟩

def asksAt (type : GroundTy) (admitted : admits withTable (table.operation .query) [2] [type] = true)
    (handle : Handle key% "table" [2] [type]) (index : Fin 2) : Operation J :=
  ⟨table.operation .query, [2], [type], admitted, (handle, index, ())⟩

def senderOfBooleans (payload : Fin 2 → Bool) : Process J Unit := do
  let _ : Handle key% "table" [2] [.bool] ← perform (sendsBooleans J payload)
  pure ()

/-- A side that gets the handle at the type of items that it was sent at, and asks it. -/
def askerOfBooleans : Process J Bool := do
  let handle : Handle key% "table" [2] [.bool] ← perform (getsAt J .bool rfl)
  perform (asksAt J .bool rfl handle 1)

/-- A side that gets the handle as a table of naturals, and asks it. -/
def askerOfNaturals : Process J Nat := do
  let handle : Handle key% "table" [2] [.nat] ← perform (getsAt J .nat rfl)
  perform (asksAt J .nat rfl handle 1)

example (payload : Fin 2 → Bool) :
    link [0] [1] (senderOfBooleans J payload) (askerOfBooleans J) = (do
      let handle : Handle key% "table" [2] [.bool] ← perform (sendsBooleans J payload)
      let answer : Bool ← perform (asksAt J .bool rfl handle 1)
      pure ((), answer)) := rfl

-- A handle value holds the types that it was sent at. A table of Booleans that a side gets
-- as a table of naturals is a rejection where it is heard: no query asks a Boolean message
-- for a natural, which no world could answer honestly.
example (payload : Fin 2 → Bool) :
    (simulateQ (exits J) (link [0] [1] (senderOfBooleans J payload) (askerOfNaturals J))).run = (do
    let _ ← liftM ((operations J).query (sendsBooleans J payload))
    pure (.error .reject)) := rfl

end DemonstrandumTests.Semantics.OracleMessage
