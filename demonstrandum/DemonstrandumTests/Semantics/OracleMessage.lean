module

import Demonstrandum.Semantics.Spec.Run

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

abbrev vocabulary : Vocabulary := ⟨[], [], [], [word]⟩

variable (I : Interpretation vocabulary)

def sends (payload : Fin 2 → Bool) : Operation I :=
  ⟨word.operation .send, [2], [], rfl, (payload, ())⟩

def gets (length : Nat) : Operation I := ⟨word.operation .receive, [length], [], rfl, ()⟩

def asks (length : Nat) (handle : Handle key% "word" [length]) (index : Fin length) :
    Operation I :=
  ⟨word.operation .query, [length], [], rfl, (handle, index, ())⟩

def sender (payload : Fin 2 → Bool) : Process I Unit := do
  let _ : Handle key% "word" [2] ← perform (sends I payload)
  pure ()

def asker : Process I Bool := do
  let handle : Handle key% "word" [2] ← perform (gets I 2)
  perform (asks I 2 handle 1)

-- The send is one operation of the run, with the payload in it; the handle that it replies
-- is what the other side gets, and that side's query is an operation of the run.
example (payload : Fin 2 → Bool) : link [0] [1] (sender I payload) (asker I) = (do
    let handle : Handle key% "word" [2] ← perform (sends I payload)
    let answer : Bool ← perform (asks I 2 handle 1)
    pure ((), answer)) := rfl

/-- A side that gets the handle at another length than it was sent at. -/
def askerAtThree : Process I Bool := do
  let handle : Handle key% "word" [3] ← perform (gets I 3)
  perform (asks I 3 handle 2)

-- A handle value holds the kind and the naturals that it was sent at, and it reads at them
-- only: a side that gets it at another length rejects, as for any value that does not read
-- at the type of the node that hears it. So no query asks a message at another length than
-- its own.
example (payload : Fin 2 → Bool) :
    (simulateQ (exits I) (link [0] [1] (sender I payload) (askerAtThree I))).run = (do
    let _ ← liftM ((operations I).query (sends I payload))
    pure (.error .reject)) := rfl

end DemonstrandumTests.Semantics.OracleMessage
