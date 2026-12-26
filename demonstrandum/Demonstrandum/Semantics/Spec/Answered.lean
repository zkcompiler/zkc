module

public import Demonstrandum.Semantics.Spec.Exits

/-!
# The run of code at a function

A game answers the operations of code in a world, which has a state and draws. Where one function
answers every operation, code has one run, with no state and no draw (`Process.answered`). It is the
reading of code that every world has (`withExits`), at the monad of a value or none.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

variable {vocabulary : Quod.Datum.Vocabulary} {I : Interpretation vocabulary} {α : Type}

/-- A function that answers operations; none where it has no answer. -/
abbrev AnswerFunction (I : Interpretation vocabulary) : Type :=
  (operation : Operation I) → Option (El I.carrier operation.reply)

/-- **The run of a process at a function that answers its operations**: how it ends, and none where
it asks an operation that has no answer. -/
def Process.answered (answer : AnswerFunction I) (process : Process I α) :
    Option (Except Ending α) :=
  (simulateQ (withExits ⟨answer⟩) process).run

end

end Demonstrandum
