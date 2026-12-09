module

public import Demonstrandum.Semantics.Spec.Signature

/-!
# The two readings

`stop` and `reject` are the two exits of the signature. A reading is a handler of them, over a
handler `pass` of every other operation.

- The strict reading is what runs: either exit ends the run, with the exit as its outcome.
- The total reading gives the verdict as a value: `reject` sets it false and the run goes on.
  It still ends at `stop`: a failed domain condition has no value to go on with.

The handlers are stated for any signature `base` beside the exits and any monad that answers
it: a world of a game answers in a monad of states over distributions; the code's signature is
the case `base := operations I`, and `pass := QueryImpl.id' base` passes every other operation
through unchanged.

SKELETON: real. The law that relates the two readings is `Demonstrandum.Semantics.Readings`.
-/

namespace Demonstrandum

open OracleSpec OracleComp
open Quod.Datum (Exit)

@[expose] public section

section Handlers

variable {ι : Type} {base : OracleSpec.{0, 0} ι} {n : Type → Type} [Monad n]
  (pass : QueryImpl base n)

/-- The other operations, passed on into a monad over the monad that answers them. -/
def passThrough (m : Type → Type) [MonadLiftT n m] : QueryImpl base m :=
  ⟨fun operation => liftM (pass operation)⟩

/-- The strict reading of the exits: each ends the run, as its outcome. -/
def strictControl (n : Type → Type) [Monad n] : QueryImpl control (ExceptT Exit n) :=
  ⟨fun exit => throw exit⟩

/-- The total reading of the exits: `stop` ends the run; `reject` sets the verdict false. -/
def totalControl (n : Type → Type) [Monad n] :
    QueryImpl control (StateT Bool (ExceptT Unit n)) :=
  ⟨fun exit =>
    match exit with
    | .stop => throw ()
    | .reject => set false⟩

/-- The strict reading over `pass`. -/
def strictWith : QueryImpl (base + control) (ExceptT Exit n) :=
  passThrough pass (ExceptT Exit n) + strictControl n

/-- The total reading over `pass`; the state is the verdict. -/
def totalWith : QueryImpl (base + control) (StateT Bool (ExceptT Unit n)) :=
  passThrough pass (StateT Bool (ExceptT Unit n)) + totalControl n

end Handlers

/-- What a total run accepts: its value, if it did not stop and the verdict is true. -/
def accepted {α : Type} : Except Unit (α × Bool) → Option α
  | .ok (value, true) => some value
  | _ => none

/-- The strict reading of code: every operation is passed through, and an exit ends the run. -/
def strict (I : Interpretation) :
    QueryImpl (signature I) (ExceptT Exit (OracleComp (operations I))) :=
  strictWith (QueryImpl.id' (operations I))

/-- The total reading of code: every operation is passed through; the state is the verdict. -/
def total (I : Interpretation) :
    QueryImpl (signature I) (StateT Bool (ExceptT Unit (OracleComp (operations I)))) :=
  totalWith (QueryImpl.id' (operations I))

end

end Demonstrandum
