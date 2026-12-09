module

public import Demonstrandum.Semantics.Spec.Signature

/-!
# The exits of a run

`stop` and `reject` are the two exits of the signature. A run ends at an exit, with the exit
as its outcome: `stop` is an error, `reject` is the verdict false. Nothing is answered to an
exit, so the code after it does not run, in a verifier and in a proof about it alike. There is
one reading of code.

The handler is stated for any signature `base` beside the exits and any monad that answers it:
a world of a game answers in a monad of states over distributions; the code's signature is
the case `base := operations I`, and `pass := QueryImpl.id' base` passes every other operation
through unchanged. The outcome is the outer layer, so what answered the operations before an
exit stays as it is: a world's state at a rejection is the state after the operations that
the run did perform.

SKELETON: real. Its equations are `Demonstrandum.Semantics.Exits`.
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

/-- An exit ends the run, as its outcome. -/
def exitControl (n : Type → Type) [Monad n] : QueryImpl control (ExceptT Exit n) :=
  ⟨fun exit => throw exit⟩

/-- The run over `pass`: `pass` answers the operations, and an exit ends the run. -/
def withExits : QueryImpl (base + control) (ExceptT Exit n) :=
  passThrough pass (ExceptT Exit n) + exitControl n

end Handlers

/-- The run of code: every operation is passed through, and an exit ends the run. -/
def exits {vocabulary : Quod.Datum.Vocabulary} (I : Interpretation vocabulary) :
    QueryImpl (signature I) (ExceptT Exit (OracleComp (operations I))) :=
  withExits (QueryImpl.id' (operations I))

/-- The verdict of an outcome: a value is an acceptance, a rejection is the verdict false, and
a stop is no verdict. -/
def verdict {α : Type} : Except Exit α → Option Bool
  | .ok _ => some true
  | .error .reject => some false
  | .error .stop => none

/-- Whether an outcome is an acceptance. A game that asks the honest code to accept reads an
outcome so: a stop is a failure. -/
def accepts {α : Type} (outcome : Except Exit α) : Bool :=
  verdict outcome == some true

/-- Whether an outcome is no rejection: an acceptance, or a stop. A game that an adversary
wins by an acceptance reads an outcome so: a stop counts for the adversary. The interpreter
may stop where the printed code goes on (a value outside a domain, an operation outside an
interface); with this reading the two need agree only up to the interpreter's first stop. -/
def notRejected {α : Type} (outcome : Except Exit α) : Bool :=
  verdict outcome != some false

end

end Demonstrandum
