module

public import Demonstrandum.Semantics.Spec.Signature

/-!
# The ends of a run

A run ends at one of the three ends of the signature, with that end as its outcome: `reject`
is the verdict false; `stop` and `fault` are errors, the first a domain condition of the run
and the second the interpreter's own refusal of code that no check accepts. Nothing is
answered to an end, so the code after it does not run, in a verifier and in a proof about it
alike. There is one reading of code. A run that returns a value is an acceptance, whatever
the value: a verifier returns the empty tuple, and its verdict is how its run ends.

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
@[expose] public section

section Handlers

variable {ι : Type} {base : OracleSpec.{0, 0} ι} {n : Type → Type} [Monad n]
  (pass : QueryImpl base n)

/-- The other operations, passed on into a monad over the monad that answers them. -/
def passThrough (m : Type → Type) [MonadLiftT n m] : QueryImpl base m :=
  ⟨fun operation => liftM (pass operation)⟩

/-- An exit ends the run, as its outcome. -/
def exitControl (n : Type → Type) [Monad n] : QueryImpl control (ExceptT Ending n) :=
  ⟨fun exit => throw exit⟩

/-- The run over `pass`: `pass` answers the operations, and an exit ends the run. -/
def withExits : QueryImpl (base + control) (ExceptT Ending n) :=
  passThrough pass (ExceptT Ending n) + exitControl n

end Handlers

/-- The run of code: every operation is passed through, and an exit ends the run. -/
def exits {vocabulary : Quod.Datum.Vocabulary} (I : Interpretation vocabulary) :
    QueryImpl (signature I) (ExceptT Ending (OracleComp (operations I))) :=
  withExits (QueryImpl.id' (operations I))

/-- The verdict of an outcome: a value is an acceptance, a rejection is the verdict false, and
a stop or a fault is no verdict. -/
def verdict {α : Type} : Except Ending α → Option Bool
  | .ok _ => some true
  | .error .reject => some false
  | .error .stop | .error .fault => none

/-- Whether an outcome is an acceptance: the run returned a value. Every game of a property
reads a verifier's outcome so. Where the honest code must accept, a stop or a fault is a
failure; where an adversary wins by an acceptance, a stop or a fault counts for no one. -/
def accepts {α : Type} (outcome : Except Ending α) : Bool :=
  verdict outcome == some true

/-- Whether an outcome is no rejection: an acceptance, a stop or a fault. No game of a
property reads an outcome so. The game in which a verifier does not reject a false claim
(`Model.unrejected`) does, and an equation of a verifier's run may be stated with it; a bound
of that game is a bound of the game of soundness, and the two have the same advantage where
the verifier is total at the model (`Model.total`). -/
def notRejected {α : Type} (outcome : Except Ending α) : Bool :=
  verdict outcome != some false

end

end Demonstrandum
