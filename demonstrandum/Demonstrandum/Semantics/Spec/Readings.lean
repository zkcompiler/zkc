module

public import Demonstrandum.Semantics.Spec.Signature

/-!
# The two readings

`stop` and `reject` are the two exits of the signature. A reading is a handler of them, over a
handler `pass` of every other operation. The total reading has no exit: `stop` does nothing and
`reject` sets the verdict false. The strict reading, which is what runs, ends at either.

The handlers are stated for any signature `base` beside the exits; the code's signature is the
case `base := operations I`, and `pass := QueryImpl.id' base` passes every other operation
through unchanged.

SKELETON: real. The law that relates the two readings needs distributions; it is
`Demonstrandum.Security.Readings`.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

section Handlers


variable {ι : Type} {base : OracleSpec.{0, 0} ι} {κ : Type} {out : OracleSpec.{0, 0} κ}
  (pass : QueryImpl base (OracleComp out))

/-- The pass-through of the other operations into a monad over `(OracleComp out)`. -/
def passThrough (m : Type → Type) [MonadLiftT (OracleComp out) m] : QueryImpl base m :=
  ⟨fun t => liftM (pass t)⟩

/-- Strict reading of the control operations: each ends the run with its exit value. -/
def strictControl {κ : Type} {out : OracleSpec.{0, 0} κ} : QueryImpl control (ExceptT Exit (OracleComp out)) :=
  ⟨fun c => throw c⟩

/-- Total reading of the control operations: `stop` does nothing, `reject` clears the flag. -/
def totalControl {κ : Type} {out : OracleSpec.{0, 0} κ} : QueryImpl control (StateT Bool (OracleComp out)) :=
  ⟨fun c => match c with
    | .stop => pure ()
    | .reject => set false⟩

/-- The strict handler of the full signature. -/
def strictWith : QueryImpl (base + control) (ExceptT Exit (OracleComp out)) :=
  passThrough pass (ExceptT Exit (OracleComp out)) + strictControl (out := out)

/-- The total handler of the full signature. -/
def totalWith : QueryImpl (base + control) (StateT Bool (OracleComp out)) :=
  passThrough pass (StateT Bool (OracleComp out)) + totalControl (out := out)

end Handlers

/-- The strict reading of code: every operation is passed through, and an exit ends the run. -/
def strict (I : Interpretation) :
    QueryImpl (signature I) (ExceptT Exit (OracleComp (operations I))) :=
  strictWith (QueryImpl.id' (operations I))

/-- The total reading of code: every operation is passed through; the state is the verdict. -/
def total (I : Interpretation) :
    QueryImpl (signature I) (StateT Bool (OracleComp (operations I))) :=
  totalWith (QueryImpl.id' (operations I))

end

end Demonstrandum
