module

public import Demonstrandum.Semantics.Spec.Value

/-!
# The interpretation and the one signature

There is one signature for all code: the operations, and the two exits. An operation is a key
at naturals, with the types of its argument and of its reply as part of it, as data (a written
type with the values of its environment). So the type of a process does not depend on a static
parameter or on a loop index, and whether two operations are the same is decided on data. The
signature of an interface is the restriction of the one signature to the keys of the interface.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- What gives the primitives of a vocabulary their meaning. -/
structure Interpretation where
  carrier : Carriers
  /-- A primitive function at static arguments, on values. -/
  function : Key → List Nat → List Closure → List (Val carrier) → Val carrier
  /-- The domain condition of a guarded function. -/
  domain : Key → List Nat → List Closure → List (Val carrier) → Bool

/-- An operation: a node of a process. -/
structure Operation (I : Interpretation) where
  key : Key
  naturals : List Nat
  argument : Closure
  reply : Closure
  value : El I.carrier argument.ground

/-- The operations, each with the type of its reply. -/
def operations (I : Interpretation) : OracleSpec (Operation I) :=
  fun operation => El I.carrier operation.reply.ground

/-- The two exits: a domain condition failed; the verifier rejects. -/
inductive Exit where
  | stop
  | reject
  deriving DecidableEq

/-- The exits as operations. `stop` has no reply: a run ends there in every reading, and the
code after it needs no value from it, whatever its type. `reject` has a reply, because the
total reading goes on after it. -/
def control : OracleSpec Exit
  | .stop => Empty
  | .reject => Unit

/-- The one signature. -/
abbrev signature (I : Interpretation) := operations I + control

/-- The operations that `allowed` holds of. -/
def restrict (I : Interpretation) (allowed : Operation I → Prop) :
    OracleSpec { operation : Operation I // allowed operation } :=
  fun operation => El I.carrier operation.val.reply.ground

/-- The signature of an interface: the operations of its keys, and the exits. -/
abbrev precise (I : Interpretation) (interface : List Key) :=
  restrict I (·.key ∈ interface) + control

/-- A process: a term of the free monad on the one signature. -/
abbrev Process (I : Interpretation) := OracleComp (signature I)

/-- A process over an interface. -/
abbrev ProcessOver (I : Interpretation) (interface : List Key) := OracleComp (precise I interface)

end

end Demonstrandum
