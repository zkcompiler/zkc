module

public import Demonstrandum.Semantics.Spec.Value

/-!
# The interpretation and the one signature

There is one signature of operations for all code. An operation is a key at naturals, with the
ground types of its argument and of its reply as part of it, so the type of a process does not
depend on a static parameter or on a loop index. The precise signature of an interface is the
restriction of the one signature to the keys of the interface.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- What gives the primitives of a vocabulary their meaning. -/
structure Interpretation where
  carrier : Carriers
  /-- A primitive function at static arguments, on values. -/
  function : Key → List Nat → List (List Nat → GroundTy) → List (Val carrier) → Val carrier
  /-- The domain condition of a guarded function. -/
  domain : Key → List Nat → List (List Nat → GroundTy) → List (Val carrier) → Bool

/-- An operation: a node of a process. -/
structure Operation (I : Interpretation) where
  key : Key
  naturals : List Nat
  argument : GroundTy
  reply : GroundTy
  value : El I.carrier argument

/-- The one signature. -/
def signature (I : Interpretation) : OracleSpec (Operation I) :=
  fun operation => El I.carrier operation.reply

/-- The one signature at the operations that `allowed` holds of. -/
def restrict (I : Interpretation) (allowed : Operation I → Prop) :
    OracleSpec { operation : Operation I // allowed operation } :=
  fun operation => El I.carrier operation.val.reply

/-- The signature of an interface: the operations of its keys. -/
abbrev precise (I : Interpretation) (interface : List Key) :=
  restrict I (·.key ∈ interface)

/-- A process: a term of the free monad on the one signature. -/
abbrev Process (I : Interpretation) := OracleComp (signature I)

/-- A process over an interface. -/
abbrev ProcessOver (I : Interpretation) (interface : List Key) := OracleComp (precise I interface)

end

end Demonstrandum
