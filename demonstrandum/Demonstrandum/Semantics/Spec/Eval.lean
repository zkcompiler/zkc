module

public import Demonstrandum.Semantics.Spec.Signature

/-!
# The interpreter

One interpreter gives code its meaning. The meaning of a definition is a function of the
meanings of what fills its slots: nothing is looked up. A call is the meaning of its slot; an
operation is a node; running a body under a package is the fold of the package's handler.

SKELETON: the types are real. HOLE(semantics.eval): the bodies. The interpreter is the first
thing filled, with `derive`, since an equation unfolds it.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- The meaning of a definition with its families and slots bound: naturals and values to a
process of a value. -/
abbrev Meaning (I : Interpretation) :=
  List Nat → List (Val I.carrier) → Process I (Val I.carrier)

/-- The meaning of a package with its families and slots bound: at naturals and values, a
handler of the operations it provides that threads the package's state and passes every other
operation through. -/
abbrev PackageMeaning (I : Interpretation) :=
  List Nat → List (Val I.carrier) →
    QueryImpl (signature I) (StateT (Val I.carrier) (Process I))

/-- What linking binds. -/
structure Environment (I : Interpretation) where
  /-- The families, as data: closed written types whose arguments are still to come. -/
  families : List Closure
  slots : List (Meaning I)
  packages : List (PackageMeaning I)

set_option warn.sorry false in
/-- The meaning of a definition. -/
def eval (I : Interpretation) (environment : Environment I) (definition : Def) : Meaning I :=
  sorry

set_option warn.sorry false in
/-- The meaning of a package. -/
def evalPackage (I : Interpretation) (environment : Environment I) (package : Package) :
    PackageMeaning I :=
  sorry

end

end Demonstrandum
