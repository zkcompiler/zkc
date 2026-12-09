module

public import Demonstrandum.Semantics.Spec.Signature
public import Quod.Datum.Resolved

/-!
# The interpreter

One interpreter gives code its meaning. The meaning of a definition is a function of the
meanings of what fills its slots: nothing is looked up. The meaning of code in hand, a
definition with its fillers, is that function along the tree of fillers. A call is the meaning of its slot; an
operation is a node; running a body under a package is the fold of the package's handler.

SKELETON: the types and the meaning of code in hand are real. HOLE(semantics.eval),
HOLE(semantics.cost): the bodies. The interpreter is the first thing filled, with `derive`,
since an equation unfolds it.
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
@[no_expose] def eval (I : Interpretation) (environment : Environment I) (definition : Def) : Meaning I :=
  sorry

set_option warn.sorry false in
/-- The meaning of a package. -/
@[no_expose] def evalPackage (I : Interpretation) (environment : Environment I) (package : Package) :
    PackageMeaning I :=
  sorry

mutual

/-- The meaning of code in hand: the meaning of the definition in the environment of the
meanings of what fills its slots and packages. -/
def meaning (I : Interpretation) : Resolved → Meaning I
  | .mk code families slots packages =>
    eval I ⟨families.map (⟨·, [], [], []⟩), meanings I slots, packageMeanings I packages⟩ code

/-- The meaning of a package in hand. -/
def packageMeaning (I : Interpretation) : ResolvedPackage → PackageMeaning I
  | .mk code families slots packages =>
    evalPackage I ⟨families.map (⟨·, [], [], []⟩), meanings I slots, packageMeanings I packages⟩
      code

/-- The meanings of what fills the slots. -/
def meanings (I : Interpretation) : List Resolved → List (Meaning I)
  | [] => []
  | first :: rest => meaning I first :: meanings I rest

/-- The meanings of what fills the packages. -/
def packageMeanings (I : Interpretation) : List ResolvedPackage → List (PackageMeaning I)
  | [] => []
  | first :: rest => packageMeaning I first :: packageMeanings I rest

end

set_option warn.sorry false in
/-- The cost of code in hand at naturals and values: the most primitive calls and operations
that a run makes. It is a function of the code. It cannot be one of the meaning: two
definitions with one meaning may differ in the work they do without an operation. -/
@[no_expose] def cost (I : Interpretation) (code : Resolved) : List Nat → List (Val I.carrier) → Nat :=
  sorry

end

end Demonstrandum
