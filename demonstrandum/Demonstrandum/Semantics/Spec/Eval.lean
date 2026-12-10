module

public import Demonstrandum.Semantics.Spec.Signature
public import Quod.Datum.Resolved

/-!
# The interpreter

One interpreter gives code its meaning. The meaning of a definition is a function of the
meanings of what fills its slots: nothing is looked up. The meaning of code in hand, a
definition with its fillers, is that function along the tree of fillers. A call is the meaning of its slot; an
operation is a node; running a body under a package is the fold of the package's handler.

SKELETON: the types and the meaning of code in hand are real. The interpreter, the
interpreter of a package and the cost are holes. The interpreter is filled before `derive`,
which unfolds it in every equation.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- The meaning of a definition with its families and slots bound: naturals and values to a
process of a value. -/
abbrev Meaning {vocabulary : Vocabulary} (I : Interpretation vocabulary) :=
  List Nat → List (Val I.carrier) → Process I (Val I.carrier)

/-- The meaning of a package with its families and slots bound: at naturals and values, a
handler of the operations with the package's state, which performs operations itself. It
answers the operations that the package provides and passes every other one through. It is no
handler of an exit: a package cannot answer one, so a rejection or a stop under a package
ends the run. It is the library's handler with a state, as a world and a peer are. -/
abbrev PackageMeaning {vocabulary : Vocabulary} (I : Interpretation vocabulary) :=
  List Nat → List (Val I.carrier) →
    QueryImpl.Stateful (signature I) (operations I) (Val I.carrier)

/-- A handler of the operations on the whole signature: an exit passes through. -/
def underPackage {vocabulary : Vocabulary} (I : Interpretation vocabulary)
    (handler : QueryImpl.Stateful (signature I) (operations I) (Val I.carrier)) :
    QueryImpl.Stateful (signature I) (signature I) (Val I.carrier) :=
  let exits : QueryImpl control (StateT (Val I.carrier) (Process I)) :=
    ⟨fun exit => liftM (liftM ((signature I).query (.inr exit)) : Process I (control.Range exit))⟩
  handler + exits

/-- What linking binds. -/
structure Environment {vocabulary : Vocabulary} (I : Interpretation vocabulary) where
  /-- The families: the ground type at each list of arguments. -/
  families : List (List Nat → GroundTy)
  slots : List (Meaning I)
  packages : List (PackageMeaning I)

set_option warn.sorry false in
/-- The meaning of a definition. A function and an operation are taken by key from the
vocabulary of the interpretation. The definition's own copy of a declaration is what it
assumes of the key: where it is not the vocabulary's declaration, the run stops.

HOLE(semantics.eval): the body. -/
@[no_expose] def eval {vocabulary : Vocabulary} (I : Interpretation vocabulary) (environment : Environment I) (definition : Def) : Meaning I :=
  sorry

set_option warn.sorry false in
/-- The meaning of a package.

HOLE(semantics.evalPackage): the body. -/
@[no_expose] def evalPackage {vocabulary : Vocabulary} (I : Interpretation vocabulary) (environment : Environment I) (package : Package) :
    PackageMeaning I :=
  sorry

mutual

/-- The meaning of code in hand: the meaning of the definition in the environment of the
meanings of what fills its slots and packages. -/
def meaning {vocabulary : Vocabulary} (I : Interpretation vocabulary) : Resolved → Meaning I
  | .mk code families slots packages =>
    eval I ⟨families.map (Ty.family [] [] []), meanings I slots, packageMeanings I packages⟩ code

/-- The meaning of a package in hand. -/
def packageMeaning {vocabulary : Vocabulary} (I : Interpretation vocabulary) : ResolvedPackage → PackageMeaning I
  | .mk code families slots packages =>
    evalPackage I
      ⟨families.map (Ty.family [] [] []), meanings I slots, packageMeanings I packages⟩ code

/-- The meanings of what fills the slots. -/
def meanings {vocabulary : Vocabulary} (I : Interpretation vocabulary) : List Resolved → List (Meaning I)
  | [] => []
  | first :: rest => meaning I first :: meanings I rest

/-- The meanings of what fills the packages. -/
def packageMeanings {vocabulary : Vocabulary} (I : Interpretation vocabulary) : List ResolvedPackage → List (PackageMeaning I)
  | [] => []
  | first :: rest => packageMeaning I first :: packageMeanings I rest

end

/-- What a cost counts: an operation, or a call of a primitive function. -/
inductive Counted where
  | operation (key : OperationKey)
  | function (key : Key)

set_option warn.sorry false in
/-- The cost of code in hand at naturals: for each thing counted, the most of it on any path
through the code. It is a bound read off the code, with no interpretation and no value: a
loop and a search count their bound and a branch its largest arm. So the cost of a search is
that of every round it may make; how many it makes is a fact about its meaning. It cannot be
a function of the meaning:
two definitions with one meaning may differ in the work they do without an operation.

HOLE(semantics.cost): the body. -/
@[no_expose] def cost (code : Resolved) (naturals : List Nat) : Counted → Nat :=
  sorry

end

end Demonstrandum
