module

public import Demonstrandum.Substrate

/-!
# The law of instantiation

A declaration's type, instantiated at the static arguments of a use, evaluates at the place of
use to what the declaration's type evaluates to at the values of those arguments. It is what
makes the type of a node of a process, computed from its declaration and its static values,
the type that the code at the use was checked at.

It holds for a type that mentions no public natural of its own place; the tests hold the
cases outside it, where it fails.

SKELETON: the statement is real; its proof is a hole.
-/

namespace Demonstrandum

open Quod.Datum

public section

set_option warn.sorry false in
/-- The instance of a declaration's type, at the place of use, is the declaration's type at
the values of the arguments there. `arities` are the arities of the declaration's families.

HOLE(semantics.instantiate): the proof. -/
theorem eval_instantiate (type : Ty) (naturals : List NatExpr) (families : List Ty)
    (arities : List Nat)
    (closed : type.wellScoped naturals.length arities 0 = true)
    (count : families.length = arities.length)
    (useNaturals : List Nat) (useFamilies : List (List Nat → GroundTy)) (useIndices : List Nat) :
    (Ty.instantiate naturals families type).eval useNaturals useFamilies useIndices =
      type.eval (naturals.map (·.eval useNaturals useIndices))
        (families.map (Ty.family useNaturals useFamilies useIndices)) [] :=
  sorry

end

end Demonstrandum
