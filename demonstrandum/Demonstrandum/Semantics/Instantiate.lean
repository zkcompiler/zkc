module

public import Quod.Datum.Ground

/-!
# Laws of written types

The datum holds definitions and no theorem; a law about one of its functions is stated on
this side. Two laws are here.

A declaration's type, instantiated at the static arguments of a use, evaluates at the place of
use to what the declaration's type evaluates to at the values of those arguments. It is what
makes the type of a node of a process, computed from its declaration and its static values,
the type that the code at the use was checked at.

It holds for a type that mentions no public natural of its own place; the tests hold the
cases outside it, where it fails.

The strict evaluation of a static expression, where it has a value, gives the value of the
total one: so a bound that is evaluated strictly is the bound that the expression denotes,
and is none where the total evaluation would have taken a default.

SKELETON: the statement of the law of instantiation is real; its proof is a hole. The law of
strict evaluation is proved.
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

/-- Where the strict evaluation of a static expression has a value, it is the value of the
total evaluation. -/
theorem _root_.Quod.Datum.NatExpr.eval_of_eval? (naturals indices : List Nat)
    (expression : NatExpr) :
    ∀ value, expression.eval? naturals indices = some value →
      expression.eval naturals indices = value := by
  induction expression with
  | literal constant =>
    intro value strict
    simpa [NatExpr.eval?, NatExpr.eval] using strict
  | parameter position =>
    intro value strict
    simp only [NatExpr.eval?] at strict
    simp [NatExpr.eval, List.getD_eq_getElem?_getD, strict]
  | index depth =>
    intro value strict
    simp only [NatExpr.eval?] at strict
    simp [NatExpr.eval, List.getD_eq_getElem?_getD, strict]
  | add left right leftLaw rightLaw =>
    intro value strict
    simp only [NatExpr.eval?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at strict
    obtain ⟨first, firstIs, second, secondIs, total⟩ := strict
    simp [NatExpr.eval, leftLaw first firstIs, rightLaw second secondIs, total]
  | sub left right leftLaw rightLaw =>
    intro value strict
    simp only [NatExpr.eval?, Option.bind_eq_some_iff] at strict
    obtain ⟨first, firstIs, second, secondIs, total⟩ := strict
    split at total
    · simp only [Option.some.injEq] at total
      simp [NatExpr.eval, leftLaw first firstIs, rightLaw second secondIs, total]
    · cases total
  | mul left right leftLaw rightLaw =>
    intro value strict
    simp only [NatExpr.eval?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at strict
    obtain ⟨first, firstIs, second, secondIs, total⟩ := strict
    simp [NatExpr.eval, leftLaw first firstIs, rightLaw second secondIs, total]
  | div left right leftLaw rightLaw =>
    intro value strict
    simp only [NatExpr.eval?, Option.bind_eq_some_iff] at strict
    obtain ⟨first, firstIs, second, secondIs, total⟩ := strict
    split at total
    · cases total
    · simp only [Option.some.injEq] at total
      simp [NatExpr.eval, leftLaw first firstIs, rightLaw second secondIs, total]
  | pow base exponent baseLaw exponentLaw =>
    intro value strict
    simp only [NatExpr.eval?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at strict
    obtain ⟨first, firstIs, second, secondIs, total⟩ := strict
    simp [NatExpr.eval, baseLaw first firstIs, exponentLaw second secondIs, total]

end

end Demonstrandum
