module

public import Demonstrandum.Semantics.Spec.Eval
public import Quod.Datum.Check.Code
import Demonstrandum.Semantics.Steps
import Demonstrandum.Semantics.Types.Instantiate

/-!
# A natural that code gives, written in scope

Code gives two kinds of naturals. A static natural of a use (of a function, an operation, a
call or a package), the bound of a loop and a leading natural of a filler are sizes, and the
interpreter takes the value of a size (`sized`). Where the check found a size written in
scope, it has that value, which is what a written type is evaluated with, and the run does not
end there. A size that is well formed at a place (`Place.sizes`) is written in scope.

The natural of an expression is a static expression, and the interpreter evaluates it
strictly (`strict`). Where the check found it written in scope, the run stops where it has no
value, which is no fault, and its value is that of the total evaluation.
-/

namespace Demonstrandum

open Quod.Datum

public section

/-- A size that is well formed at a place is written in scope there. -/
theorem Place.wellScoped_of_sizes {place : Place} {indices : Nat} {size : Size}
    (formed : place.sizes indices size = true) : size.wellScoped place.naturals indices = true :=
  (Bool.and_eq_true_iff.mp formed).1

/-- Sizes that are each well formed at a place are each written in scope there. -/
theorem Place.wellScoped_of_sizesAll {place : Place} {indices : Nat} {sizes : List Size}
    (formed : sizes.all (place.sizes indices) = true) :
    sizes.all (·.wellScoped place.naturals indices) = true :=
  List.all_eq_true.mpr fun size member =>
    Place.wellScoped_of_sizes (List.all_eq_true.mp formed size member)

/-- The value of a size that is written in scope: the size's value. -/
theorem sized_of_wellScoped (naturals indices : List Nat) (size : Size)
    (within : size.wellScoped naturals.length indices.length = true) :
    sized naturals indices size = .ok (size.eval naturals indices) := by
  rw [sized_eq]
  simp only [within, ↓reduceIte]

/-- The values of sizes that are written in scope: the sizes' values. -/
theorem mapM_sized_of_wellScoped (naturals indices : List Nat) :
    (sizes : List Size) → sizes.all (·.wellScoped naturals.length indices.length) = true →
    sizes.mapM (sized naturals indices) = .ok (sizes.map (·.eval naturals indices))
  | [], _ => rfl
  | size :: rest, within => by
    simp only [List.all_cons, Bool.and_eq_true] at within
    rw [List.mapM_cons, sized_of_wellScoped naturals indices size within.1,
      mapM_sized_of_wellScoped naturals indices rest within.2]
    rfl

/-- The strict value of a natural that is written in scope: where it has none the run stops,
and where it has one it is the value of the total evaluation. -/
theorem strict_of_wellScoped (naturals indices : List Nat) (value : NatExpr)
    (within : value.wellScoped naturals.length indices.length = true) :
    (∀ which, strict naturals indices value = .error which → which = .stop) ∧
    ∀ size, strict naturals indices value = .ok size → size = value.eval naturals indices := by
  unfold strict
  cases found : value.eval? naturals indices with
  | none => simp [within]
  | some size =>
    refine ⟨fun which ends => by simp at ends, fun given gives => ?_⟩
    simp only [Except.ok.injEq] at gives
    rw [← gives]
    exact (NatExpr.eval_of_eval? naturals indices value size found).symm

/-- The strict values of naturals that are written in scope: where one has none the run stops,
and where all have one they are the values of the total evaluation. -/
theorem mapM_strict_of_wellScoped (naturals indices : List Nat) :
    (values : List NatExpr) → values.all (·.wellScoped naturals.length indices.length) = true →
    (∀ which, values.mapM (strict naturals indices) = .error which → which = .stop) ∧
    ∀ sizes, values.mapM (strict naturals indices) = .ok sizes →
      sizes = values.map (·.eval naturals indices)
  | [], _ => by simp [pure, Except.pure]
  | value :: rest, within => by
    simp only [List.all_cons, Bool.and_eq_true] at within
    obtain ⟨firstStops, firstValue⟩ := strict_of_wellScoped naturals indices value within.1
    obtain ⟨restStops, restValues⟩ := mapM_strict_of_wellScoped naturals indices rest within.2
    rw [List.mapM_cons]
    cases first : strict naturals indices value with
    | error which =>
      simp only [bind, Except.bind]
      exact ⟨fun found ends => (Except.error.inj ends) ▸ firstStops _ first,
        fun _ gives => nomatch gives⟩
    | ok size =>
      cases others : rest.mapM (strict naturals indices) with
      | error which =>
        simp only [bind, Except.bind]
        exact ⟨fun found ends => (Except.error.inj ends) ▸ restStops _ others,
          fun _ gives => nomatch gives⟩
      | ok sizes =>
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq]
        refine ⟨fun _ ends => (nomatch ends), fun found gives => ?_⟩
        rw [← gives, firstValue size first, restValues sizes others, List.map_cons]

end

end Demonstrandum
