module

public import Zkc.Core.Scheme.Refs
public import Zkc.Core.Meaning.Role

@[expose] public section

/-!
The statement of a scheme as values, and a label as a value.

The statement is what the prover and the verifier both hold of the entry's inputs
(`statementOf` gives its types). `statementValues` reads it from one role's part of the inputs
and `inputsStatement` from the inputs themselves; each of the two roles reads the same
(`statementValues_hideAll`), of the types that `statementOf` gives (`statementValues_types`).
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

/-- The bytes of a label, as a value. -/
def labelValue (label : List Nat) (bytes : ∀ b, b ∈ label → b < 256) : M.Val bytesTy :=
  Ty.readLiteral M bytesTy (label.length :: label)
    (bytesLiteral_reads label bytes)

/-- The values of the statement that a role of the two has: the inputs that both the prover and
the verifier hold, in order. -/
def statementValues (r prover verifier : Role) :
    {ins : List (LTy V)} → HList (RV M r) ins → List ((τ : V.Ty) × M.Val τ)
  | [], .nil => []
  | a :: _, .cons v rest =>
      if h : r ∈ a.holders ∧ prover ∈ a.holders ∧ verifier ∈ a.holders then
        ⟨a.ty, reveal M h.1 v⟩ :: statementValues r prover verifier rest
      else statementValues r prover verifier rest

/-- The statement of a protocol's inputs: the values that both the prover and the verifier
hold, in order. -/
def inputsStatement (prover verifier : Role) :
    {ins : List (LTy V)} → HList (LVal M) ins → List ((τ : V.Ty) × M.Val τ)
  | [], .nil => []
  | a :: _, .cons v rest =>
      if prover ∈ a.holders ∧ verifier ∈ a.holders then
        ⟨a.ty, v⟩ :: inputsStatement prover verifier rest
      else inputsStatement prover verifier rest

/-- **Each of the two roles has the statement**: what it reads of its part of the inputs is the
statement of the inputs. -/
theorem statementValues_hideAll {r prover verifier : Role} (side : r = prover ∨ r = verifier) :
    ∀ {ins : List (LTy V)} (values : HList (LVal M) ins),
      statementValues M r prover verifier (hideAll M r values) =
        inputsStatement M prover verifier values
  | [], .nil => rfl
  | a :: _, .cons v rest => by
      have ih := statementValues_hideAll side rest
      by_cases both : prover ∈ a.holders ∧ verifier ∈ a.holders
      · have mine : r ∈ a.holders := by rcases side with rfl | rfl; exact both.1; exact both.2
        simp only [statementValues, inputsStatement, hideAll, HList.map,
          dite_eq_left (And.intro mine both), ite_eq_left both]
        rw [show HList.map (hide M r) rest = hideAll M r rest from rfl, ih]
        exact congrArg (fun x => (⟨a.ty, x⟩ : (τ : V.Ty) × M.Val τ) :: _) (reveal_hide M mine v)
      · have none : ¬ (r ∈ a.holders ∧ prover ∈ a.holders ∧ verifier ∈ a.holders) :=
          fun h => both h.2
        simp only [statementValues, inputsStatement, hideAll, HList.map, dite_eq_right none,
          ite_eq_right both]
        exact ih

/-- **The types of the statement that one of the two roles reads**: those of the inputs that
both the prover and the verifier hold, in order (`statementOf` of a header). -/
theorem statementValues_types {r prover verifier : Role} (side : r = prover ∨ r = verifier) :
    ∀ {ins : List (LTy V)} (values : HList (RV M r) ins),
      (statementValues M r prover verifier values).map (·.1) =
        ins.filterMap fun a =>
          if prover ∈ a.holders ∧ verifier ∈ a.holders then some a.ty else none
  | [], .nil => rfl
  | a :: _, .cons v rest => by
      have ih := statementValues_types side rest
      by_cases both : prover ∈ a.holders ∧ verifier ∈ a.holders
      · have mine : r ∈ a.holders := by rcases side with rfl | rfl; exact both.1; exact both.2
        simp only [statementValues, dite_eq_left (And.intro mine both), List.map_cons,
          List.filterMap_cons, ite_eq_left both]
        rw [ih]
      · have none : ¬ (r ∈ a.holders ∧ prover ∈ a.holders ∧ verifier ∈ a.holders) :=
          fun h => both h.2
        simp only [statementValues, dite_eq_right none, List.filterMap_cons, ite_eq_right both]
        exact ih

end

end Zkc.Core
