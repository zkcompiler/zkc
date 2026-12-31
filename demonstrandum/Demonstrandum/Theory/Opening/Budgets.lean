module

public import Demonstrandum.Theory.Opening.Core

/-!
# The two budgets of a program over queries

A program over queries stays within a count of questions and a work by the probability library's
charge bound at the charge of `Core` (`charge`: one question, and the tariff of the query's
label). The bound is monotone and adds over programs in sequence by the library's laws
(`PFunctor.FreeM.IsChargeBound.mono`, `PFunctor.FreeM.IsChargeBound.bind`).

The library states the bound of a query followed by a program through the amount spent so far.
Here it is stated through what is left: a query followed at each reply by a program stays within
a count and a work exactly where the count is positive, the work covers the tariff of the query's
label, and at each reply the program stays within one question less and the tariff less
(`isChargeBound_query_bind_iff`). A query followed at each reply by a program within a budget is
so within one query more and the tariff of the query's label more (`isChargeBound_query_bind`).
-/

namespace Demonstrandum.Opening

open OracleSpec OracleComp PFunctor.FreeM

@[expose] public section

variable {Label : Type} {Handle Position Reply : Label → Type} {α : Type} {tariff : Label → Nat}
  {n w : Nat}

/-- A query followed at each reply by a program stays within a count and a work exactly where
the count is positive, the work covers the tariff of the query's label, and at each reply the
program stays within one question less and the tariff less. -/
theorem isChargeBound_query_bind_iff (q : (l : Label) × Handle l × Position l)
    (next : Reply q.1 → OracleComp (Queries Label Handle Position Reply) α) :
    IsChargeBound (liftM ((Queries Label Handle Position Reply).query q) >>= next)
        (charge tariff) (n, w) ↔
      0 < n ∧ tariff q.1 ≤ w ∧
        ∀ a, IsChargeBound (next a) (charge tariff) (n - 1, w - tariff q.1) := by
  simp only [isChargeBound_iff_isRollBound_orderedSub, zero_le, tsub_zero, true_and]
  exact Iff.trans (and_congr_left' Prod.mk_le_mk) and_assoc

/-- A query followed at each reply by a program within a budget is within one query more and
the tariff of the query's label more. -/
theorem isChargeBound_query_bind {q : (l : Label) × Handle l × Position l}
    {next : Reply q.1 → OracleComp (Queries Label Handle Position Reply) α}
    (h : ∀ a, IsChargeBound (next a) (charge tariff) (n, w)) :
    IsChargeBound (liftM ((Queries Label Handle Position Reply).query q) >>= next)
      (charge tariff) (n + 1, w + tariff q.1) :=
  (isChargeBound_query_bind_iff q next).2 ⟨Nat.succ_pos _, Nat.le_add_left _ _, by simpa using h⟩

end

end Demonstrandum.Opening
