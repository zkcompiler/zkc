module

public import Demonstrandum.Theory.Opening.Core

/-!
# The laws of a weighted query budget

The budget of a program over queries (`Fits`, of `Core`) is monotone and adds over programs in
sequence. A program that fits a count and a work fits every larger count and work (`Fits.mono`).
A program that fits one budget, followed at each of its results by a program that fits another,
fits the sum of the two (`Fits.bind`), so a decision made of parts in sequence is bounded by the
sum of their budgets. A query followed at each reply by a program that fits a budget fits one
query more and the tariff of the query's label more (`Fits.after`).

SKELETON: real.
-/

namespace Demonstrandum.Opening

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι}
  {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output : Type}

variable {Handle : Label → Type} {α β : Type} {tariff : Label → Nat}
  {program : OracleComp (Queries Label Handle Position Reply) α}
  {rest : α → OracleComp (Queries Label Handle Position Reply) β}
  {n w m v : Nat}

/-- A program that fits a count and a work fits every larger count and work. -/
theorem Fits.mono (first : Fits tariff program n w) (count : n ≤ m) (work : w ≤ v) :
    Fits tariff program m v := by
  induction program using OracleComp.inductionOn generalizing n w m v with
  | pure value => trivial
  | query_bind q next ih =>
    change 0 < n ∧ tariff q.1 ≤ w ∧ ∀ a, Fits tariff (next a) (n - 1) (w - tariff q.1) at first
    exact ⟨first.1.trans_le count, first.2.1.trans work,
      fun a => ih a (first.2.2 a) (Nat.sub_le_sub_right count _) (Nat.sub_le_sub_right work _)⟩

/-- A program that fits one budget, followed at each of its results by a program that fits
another, fits the sum of the two budgets. -/
theorem Fits.bind (first : Fits tariff program n w)
    (second : ∀ x, Fits tariff (rest x) m v) :
    Fits tariff (program >>= rest) (n + m) (w + v) := by
  induction program using OracleComp.inductionOn generalizing n w with
  | pure value =>
    rw [pure_bind]
    exact (second value).mono (Nat.le_add_left _ _) (Nat.le_add_left _ _)
  | query_bind q next ih =>
    change 0 < n ∧ tariff q.1 ≤ w ∧ ∀ a, Fits tariff (next a) (n - 1) (w - tariff q.1) at first
    rw [bind_assoc]
    change 0 < n + m ∧ tariff q.1 ≤ w + v ∧ ∀ a,
      Fits tariff (next a >>= rest) (n + m - 1) (w + v - tariff q.1)
    refine ⟨by omega, by omega, fun a => ?_⟩
    exact (ih a (first.2.2 a)).mono (by omega) (by omega)

/-- A query followed at each reply by a program that fits a budget fits one query more and the
tariff of the query's label more. -/
theorem Fits.after {q : (l : Label) × Handle l × Position l}
    {next : Reply q.1 → OracleComp (Queries Label Handle Position Reply) α}
    (h : ∀ a, Fits tariff (next a) n w) :
    Fits tariff (liftM ((Queries Label Handle Position Reply).query q) >>= next)
      (n + 1) (w + tariff q.1) := by
  change 0 < n + 1 ∧ tariff q.1 ≤ w + tariff q.1 ∧ ∀ a,
    Fits tariff (next a) (n + 1 - 1) (w + tariff q.1 - tariff q.1)
  exact ⟨by omega, by omega, by simpa using h⟩

end

end Demonstrandum.Opening
