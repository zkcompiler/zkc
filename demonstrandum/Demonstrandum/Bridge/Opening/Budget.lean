module

public import Demonstrandum.Semantics.Spends
public import Demonstrandum.Theory.Opening.Budgets
public import Demonstrandum.Bridge.Program.Reading

/-!
# A price that charges the tariff of the decision

A price charges a tariff (`Charges`) where performing a query costs at least one of a counted
thing, for the occurrence, and at least the tariff at the query's label of another, for the work;
the two counted things may be the same. **Code within a budget at such a price fits the tariff in
the decision it asks** (`fits_of_within`): the decision of the process asks at most as many
queries as the budget gives of the first counted thing, and costs at most at the tariff what the
budget gives of the second.

SKELETON: real.
-/

@[expose] public section

namespace Demonstrandum.Opening

open Quod.Datum OracleSpec OracleComp

variable {v : Vocabulary} {I : Interpretation v}

/-- **A price charges one occurrence and the tariff at a query's label**: performing an
operation that is a query at a label costs at least one of `occurrences` and at least the tariff
at the label of `work`. The two counted things may be the same. -/
def Charges (I : Interpretation v) (tariff : OracleLabel → Nat) (price : Performing)
    (occurrences work : Counted) : Prop :=
  ∀ (op : Operation I) (q : OracleQuery I), op.query? = some q →
    1 ≤ price op.declaration.key op.naturals occurrences ∧
    tariff q.1 ≤ price op.declaration.key op.naturals work

/-- **Code within a budget fits the tariff in the decision it asks**: where the price charges the
tariff, a process within a budget at the price has a decision (`decidingOf`) that fits the tariff
at the budget of `occurrences` as the count and that of `work` as the work. -/
theorem fits_of_within {tariff : OracleLabel → Nat} {price : Performing}
    {occurrences work : Counted} (charges : Charges I tariff price occurrences work)
    {α : Type} {process : Process I α} {budget : Cost}
    (limited : Within I price process budget) :
    Opening.Fits tariff (decidingOf I process).run (budget occurrences) (budget work) := by
  induction process using OracleComp.inductionOn generalizing budget with
  | pure _ => trivial
  | query_bind node next ih =>
    cases node with
    | inr => trivial
    | inl op =>
      obtain ⟨left, paid, rest⟩ := (within_operation_bind price op next budget).mp limited
      change Opening.Fits tariff (decidingAt I op (fun x => decidingOf I (next x))).run _ _
      unfold decidingAt
      cases asked : op.query? with
      | none => trivial
      | some q =>
        have cost := charges op q asked
        have reads := paid occurrences
        have checks := paid work
        simp only [OptionT.run_bind, Option.elimM, OptionT.run_lift, bind_assoc, pure_bind,
          Option.elim_some]
        refine Opening.Fits.mono
          (Opening.Fits.after (n := left occurrences) (w := left work) ?_) ?_ ?_
        · intro answer
          split
          · exact ih _ (rest _)
          · trivial
        · omega
        · omega

end Demonstrandum.Opening

end
