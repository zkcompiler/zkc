module

public import Demonstrandum.Bridge.Program.Positions
public import Quod.Description.Linked
import Demonstrandum.Semantics.Checked.Description

/-!
# Public decisions taken from a single resolved description

The selected decision stays within the query interface on *every* path.
This gives a comparison of returned values even for arbitrary inputs.

For the stronger comparison use a transcript actually returned by the selected
hearer. It supplies handles from this hearing. The earlier
table may be nonempty. No claim of payload authenticity is needed here.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp Provenance

public section

variable {v : Vocabulary} {I : Interpretation v} {root : ResolvedDescription}
  {verifier judge : Resolved} {keys : List OperationKey}

theorem selectedDecision_keys (publicCoin : root.source.publicCoin = true)
    (chosen : root.program? v .decide = some judge) :
    ∀ key ∈ judge.signature.interface.keys, InterfaceBound.queries.admits key = true := by
  obtain ⟨built, checked⟩ := ResolvedDescription.program_origin chosen
  exact publicDecision_keys checked publicCoin built

namespace Execution

variable {permitted : List OperationKey} {α : Type} {op : Operation I} {req : OracleQuery I}
  (base : World I keys)

private theorem unchanged (t : List (Sent I)) (asked : op.query? = some req) :
    (finish t (step op t)).2 = t := by
  obtain ⟨_, key⟩ := op.key_of_query asked
  rw [step, Sent.step, key, asked]
  simp only [Option.bind_some]
  cases Sent.answer I t req with
  | none => rfl
  | some value =>
    change (finish t (do let answer ← decode I.carrier op.reply value; pure (answer, t))).2 = t
    cases decode I.carrier op.reply value <;> rfl

theorem handle_read (st : State base) (asked : op.query? = some req) :
    ((handle base op).run).run st = pure (read st.sent op, st) := by
  have within := Operation.within_store asked
  simp [handle, within, read, asked, unchanged st.sent asked]
  rfl

/-- Restriction to queries is deterministic and preserves both states, even on a fault. -/
theorem run_queries (st : State base) (p : Process I α)
    (allowed : ∀ k ∈ permitted, InterfaceBound.queries.admits k = true)
    (only : Effects.Only permitted p) :
    (run base p).run st = pure (decideAt st.sent p, st) := by
  induction p using OracleComp.inductionOn with
  | pure => rfl
  | query_bind q rest ih =>
    cases q with
    | inr e => exact run_exit_bind base e rest st
    | inl op =>
      obtain ⟨_, key⟩ := queryKey (allowed _ only.1)
      obtain ⟨_, num, index, e⟩ := op.query_shape key
      have asked := op.query_of_arguments key num index e
      change (run base (perform op >>= rest)).run st =
        pure ((read st.sent op).bind (fun r => decideAt st.sent (rest r)), st)
      erw [run_perform_bind base op rest st, handle_read base st asked, pure_bind]
      dsimp only
      cases read st.sent op with
      | error => rfl
      | ok r => exact ih r (only.2 r)

theorem run_selected (st : State base) {root : ResolvedDescription} {judge : Resolved}
    (coin : root.source.publicCoin = true)
    (picked : root.program? v .decide = some judge)
    (sizes : List Nat) (args : List (Val I.carrier)) :
    (run base (meaning I judge sizes args)).run st =
      pure (decideAt st.sent (meaning I judge sizes args), st) :=
  run_queries base st _ (selectedDecision_keys coin picked)
    (Effects.of_checked I false judge (ResolvedDescription.program_origin picked).2 sizes args)

/-- Success certifies its own reads. No access premise is required. -/
theorem accepts_value_iff {S : OracleLabel → Type} {Claim View : Type}
    (live : Claim → Process I View) (check : Claim → View → Process I α)
    (claim : Claim) (view : View) (x : α)
    (t : Handles OracleLabel (Salted S (PayloadOf I))) (initial : base.State)
    (allowed : ∀ k ∈ permitted, InterfaceBound.queries.admits k = true)
    (only : Effects.Only permitted (check claim view)) :
    (idealInteraction I S live check).accepts claim (view, t) x ↔
      (.ok x, ⟨Sent.ofHandles t, initial⟩) ∈ support
        ((run base (check claim view)).run ⟨Sent.ofHandles t, initial⟩) := by
  rw [run_queries base _ _ allowed only, idealInteraction_accepts_value_iff, support_pure]
  simp [eq_comm]

end Execution

/-- All observations, including the absence of a verdict. The access proof
may concern just a prefix if more messages arrived after the hearing. -/
theorem ReadsFrom.accepts_iff {S : OracleLabel → Type} {Claim View α : Type}
    {sent : List (Sent I)} (base : World I keys) (initial : base.State)
    (live : Claim → Process I View) (check : Claim → View → Process I α)
    (claim : Claim) (view : View) (output : α)
    (access : ReadsFrom sent (check claim view))
    (table : Handles OracleLabel (Salted S (PayloadOf I)))
    (included : sent.IsPrefix (Sent.ofHandles table)) :
    (Demonstrandum.idealInteraction I S live check).accepts claim (view, table) output ↔
      ∃ result, (result, ⟨Sent.ofHandles table, initial⟩) ∈ support
        ((Execution.run base (check claim view)).run ⟨Sent.ofHandles table, initial⟩) ∧
        decisionResult result = some output := by
  rw [access.idealInteraction live check claim view table included output]
  obtain ⟨later, appended⟩ := included
  rw [← appended, access.run base initial later, support_pure]
  simp

/-- Every query made on the returned transcript uses a matching handle
issued at or after the end of the prefix. This includes adaptive queries. The
description is checked, so its hearer and its decision make no handle
(`Provenance.program_makesNoHandle`). -/
theorem selectedDecision_issued [DecidableEq (CoinTypeOf v)] {S : OracleLabel → Type}
    {start : Start} {sizes : List Nat}
    {claim : El I.carrier start.claim} {wire : Val I.carrier}
    {before after : Handles OracleLabel (Salted S (PayloadOf I))}
    {path : Path (Heard (Val I.carrier) OracleLabel (Salted S (PayloadOf I)))
      (CoinTypeOf v) (CoinOf I)}
    (described : root.checked v = true)
    (heard : root.hearer? v = some verifier)
    (picked : root.program? v .decide = some judge)
    (publicCoin : root.source.publicCoin = true)
    (hit : (Hearing.positioned before ((interactionOf I start
      (meaning I verifier) (meaning I judge) sizes).hearing claim)).advance path =
        some (.done (wire, after))) :
    let p := meaning I judge sizes [encode I.carrier start.claim claim, wire]
    Access (Issued before.length after) p ∧ ReadsFrom (Sent.ofHandles after) p := by
  have checked := (ResolvedDescription.hearer_spec heard).2.choose_spec.2.2
  have known := (recorded checked (hearer_makesNoHandle described heard) hit).2
  have first := data (Issued before.length after) start.data claim
  have legal := (ResolvedDescription.program_origin picked).2
  have only := Effects.of_checked I false judge legal sizes [encode I.carrier start.claim claim, wire]
  have names := Provenance.of_checked (P := Issued before.length after) I false judge legal
    (program_makesNoHandle described picked) sizes
    [encode I.carrier start.claim claim, wire] ⟨first, known, trivial⟩
  have accesses := permits (selectedDecision_keys publicCoin picked) only names
  exact ⟨accesses, stored accesses⟩

end

end Demonstrandum
