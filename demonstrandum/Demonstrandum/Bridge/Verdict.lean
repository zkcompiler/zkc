module

public import Demonstrandum.Semantics.Spec.Exits
public import Demonstrandum.Probability
import VCVio.EvalDist.ProbabilityBounds

/-!
# Comparing verdicts on coupled runs

A proof may compare a deployment with a reference that groups the roles differently.
Preserving acceptance need not preserve a win by non-rejection. A stop or a fault in
the deployment can replace a rejection in the reference.

Here the coupling is given. The two sides may return different types and use different
additional conditions for winning, such as the absence of a witness. An application must
still construct the players and the coupling, justify the marginals and account for the
resources available to each player.
-/

namespace Demonstrandum

open OracleComp

public section

variable {α β Ω : Type}

/-- The exact obstruction to carrying non-rejection from one outcome to the other,
given preservation of acceptance in that direction. -/
theorem notRejected_difference (actual : Except Ending α) (reference : Except Ending β)
    (preserves : accepts actual = true → accepts reference = true) :
    (notRejected actual = true ∧ ¬ notRejected reference = true) ↔
      verdict actual = none ∧ verdict reference = some false := by
  unfold accepts at preserves
  unfold notRejected
  revert preserves
  cases verdict actual with
  | none =>
    cases verdict reference with
    | none => decide
    | some b => cases b <;> decide
  | some a =>
    cases verdict reference with
    | none => cases a <;> decide
    | some b => cases a <;> cases b <;> decide

variable (runs : ProbComp Ω) (eligible corresponding : Ω → Prop)
  (actual : Ω → Except Ending α) (reference : Ω → Except Ending β)
  (conditions : ∀ w ∈ support runs, eligible w → corresponding w)
  (preserves : ∀ w ∈ support runs, eligible w →
    accepts (actual w) = true → accepts (reference w) = true)

include conditions preserves

/-- Only trials with a missing verdict against a rejection need be charged. -/
theorem pr_notRejected_le_add :
    Pr{let w ← runs}[eligible w ∧ notRejected (actual w) = true] ≤
      Pr{let w ← runs}[corresponding w ∧ notRejected (reference w) = true] +
        Pr{let w ← runs}[eligible w ∧ verdict (actual w) = none ∧
          verdict (reference w) = some false] := by
  refine (prEvent_le_prEvent_add_prEvent_and_not runs _ _).trans
    (add_le_add le_rfl (prEvent_mono_of_support _ _ _ ?_))
  rintro w possible ⟨⟨relevant, win⟩, lose⟩
  exact ⟨relevant, (notRejected_difference _ _ (preserves w possible relevant)).mp
    ⟨win, fun other => lose ⟨conditions w possible relevant, other⟩⟩⟩

/-- For lossless transfer the deployment need only decide on trials where the reference
rejects. In particular, matching stops on the two sides require no totality proof. -/
theorem pr_notRejected_le_of_no_gap
    (decided : ∀ w ∈ support runs, eligible w →
      verdict (reference w) = some false → verdict (actual w) ≠ none) :
    Pr{let w ← runs}[eligible w ∧ notRejected (actual w) = true] ≤
      Pr{let w ← runs}[corresponding w ∧ notRejected (reference w) = true] := by
  apply prEvent_mono_of_support
  rintro w possible ⟨relevant, win⟩
  refine ⟨conditions w possible relevant, ?_⟩
  by_contra lose
  obtain ⟨missing, rejected⟩ :=
    (notRejected_difference _ _ (preserves w possible relevant)).mp ⟨win, lose⟩
  exact decided w possible relevant rejected missing

/-- A verdict in the deployment on the relevant trials suffices for lossless transfer. -/
theorem pr_notRejected_le_of_verdict
    (decided : ∀ w ∈ support runs, eligible w → verdict (actual w) ≠ none) :
    Pr{let w ← runs}[eligible w ∧ notRejected (actual w) = true] ≤
      Pr{let w ← runs}[corresponding w ∧ notRejected (reference w) = true] :=
  pr_notRejected_le_of_no_gap runs eligible corresponding actual reference conditions preserves
    fun w possible relevant _ => decided w possible relevant

end

end Demonstrandum
