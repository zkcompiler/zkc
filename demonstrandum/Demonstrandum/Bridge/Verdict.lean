module

public import Demonstrandum.Semantics.Spec.Exits
public import Demonstrandum.Probability
public import Demonstrandum.Statement.Games
public import Demonstrandum.Theory.Route
import Demonstrandum.Theory.Route.Carried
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

The same comparison on one run relates the two readings of a game of a false claim. The game
of soundness is won by an acceptance; the game in which the verifier does not reject a false
claim (`Model.unrejected`) by an acceptance, a stop or a fault. An acceptance is no
rejection, so every player wins the first at most as often as the second, and every bound of
the second is a bound of the first. Where the verifier is total at the model, every outcome
of its runs is a verdict, the two readings agree on every outcome that a run can have, and
the two games have the same advantage for every player.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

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

/-! ## The two readings of the game of a false claim -/

public section

/-- An acceptance is no rejection. -/
theorem notRejected_of_accepts {α : Type} {outcome : Except Ending α}
    (accepted : accepts outcome = true) : notRejected outcome = true := by
  cases outcome with
  | ok => rfl
  | error ending => cases ending <;> simp [accepts, verdict] at accepted

/-- An outcome that is a verdict is an acceptance exactly where it is no rejection. -/
theorem accepts_eq_notRejected {α : Type} {outcome : Except Ending α}
    (decided : verdict outcome ≠ none) : accepts outcome = notRejected outcome := by
  cases outcome with
  | ok => rfl
  | error ending => cases ending <;> first | rfl | exact (decided rfl).elim

/-- A referee that reads one run is won with the chance of its reading on the outcomes of the
run. -/
private theorem prEvent_read {σ α : Type} (runs : StateT σ ProbComp α) (read : α → Bool)
    (state : σ) :
    Pr{let won ← (do let ended ← runs; pure (read ended) : StateT σ ProbComp Bool).run' state}[
        won = true] =
      Pr{let ended ← runs.run state}[read ended.1 = true] := by
  simp [StateT.run'_eq]

variable {vocabulary : Vocabulary} (model : Model vocabulary) {verify relation : Resolved}
  {naturals : List Nat} {claim proof witness : GroundTy}

/-- The games of a false claim at two readings have the same players, which give a tag, a
claim and a proof, and count the same queries: a player is within a budget at the one exactly
where it is within the budget at the other. -/
theorem Model.falseClaim_within
    {first second : Except Ending (Val model.interpretation.carrier) → Bool} {budget : Budget}
    {player : Unit → OracleComp (restrict model.interpretation (within model.asked))
      (ElAll model.interpretation.carrier [.bytes, claim, proof])} :
    (model.falseClaim first verify relation naturals claim proof witness).within budget player ↔
      (model.falseClaim second verify relation naturals claim proof witness).within budget
        player :=
  Iff.rfl

/-- A game of a false claim at a reading that holds, on every outcome that a run of the
verifier can have, wherever another reading holds, is won at most as often as the game at the
other reading, by every player. -/
theorem Model.falseClaim_advantage_le
    {first second : Except Ending (Val model.interpretation.carrier) → Bool}
    (implies : ∀ (given : ElAll model.interpretation.carrier [.bytes, claim, proof])
      (state : model.world.State),
      ∀ ended ∈ support ((model.runs verify naturals
          (encodeAll model.interpretation.carrier _ given)).run state),
        first ended.1 = true → second ended.1 = true)
    (player : Unit → OracleComp (restrict model.interpretation (within model.asked))
      (ElAll model.interpretation.carrier [.bytes, claim, proof])) :
    (model.falseClaim first verify relation naturals claim proof witness).advantage player ≤
      (model.falseClaim second verify relation naturals claim proof witness).advantage
        player := by
  refine le_of_eq_of_le (Game.search_advantage _ _ _ _ _ player)
    (le_of_le_of_eq ?_ (Game.search_advantage _ _ _ _ _ player).symm)
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun played _ => ?_
  erw [prEvent_read, prEvent_read]
  refine prEvent_mono_of_support _ _ _ fun ended possible won => ?_
  obtain ⟨read, false⟩ := Bool.and_eq_true_iff.mp won
  exact Bool.and_eq_true_iff.mpr ⟨implies played.1 played.2 ended possible read, false⟩

/-- Games of a false claim at two readings that agree on every outcome that a run of the
verifier can have are won as often by every player. -/
theorem Model.falseClaim_advantage_eq
    {first second : Except Ending (Val model.interpretation.carrier) → Bool}
    (agree : ∀ (given : ElAll model.interpretation.carrier [.bytes, claim, proof])
      (state : model.world.State),
      ∀ ended ∈ support ((model.runs verify naturals
          (encodeAll model.interpretation.carrier _ given)).run state),
        first ended.1 = second ended.1)
    (player : Unit → OracleComp (restrict model.interpretation (within model.asked))
      (ElAll model.interpretation.carrier [.bytes, claim, proof])) :
    (model.falseClaim first verify relation naturals claim proof witness).advantage player =
      (model.falseClaim second verify relation naturals claim proof witness).advantage
        player :=
  le_antisymm
    (model.falseClaim_advantage_le (first := first) (second := second)
      (fun given state ended possible read => (agree given state ended possible).symm.trans read)
      player)
    (model.falseClaim_advantage_le (first := second) (second := first)
      (fun given state ended possible read => (agree given state ended possible).trans read)
      player)

/-- Every player wins the game of soundness at most as often as the game in which the verifier
does not reject a false claim: an acceptance is no rejection. -/
theorem Model.sound_le_unrejected
    (player : (model.sound verify relation naturals claim proof witness).Player) :
    (model.sound verify relation naturals claim proof witness).advantage player ≤
      (model.unrejected verify relation naturals claim proof witness).advantage player :=
  model.falseClaim_advantage_le (first := accepts) (second := notRejected)
    (fun _ _ _ _ accepted => notRejected_of_accepts accepted) player

/-- Every bound of the game in which the verifier does not reject a false claim is a bound of
the game of soundness. -/
theorem Model.sound_bounded_of_unrejected {error : Budget → ENNReal}
    (bounded : (model.unrejected verify relation naturals claim proof witness).bounded error) :
    (model.sound verify relation naturals claim proof witness).bounded error :=
  fun budget (player : Unit → OracleComp (restrict model.interpretation (within model.asked))
      (ElAll model.interpretation.carrier [.bytes, claim, proof])) held =>
    (model.sound_le_unrejected player).trans
      (bounded budget player ((model.falseClaim_within (first := accepts)
        (second := notRejected)).mp held))

/-- At a verifier that is total at the model, the game of soundness and the game in which the
verifier does not reject a false claim have the same advantage for every player. -/
theorem Model.sound_eq_unrejected_of_total (total : model.total verify naturals claim proof)
    (player : (model.sound verify relation naturals claim proof witness).Player) :
    (model.sound verify relation naturals claim proof witness).advantage player =
      (model.unrejected verify relation naturals claim proof witness).advantage player :=
  model.falseClaim_advantage_eq (first := accepts) (second := notRejected)
    (fun given state ended possible => accepts_eq_notRejected (total given state ended possible))
    player

/-- At a verifier that is total at the model, every bound of the game of soundness is a bound
of the game in which the verifier does not reject a false claim. -/
theorem Model.unrejected_bounded_of_total (total : model.total verify naturals claim proof)
    {error : Budget → ENNReal}
    (bounded : (model.sound verify relation naturals claim proof witness).bounded error) :
    (model.unrejected verify relation naturals claim proof witness).bounded error :=
  fun budget (player : Unit → OracleComp (restrict model.interpretation (within model.asked))
      (ElAll model.interpretation.carrier [.bytes, claim, proof])) held =>
    (model.sound_eq_unrejected_of_total total player).symm.trans_le
      (bounded budget player ((model.falseClaim_within (first := notRejected)
        (second := accepts)).mp held))

end

end Demonstrandum
