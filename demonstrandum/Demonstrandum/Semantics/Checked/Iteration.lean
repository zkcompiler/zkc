module

public import Demonstrandum.Semantics.Spec.Eval

/-!
# Postconditions for dependent loops and bounded searches

Safety and the origin of handles make different assumptions about replies.
Both judgments compose through pure computations and bind. Factor the induction
over the dependent array of earlier results and the loop state through those laws.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {v : Vocabulary} {I : Interpretation v} {α β : Type}

/-- The two laws used to propagate a postcondition through iterations. -/
structure ProcessRule (I : Interpretation v) where
  holds : {α : Type} → (α → Prop) → Process I α → Prop
  pure : ∀ {α : Type} {p : α → Prop} {x}, p x → holds p (Pure.pure x)
  bind : ∀ {α β : Type} {p : α → Prop} {q : β → Prop} {m : Process I α}
    {f : α → Process I β}, holds p m → (∀ x, p x → holds q (f x)) → holds q (m >>= f)

namespace ProcessRule
variable (rule : ProcessRule I)

theorem map {p : α → Prop} {q : β → Prop} {m : Process I α} {f : α → β}
    (old : rule.holds p m) (next : ∀ x, p x → q (f x)) : rule.holds q (f <$> m) := by
  rw [map_eq_bind_pure_comp]
  exact rule.bind old (fun x h => rule.pure (next x h))

private theorem good_of_cast {length : Nat} {β : Fin length → Type}
    (goodItem : (position : Fin length) → β position → Prop)
    (pair : (position : Fin length) × β position) (position : Fin length)
    (same : pair.1 = position) (holds : goodItem pair.1 pair.2) :
    goodItem position (same ▸ pair.2) := by
  subst same
  exact holds

theorem collectFrom_run {σ : Type} {length : Nat}
    {β : Fin length → Type} (each : (position : Fin length) → StateT σ (Process I) (β position))
    (goodState : Nat → σ → Prop) (goodItem : (position : Fin length) → β position → Prop)
    (eachStep : ∀ position state, goodState position.val state →
      rule.holds (fun result => goodItem position result.1 ∧ goodState (position.val + 1)
        result.2) ((each position).run state)) :
    (remaining : Nat) → (collected : Array ((position : Fin length) × β position)) →
    (within : remaining ≤ length) → (size : collected.size = length - remaining) →
    (inOrder : ∀ (index : Nat) (below : index < collected.size),
      (collected[index]'below).1.val = index) →
    (held : ∀ (index : Nat) (below : index < collected.size),
      goodItem (collected[index]'below).1 (collected[index]'below).2) →
    (state : σ) → goodState (length - remaining) state →
    rule.holds
      (fun result => (∀ position, goodItem position (result.1 position)) ∧
        goodState length result.2)
      ((collectFrom each collected remaining within size inOrder).run state)
  | 0, collected, within, size, inOrder, held, state, start => by
    simp only [collectFrom, StateT.run_pure]
    refine rule.pure ⟨fun position => good_of_cast goodItem _ position _ ?_, start⟩
    exact held position.val (by omega)
  | remaining + 1, collected, within, size, inOrder, held, state, start => by
    simp only [collectFrom, StateT.run_bind]
    refine rule.bind (eachStep ⟨length - (remaining + 1), by omega⟩ state start)
      fun result isGood => ?_
    refine collectFrom_run each goodState goodItem eachStep remaining _ _ _ _
      (fun index below => ?_) result.2
      (by rw [show length - remaining = length - (remaining + 1) + 1 by omega]; exact isGood.2)
    have equal : ∀ pair : (position : Fin length) × β position, goodItem pair.1 pair.2 →
        ∀ other, other = pair → goodItem other.1 other.2 := by
      rintro pair holds _ rfl
      exact holds
    by_cases old : index < collected.size
    · exact equal _ (held index old) _ (Array.getElem_push_lt old)
    · have last : index = collected.size := by simp at below; omega
      subst last
      exact equal _ isGood.1 _ Array.getElem_push_eq

theorem rounds_hold {σ : Type} (bound : Nat)
    {ι : Fin bound → Type} (body : (round : Fin bound) → σ → Process I (σ × ι round))
    (goodState : Nat → σ → Prop) (goodItem : (round : Fin bound) → ι round → Prop)
    (each : ∀ round state, goodState round.val state →
      rule.holds (fun result => goodState (round.val + 1) result.1 ∧ goodItem round result.2)
        (body round state))
    (initial : σ) (start : goodState 0 initial) :
    rule.holds
      (fun result => goodState bound result.1 ∧ ∀ round, goodItem round (result.2 round))
      (rounds bound body initial) := by
  unfold rounds collect
  refine rule.map (collectFrom_run rule _ goodState goodItem (fun round state isGood => ?_)
    bound _ _ _ _ (fun index below => by simp at below) initial (by simpa using start))
    fun result isGood => ⟨isGood.2, isGood.1⟩
  simp only [StateT.run_mk]
  exact rule.map (each round state isGood) fun result isGood => ⟨isGood.2, isGood.1⟩

theorem searchFrom_hold {σ ρ : Type} (bound : Nat)
    (body : Nat → σ → Process I (σ ⊕ ρ)) (goodState : Nat → σ → Prop) (goodResult : ρ → Prop)
    (each : ∀ round state, round < bound → goodState round state →
      rule.holds (Sum.elim (goodState (round + 1)) goodResult) (body round state)) :
    (remaining round : Nat) → round + remaining = bound → (state : σ) →
    goodState round state →
    rule.holds (Sum.elim (goodState bound) goodResult) (searchFrom body remaining round state)
  | 0, round, total, state, start => by
    simp only [searchFrom]
    subst total
    exact rule.pure start
  | remaining + 1, round, total, state, start => by
    simp only [searchFrom]
    refine rule.bind (each round state (by omega) start) fun next isGood => ?_
    cases next with
    | inl next =>
      exact searchFrom_hold bound body goodState goodResult each remaining (round + 1)
        (by omega) next isGood
    | inr result => exact rule.pure isGood

theorem search_hold {σ ρ : Type} (bound : Nat)
    (body : Nat → σ → Process I (σ ⊕ ρ)) (goodState : Nat → σ → Prop) (goodResult : ρ → Prop)
    (each : ∀ round state, round < bound → goodState round state →
      rule.holds (Sum.elim (goodState (round + 1)) goodResult) (body round state))
    (initial : σ) (start : goodState 0 initial) :
    rule.holds (Sum.elim (goodState bound) goodResult) (search bound body initial) :=
  searchFrom_hold rule bound body goodState goodResult each bound 0 (Nat.zero_add bound) initial
    start

end ProcessRule

end

end Demonstrandum
