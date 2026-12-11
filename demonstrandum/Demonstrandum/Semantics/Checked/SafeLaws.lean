module

public import Demonstrandum.Semantics.Checked.Safe

/-!
# A safe process, through what the interpreter builds a process with

A process is safe (`Safe`) where no path of it ends with a fault, its operations are allowed
and its values are good. The interpreter builds a process by a value, an end, an operation,
a sequence of two, the rounds of a loop and of a search, and a run under a handler. Each
keeps safety.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

/-! ## A process, by its first node -/

/-- A value is safe where it is good. -/
theorem safe_pure_iff {α : Type} {allowed : Operation I → Prop} {good : α → Prop} {value : α} :
    Safe I allowed good (pure value : Process I α) ↔ good value := Iff.rfl

/-- A process that performs an operation first is safe where the operation is allowed and what
follows is safe at every reply. -/
theorem safe_operation_bind_iff {α : Type} {allowed : Operation I → Prop} {good : α → Prop}
    (operation : Operation I) (rest : (signature I).Range (.inl operation) → Process I α) :
    Safe I allowed good (liftM ((signature I).query (.inl operation)) >>= rest) ↔
      allowed operation ∧ ∀ reply, Safe I allowed good (rest reply) := Iff.rfl

/-- A process that ends first is safe where the end is no fault. -/
theorem safe_end_bind_iff {α : Type} {allowed : Operation I → Prop} {good : α → Prop}
    (which : Ending) (rest : (signature I).Range (.inr which) → Process I α) :
    Safe I allowed good (liftM ((signature I).query (.inr which)) >>= rest) ↔ which ≠ .fault :=
  Iff.rfl

/-! ## Through what the interpreter builds a process with -/

/-- A good value is safe. -/
theorem safe_pure {α : Type} {allowed : Operation I → Prop} {good : α → Prop} {value : α}
    (isGood : good value) : Safe I allowed good (pure value : Process I α) := isGood

/-- An end that is no fault is safe. -/
theorem safe_exit {α : Type} {allowed : Operation I → Prop} {good : α → Prop} {which : Ending}
    (noFault : which ≠ .fault) : Safe I allowed good (exit which : Process I α) := noFault

/-- An allowed operation, performed, is safe where every reply is good. -/
theorem safe_perform {allowed : Operation I → Prop} (operation : Operation I)
    {good : (signature I).Range (.inl operation) → Prop} (isAllowed : allowed operation)
    (isGood : ∀ reply, good reply) : Safe I allowed good (perform operation) :=
  ⟨isAllowed, isGood⟩

/-- A safe process followed by what is safe at each of its good values is safe. -/
theorem safe_bind {α β : Type} {allowed : Operation I → Prop} {mid : α → Prop} {good : β → Prop}
    {process : Process I α} {rest : α → Process I β}
    (first : Safe I allowed mid process)
    (next : ∀ value, mid value → Safe I allowed good (rest value)) :
    Safe I allowed good (process >>= rest) := by
  induction process using OracleComp.inductionOn with
  | pure value => simpa only [pure_bind] using next value first
  | query_bind node continuation after =>
    rw [bind_assoc]
    cases node with
    | inl operation => exact ⟨first.1, fun reply => after reply (first.2 reply)⟩
    | inr which => exact first

/-- A safe process with a change of its values is safe where the change of a good value is
good. -/
theorem safe_map {α β : Type} {allowed : Operation I → Prop} {mid : α → Prop} {good : β → Prop}
    {process : Process I α} {change : α → β}
    (first : Safe I allowed mid process) (next : ∀ value, mid value → good (change value)) :
    Safe I allowed good (change <$> process) := by
  rw [map_eq_bind_pure_comp]
  exact safe_bind I first fun value isMid => safe_pure I (next value isMid)

/-- A safe process is safe within a wider allowance and at a weaker condition on values. -/
theorem safe_mono {α : Type} {allowed wider : Operation I → Prop} {good better : α → Prop}
    {process : Process I α} (safe : Safe I allowed good process)
    (more : ∀ operation, allowed operation → wider operation)
    (weaker : ∀ value, good value → better value) : Safe I wider better process := by
  induction process using OracleComp.inductionOn with
  | pure value => exact weaker value safe
  | query_bind node continuation after =>
    cases node with
    | inl operation =>
      exact ⟨more operation safe.1, fun reply => after reply (safe.2 reply)⟩
    | inr which => exact safe

/-- A handler that answers some keys within some operations answers, within a wider
allowance, the keys of any list that holds the same ones. -/
theorem Answers.mono {allowed wider : Operation I → Prop} {provides same : List OperationKey}
    {goodState : Val I.carrier → Prop}
    {handler : QueryImpl.Stateful (signature I) (operations I) (Val I.carrier)}
    (answers : Answers I allowed provides goodState handler)
    (more : ∀ operation, allowed operation → wider operation)
    (keys : ∀ key, key ∈ same ↔ key ∈ provides) :
    Answers I wider same goodState handler := fun operation =>
  ⟨fun member state good =>
    safe_mono I ((answers operation).1 ((keys _).mp member) state good) more fun _ held => held,
   fun absent => (answers operation).2 fun member => absent ((keys _).mpr member)⟩

/-- A value or an end is safe where the end is no fault and the value is good. -/
theorem safe_orEnd {α : Type} {allowed : Operation I → Prop} {good : α → Prop}
    {outcome : Except Ending α}
    (noFault : ∀ which, outcome = .error which → which ≠ .fault)
    (isGood : ∀ value, outcome = .ok value → good value) :
    Safe I allowed good (orEnd outcome : Process I α) := by
  cases outcome with
  | error which => exact safe_exit I (noFault which rfl)
  | ok value => exact safe_pure I (isGood value rfl)

/-! ## The rounds of a loop -/

/-- An item of a position that is known by a pair whose position is that one is good where the
pair's is. -/
private theorem good_of_cast {length : Nat} {β : Fin length → Type}
    (goodItem : (position : Fin length) → β position → Prop)
    (pair : (position : Fin length) × β position) (position : Fin length)
    (same : pair.1 = position) (holds : goodItem pair.1 pair.2) :
    goodItem position (same ▸ pair.2) := by
  subst same
  exact holds

/-- The positions of `collect` from `length - remaining` on, run from a state, are safe where
each position's computation is, from a state good at the position to one good at the next with
a good item, and the items already collected are good. -/
theorem safe_collectFrom_run {σ : Type} {allowed : Operation I → Prop} {length : Nat}
    {β : Fin length → Type} (each : (position : Fin length) → StateT σ (Process I) (β position))
    (goodState : Nat → σ → Prop) (goodItem : (position : Fin length) → β position → Prop)
    (eachSafe : ∀ position state, goodState position.val state →
      Safe I allowed (fun result => goodItem position result.1 ∧ goodState (position.val + 1)
        result.2) ((each position).run state)) :
    (remaining : Nat) → (collected : Array ((position : Fin length) × β position)) →
    (within : remaining ≤ length) → (size : collected.size = length - remaining) →
    (inOrder : ∀ (index : Nat) (below : index < collected.size),
      (collected[index]'below).1.val = index) →
    (held : ∀ (index : Nat) (below : index < collected.size),
      goodItem (collected[index]'below).1 (collected[index]'below).2) →
    (state : σ) → goodState (length - remaining) state →
    Safe I allowed
      (fun result => (∀ position, goodItem position (result.1 position)) ∧
        goodState length result.2)
      ((collectFrom each collected remaining within size inOrder).run state)
  | 0, collected, within, size, inOrder, held, state, start => by
    simp only [collectFrom, StateT.run_pure]
    refine safe_pure I ⟨fun position => good_of_cast goodItem _ position _ ?_, start⟩
    exact held position.val (by omega)
  | remaining + 1, collected, within, size, inOrder, held, state, start => by
    simp only [collectFrom, StateT.run_bind]
    refine safe_bind I (eachSafe ⟨length - (remaining + 1), by omega⟩ state start)
      fun result isGood => ?_
    refine safe_collectFrom_run each goodState goodItem eachSafe remaining _ _ _ _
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

/-- The rounds of a loop are safe where each round is, from a state that is good at the round
to one that is good at the next, with a good item. -/
theorem safe_rounds {σ : Type} {allowed : Operation I → Prop} (bound : Nat)
    {ι : Fin bound → Type} (body : (round : Fin bound) → σ → Process I (σ × ι round))
    (goodState : Nat → σ → Prop) (goodItem : (round : Fin bound) → ι round → Prop)
    (each : ∀ round state, goodState round.val state →
      Safe I allowed (fun result => goodState (round.val + 1) result.1 ∧ goodItem round result.2)
        (body round state))
    (initial : σ) (start : goodState 0 initial) :
    Safe I allowed
      (fun result => goodState bound result.1 ∧ ∀ round, goodItem round (result.2 round))
      (rounds bound body initial) := by
  unfold rounds collect
  refine safe_map I (safe_collectFrom_run I _ goodState goodItem (fun round state isGood => ?_)
    bound _ _ _ _ (fun index below => by simp at below) initial (by simpa using start))
    fun result isGood => ⟨isGood.2, isGood.1⟩
  simp only [StateT.run_mk]
  exact safe_map I (each round state isGood) fun result isGood => ⟨isGood.2, isGood.1⟩

/-! ## The rounds of a search -/

/-- The rounds of a search from `round` on, `remaining` of them, up to the bound, are safe where
each round is. -/
theorem safe_searchFrom {σ ρ : Type} {allowed : Operation I → Prop} (bound : Nat)
    (body : Nat → σ → Process I (σ ⊕ ρ)) (goodState : Nat → σ → Prop) (goodResult : ρ → Prop)
    (each : ∀ round state, round < bound → goodState round state →
      Safe I allowed (Sum.elim (goodState (round + 1)) goodResult) (body round state)) :
    (remaining round : Nat) → round + remaining = bound → (state : σ) →
    goodState round state →
    Safe I allowed (Sum.elim (goodState bound) goodResult) (searchFrom body remaining round state)
  | 0, round, total, state, start => by
    simp only [searchFrom]
    subst total
    exact safe_pure I start
  | remaining + 1, round, total, state, start => by
    simp only [searchFrom]
    refine safe_bind I (each round state (by omega) start) fun next isGood => ?_
    cases next with
    | inl next =>
      exact safe_searchFrom bound body goodState goodResult each remaining (round + 1)
        (by omega) next isGood
    | inr result => exact safe_pure I isGood

/-- The rounds of a search are safe where each round is, from a state that is good at the
round to one that is good at the next or to a good result. -/
theorem safe_search {σ ρ : Type} {allowed : Operation I → Prop} (bound : Nat)
    (body : Nat → σ → Process I (σ ⊕ ρ)) (goodState : Nat → σ → Prop) (goodResult : ρ → Prop)
    (each : ∀ round state, round < bound → goodState round state →
      Safe I allowed (Sum.elim (goodState (round + 1)) goodResult) (body round state))
    (initial : σ) (start : goodState 0 initial) :
    Safe I allowed (Sum.elim (goodState bound) goodResult) (search bound body initial) :=
  safe_searchFrom I bound body goodState goodResult each bound 0 (Nat.zero_add bound) initial
    start

/-! ## A run under a package's handler -/

/-- A body under a handler that answers the keys `provides` within `allowed`: where the body
is safe within `allowed` and those keys, the run under the handler is safe within `allowed`,
and ends in a good state. -/
theorem safe_underPackage {α : Type} {allowed : Operation I → Prop}
    {provides : List OperationKey} {goodState : Val I.carrier → Prop} {good : α → Prop}
    {handler : QueryImpl.Stateful (signature I) (operations I) (Val I.carrier)}
    (answers : Answers I allowed provides goodState handler) (body : Process I α)
    (safe : Safe I (fun operation => allowed operation ∨ operation.declaration.key ∈ provides)
      good body)
    (start : Val I.carrier) (goodStart : goodState start) :
    Safe I allowed (fun result => good result.1 ∧ goodState result.2)
      ((simulateQ (underPackage I handler) body).run start) := by
  induction body using OracleComp.inductionOn generalizing start with
  | pure value => exact safe_pure I ⟨safe, goodStart⟩
  | query_bind node continuation after =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    cases node with
    | inl operation =>
      obtain ⟨isAllowed, rest⟩ := safe
      by_cases provided : operation.declaration.key ∈ provides
      · exact safe_bind I ((answers operation).1 provided start goodStart)
          fun result isGood => after result.1 (rest result.1) result.2 isGood
      · change Safe I allowed _ ((handler operation).run start >>= _)
        rw [(answers operation).2 provided start]
        refine safe_bind I (mid := fun result => result.2 = start)
          (safe_map I (mid := fun _ => True)
            (safe_perform I operation (isAllowed.resolve_right provided) fun _ => trivial)
            fun _ _ => rfl) fun result same => ?_
        exact after result.1 (rest result.1) result.2 (same ▸ goodStart)
    | inr which =>
      change Safe I allowed _ ((liftM (liftM ((signature I).query (.inr which)) :
        Process I (control.Range which)) : StateT (Val I.carrier) (Process I) _).run start >>= _)
      rw [StateT.run_monadLift, bind_assoc]
      exact safe

end

end Demonstrandum
