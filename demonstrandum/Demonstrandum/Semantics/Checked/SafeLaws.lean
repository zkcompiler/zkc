module

public import Demonstrandum.Semantics.Checked.Safe
public import Demonstrandum.Semantics.Checked.Iteration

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

/-- A check that passed gave no refusal. -/
theorem ok_of_passed {check : Except CheckError Unit} (passes : passed check = true) :
    check = .ok () := by
  cases check with
  | error _ => simp [passed] at passes
  | ok _ => rfl

theorem some_of_inScope {α : Type} {o : Option α} {a : α}
    (h : inScope o = .ok a) : o = some a := by
  cases o <;> simp [inScope] at *; assumption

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
    {goodState : PackageState I → Prop} {handler : PackageHandler I}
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

/-- A safe process whose good values each read as a typed value and are that value written is
the process that reads each value and gives the typed one, written again. -/
theorem written_of_safe {α : Type} {allowed : Operation I → Prop} {good : Val I.carrier → Prop}
    (read : Val I.carrier → Option α) (write : α → Val I.carrier)
    (round : ∀ value, good value → ∃ typed, read value = some typed ∧ write typed = value)
    {process : Process I (Val I.carrier)} (safe : Safe I allowed good process) :
    write <$> (process >>= fun value => orEnd (inScope (read value))) = process := by
  induction process using OracleComp.inductionOn with
  | pure value =>
    obtain ⟨typed, here, back⟩ := round value safe
    simp [here, inScope, orEnd, back]
  | query_bind node continuation after =>
    cases node with
    | inl operation =>
      simp only [bind_assoc, map_bind]
      exact congrArg _ (funext fun reply => by simpa [map_bind] using after reply (safe.2 reply))
    | inr which =>
      simp only [bind_assoc, map_bind]
      exact congrArg _ (funext fun reply => nomatch reply)

/-! ## The rounds of a loop -/

/-- Safety within some operations as a rule of processes. -/
@[expose] def safetyRule (allowed : Operation I → Prop) : ProcessRule I where
  holds := Safe I allowed
  pure := safe_pure I
  bind := safe_bind I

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
      (rounds bound body initial) :=
  (safetyRule I allowed).rounds_hold bound body goodState goodItem each initial start

/-! ## The rounds of a search -/

/-- The rounds of a search are safe where each round is, from a state that is good at the
round to one that is good at the next or to a good result. -/
theorem safe_search {σ ρ : Type} {allowed : Operation I → Prop} (bound : Nat)
    (body : Nat → σ → Process I (σ ⊕ ρ)) (goodState : Nat → σ → Prop) (goodResult : ρ → Prop)
    (each : ∀ round state, round < bound → goodState round state →
      Safe I allowed (Sum.elim (goodState (round + 1)) goodResult) (body round state))
    (initial : σ) (start : goodState 0 initial) :
    Safe I allowed (Sum.elim (goodState bound) goodResult) (search bound body initial) :=
  (safetyRule I allowed).search_hold bound body goodState goodResult each initial start

/-! ## A run under a package's handler -/

/-- A body under a handler that answers the keys `provides` within `allowed`: where the body
is safe within `allowed` and those keys, the run under the handler is safe within `allowed`,
and ends in a good state. -/
theorem safe_underPackage {α : Type} {allowed : Operation I → Prop}
    {provides : List OperationKey} {goodState : PackageState I → Prop} {good : α → Prop}
    {handler : PackageHandler I}
    (answers : Answers I allowed provides goodState handler) (body : Process I α)
    (safe : Safe I (fun operation => allowed operation ∨ operation.declaration.key ∈ provides)
      good body)
    (start : PackageState I) (goodStart : goodState start) :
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
        Process I (control.Range which)) : StateT (PackageState I) (Process I) _).run start >>= _)
      rw [StateT.run_monadLift, bind_assoc]
      exact safe

end

end Demonstrandum
