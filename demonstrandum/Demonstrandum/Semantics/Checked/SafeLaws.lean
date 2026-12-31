module

public import Demonstrandum.Semantics.Checked.Safe
public import Demonstrandum.Semantics.Checked.Iteration

/-!
# A safe process, through what the interpreter builds a process with

A process is safe (`Safe`) where no path of it ends with a fault, its operations are allowed
and its values are good. The interpreter builds a process by a value, an end, an operation,
a sequence of two, the rounds of a loop and of a search, and a run under a handler. Each
keeps safety; the rounds do by the laws of a rule of processes, which safety is
(`safetyRule`).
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

/-- What safety asks at a node holds where it asks less after each reply. -/
theorem Safe.contract_monotone (allowed : Operation I → Prop) :
    (Safe.contract I allowed).Monotone := fun node _ _ less =>
  match node with
  | .inl _ => fun held => ⟨held.1, fun reply => less reply (held.2 reply)⟩
  | .inr _ => id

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
    Safe I allowed good (process >>= rest) :=
  (PFunctor.FreeM.wpFold_bind _ process rest good).mpr
    (PFunctor.FreeM.wpFold_mono (Safe.contract_monotone I allowed) process next first)

/-- A safe process with a change of its values is safe where the change of a good value is
good. -/
theorem safe_map {α β : Type} {allowed : Operation I → Prop} {mid : α → Prop} {good : β → Prop}
    {process : Process I α} {change : α → β}
    (first : Safe I allowed mid process) (next : ∀ value, mid value → good (change value)) :
    Safe I allowed good (change <$> process) :=
  (PFunctor.FreeM.wpFold_map _ change process good).mpr
    (PFunctor.FreeM.wpFold_mono (Safe.contract_monotone I allowed) process next first)

/-- A safe process is safe within a wider allowance and at a weaker condition on values. -/
theorem safe_mono {α : Type} {allowed wider : Operation I → Prop} {good better : α → Prop}
    {process : Process I α} (safe : Safe I allowed good process)
    (more : ∀ operation, allowed operation → wider operation)
    (weaker : ∀ value, good value → better value) : Safe I wider better process :=
  PFunctor.FreeM.wpFold_le_wpFold_of_le (Φ := Safe.contract I allowed)
    (Safe.contract_monotone I wider)
    (fun node _ => match node with
      | .inl operation => fun held => ⟨more operation held.1, held.2⟩
      | .inr _ => id) process better
    (PFunctor.FreeM.wpFold_mono (Safe.contract_monotone I allowed) process weaker safe)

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

/-! ## The rule of safe processes -/

/-- Safety within some operations as a rule of processes. -/
@[expose] def safetyRule (allowed : Operation I → Prop) : ProcessRule I where
  holds := Safe I allowed
  pure := safe_pure I
  bind := safe_bind I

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
