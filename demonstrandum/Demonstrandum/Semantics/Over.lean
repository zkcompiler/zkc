module

public import Demonstrandum.Semantics.Function
public import Demonstrandum.Semantics.Spec.Eval
public import Demonstrandum.Semantics.Types.Facts
import Demonstrandum.Semantics.Signature
import Demonstrandum.Semantics.Value

/-!
# An interpretation at a smaller vocabulary

An interpretation of a vocabulary gives one of each smaller vocabulary that it holds: with the same
carriers, equality, formats and ranks, and with a meaning of each function that the smaller one
declares (`Interpretation.over`). A process there is a process here, in which each operation is the
same one (`Process.widen`), and this keeps what a process is made of: a value, one step after
another, an operation, an end, rounds and a search.

Where the interpretation gives these functions the same meanings (`Interpretation.Has`), a function
that the smaller vocabulary has in scope has one value at both (`Interpretation.apply_over`), and an
operation that it admits is the same one at both (`Operation.ofValues_over`). What code means at
both is in `Demonstrandum.Semantics.Over.Meaning`.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary}

/-- What an interpretation finds at the key of each declaration of a list is that declaration with
the meaning that the list of meanings gives it. -/
def Interpretation.Has (I : Interpretation v) :
    (declarations : List FunctionDecl) → FunctionMeanings I.carrier declarations → Prop
  | [], _ => True
  | declaration :: rest, meanings =>
    I.function? declaration.key = some ⟨declaration, meanings.1⟩ ∧ I.Has rest meanings.2

/-- **An interpretation at a smaller vocabulary**: its carriers, equality, formats and ranks, with a
meaning of each function that the smaller vocabulary declares. -/
abbrev Interpretation.over (I : Interpretation v) (small : Vocabulary)
    (checked : small.check = .ok ()) (functions : FunctionMeanings I.carrier small.functions) :
    Interpretation small where
  checked
  carrier := I.carrier
  inhabited := I.inhabited
  functions
  equal := I.equal
  formats := I.formats
  ranks := I.ranks
  readers := ReadersAligned.of_check checked

variable {small : Vocabulary}

variable {I : Interpretation v} {checked : small.check = .ok ()}
  {functions : FunctionMeanings I.carrier small.functions}

/-- An operation at the smaller vocabulary is one of the larger. -/
abbrev Operation.widen (held : v.holds small = true)
    (operation : Operation (I.over small checked functions)) : Operation I :=
  ⟨operation.declaration, operation.naturals, operation.types,
    admits_of_holds held operation.admitted, operation.arguments⟩

/-- A process at the smaller vocabulary is one of the larger: each operation is the same one. -/
def Process.widen (held : v.holds small = true) {α : Type}
    (process : Process (I.over small checked functions) α) : Process I α :=
  simulateQ ⟨fun
    | .inl operation => perform (operation.widen held)
    | .inr which => exit which⟩ process

section Widen

variable (held : v.holds small = true) {α β : Type}

@[simp] theorem Process.widen_pure (value : α) :
    Process.widen (I := I) (checked := checked) (functions := functions) held (pure value) =
      pure value := rfl

@[simp] theorem Process.widen_bind (process : Process (I.over small checked functions) α)
    (next : α → Process (I.over small checked functions) β) :
    Process.widen held (process >>= next) =
      Process.widen held process >>= fun value => Process.widen held (next value) :=
  simulateQ_bind ..

@[simp] theorem Process.widen_map (change : α → β)
    (process : Process (I.over small checked functions) α) :
    Process.widen held (change <$> process) = change <$> Process.widen held process := by
  simp only [map_eq_bind_pure_comp, Process.widen_bind, Function.comp_def, Process.widen_pure]

/-- An operation is the same operation. -/
@[simp] theorem Process.widen_perform (operation : Operation (I.over small checked functions)) :
    Process.widen held (perform operation) = perform (operation.widen held) := by
  unfold Process.widen perform
  simp
  rfl

/-- An end is the same end. -/
@[simp] theorem Process.widen_exit (which : Ending) :
    Process.widen held (exit which : Process (I.over small checked functions) α) = exit which := by
  have node : Process.widen held ((liftM ((signature (I.over small checked functions)).query
      (.inr which)) : Process (I.over small checked functions) Empty)) =
      (exit which : Process I Empty) :=
    simulateQ_spec_query _ _
  unfold exit
  rw [Process.widen_bind, node, exit_bind]
  rfl

@[simp] theorem Process.widen_orEnd (outcome : Except Ending α) :
    Process.widen held (orEnd outcome : Process (I.over small checked functions) α) =
      orEnd outcome := by
  cases outcome with
  | ok value => rfl
  | error which => exact Process.widen_exit held which

/-- Rounds are the rounds of the same bodies. -/
theorem Process.widen_rounds {σ : Type} (bound : Nat) {ι : Fin bound → Type}
    (body : (round : Fin bound) → σ → Process (I.over small checked functions) (σ × ι round))
    (initial : σ) :
    Process.widen held (rounds bound body initial) =
      rounds bound (fun round state => Process.widen held (body round state)) initial :=
  rounds_map (Process.widen held) (fun _ => rfl) (fun _ _ => Process.widen_bind held _ _)
    bound body initial

/-- A search is the search of the same bodies. -/
theorem Process.widen_searchFrom {σ ρ : Type}
    (body : Nat → σ → Process (I.over small checked functions) (σ ⊕ ρ)) :
    (remaining round : Nat) → (state : σ) →
    Process.widen held (searchFrom body remaining round state) =
      searchFrom (fun round state => Process.widen held (body round state)) remaining round state
  | 0, _, _ => rfl
  | remaining + 1, round, state => by
    rw [searchFrom, searchFrom, Process.widen_bind]
    refine bind_congr fun
      | .inl next => Process.widen_searchFrom body remaining (round + 1) next
      | .inr result => rfl

end Widen

/-! ## Functions and operations -/

/-- The function of a key that the smaller vocabulary has in scope is that of the larger. -/
theorem Interpretation.Has.find : {declarations : List FunctionDecl} →
    {meanings : FunctionMeanings I.carrier declarations} → I.Has declarations meanings →
    {key : Key} → {found : FunctionDecl} → declarations.find? (·.key = key) = some found →
    I.function? key = FunctionMeanings.find declarations meanings key
  | [], _, _, _, _, found => nomatch found
  | declaration :: rest, (_, others), has, key, found, named => by
    by_cases same : declaration.key = key
    · subst same
      rw [has.1]
      simp [FunctionMeanings.find]
    · rw [List.find?_cons_of_neg (by simpa using same)] at named
      rw [has.2.find named]
      simp [FunctionMeanings.find, same]

/-- An interpretation gives each function of a smaller vocabulary that it holds a meaning. -/
theorem Interpretation.exists_has (I : Interpretation v) (held : v.holds small = true) :
    ∃ functions : FunctionMeanings I.carrier small.functions, I.Has small.functions functions := by
  have each : ∀ declaration ∈ small.functions,
      v.function? declaration.key = some declaration := by
    simp only [Vocabulary.holds, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at held
    exact held.1.1.2
  generalize small.functions = declarations at each
  induction declarations with
  | nil => exact ⟨(), trivial⟩
  | cons declaration rest others =>
    obtain ⟨meanings, has⟩ := others fun one member => each one (.tail _ member)
    have law := FunctionMeanings.find_declaration v.functions I.functions declaration.key
    rw [show v.functions.find? (·.key = declaration.key) = some declaration from
      each declaration (.head _), Option.map_eq_some_iff] at law
    obtain ⟨⟨_, meaning⟩, there, rfl⟩ := law
    exact ⟨(meaning, meanings), there, has⟩

/-- These meanings are one. -/
theorem Interpretation.Has.unique : {declarations : List FunctionDecl} →
    {one other : FunctionMeanings I.carrier declarations} → I.Has declarations one →
    I.Has declarations other → one = other
  | [], _, _, _, _ => rfl
  | _ :: _, (_, _), (_, _), first, second => by
    have same := first.1.symm.trans second.1
    simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at same
    exact Prod.ext same (first.2.unique second.2)

/-- A function that the smaller vocabulary has in scope has one value at both, on any values. -/
theorem Interpretation.apply_over (has : I.Has small.functions functions) {key : Key}
    {declaration : FunctionDecl} (found : small.functionInScope? key = some declaration) :
    I.apply key = (I.over small checked functions).apply key := by
  have typed : I.typed? key = (I.over small checked functions).typed? key := by
    unfold Interpretation.typed?
    unfold Vocabulary.functionInScope? at found
    cases core : Core.vocabulary.function? key with
    | some first =>
      have law : (FunctionMeanings.find typedCore
          (typedCoreMeanings I.carrier I.equal I.formats I.ranks) key).map (·.1) =
          Core.vocabulary.function? key := FunctionMeanings.find_declaration typedCore _ key
      rw [core, Option.map_eq_some_iff] at law
      obtain ⟨entry, there, -⟩ := law
      show ((FunctionMeanings.find typedCore
          (typedCoreMeanings I.carrier I.equal I.formats I.ranks) key).or _) =
        ((FunctionMeanings.find typedCore
          (typedCoreMeanings I.carrier I.equal I.formats I.ranks) key).or _)
      rw [there]
      rfl
    | none =>
      rw [core, Option.none_or] at found
      exact congrArg _ (has.find found)
  funext statics arguments
  unfold Interpretation.apply
  rw [typed]
  cases (I.over small checked functions).typed? key <;> rfl

/-- An operation that the smaller vocabulary admits is the same one at both, or none at both. -/
theorem Operation.ofValues_over (held : v.holds small = true) {key : OperationKey}
    {declaration : OperationDecl} {naturals : List Nat} {types : List GroundTy}
    (found : small.operationInScope? key = some declaration)
    (admitted : admits small declaration naturals types = true) (values : List (Val I.carrier)) :
    Operation.ofValues I key naturals types values =
      (Operation.ofValues (I.over small checked functions) key naturals types values).map
        (Operation.widen held) := by
  unfold Operation.ofValues
  simp only [found, Vocabulary.operationInScope?_of_holds held found, admitted,
    admits_of_holds held admitted, dite_true]
  cases decodeAll I.carrier (Ty.evalAll (Statics.ofTypes naturals types).naturals
      (Statics.ofTypes naturals types).families [] declaration.parameters) values <;> rfl

end

end Demonstrandum
