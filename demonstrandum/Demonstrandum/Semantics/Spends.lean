module

import Demonstrandum.Semantics.PackageStep
public import Demonstrandum.Semantics.Spec.Cost
public import Demonstrandum.Semantics.Spec.Eval
import Demonstrandum.Semantics.Steps
import Demonstrandum.Semantics.Cost
import Quod.Datum.Induction

/-!
# What a meaning performs, against the cost of the code

The cost of code is read off the code (`Demonstrandum.Semantics.Spec.Cost`). What a run
performs is a fact of the meaning: the operations on a path of the process. A process is
*within* a budget where, on every path, what performing its operations costs is within the
budget, thing by thing. What performing an operation costs is a parameter, as it is for the
cost of code: with no package around, an operation is one of itself.

The law is that the meaning of code in hand is within the cost of the code
(`meaning_within_cost`). It holds where code stands, as the cost is read there: a body is
within its cost at every measure of what performing an operation costs, wherever what fills
its slots and its packages is within its own cost (`within_evalBody`), and so is code in hand
(`within_meaning`). A run under a package measures its body by what the package's cost says
answering an operation costs, and the run by the measure outside (`within_underPackage`). A
loop and a search are within the sum over all the rounds up to their bound (`within_rounds`,
`within_search`); a search may make fewer.

The law is of the operations that a cost counts. A cost counts the calls of primitive
functions as well, and these are no nodes of a process: the law says nothing of them.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {vocabulary : Vocabulary}

/-- What a budget asks at a node, of the budgets that suffice after each reply: for an operation,
that what performing it costs is within the budget, and that what is left suffices at every reply;
an end asks nothing. -/
def Within.contract (I : Interpretation vocabulary) (performing : Performing) :
    PFunctor.OpSpec (signature I).toPFunctor (Cost → Prop) :=
  fun node after budget =>
    match node with
    | .inl operation =>
      ∃ rest : Cost,
        (∀ counted, performing operation.declaration.key operation.naturals counted +
          rest counted ≤ budget counted) ∧
        ∀ reply, after reply rest
    | .inr _ => True

/-- A process performs within a budget: on every path, the costs of performing its
operations, summed thing by thing, are within the budget. -/
def Within (I : Interpretation vocabulary) {α : Type} (performing : Performing)
    (process : Process I α) : Cost → Prop :=
  PFunctor.FreeM.wpFold (Within.contract I performing) process fun _ _ => True

/-- A handler with a state answers each operation, from any state, within what `inner` says
that performing it costs, as `outer` measures what the answer performs. -/
def AnswersWithin (I : Interpretation vocabulary) {σ : Type} (outer inner : Performing)
    (handler : QueryImpl.Stateful (signature I) (operations I) σ) : Prop :=
  ∀ operation state, Within I outer ((handler operation).run state)
    (inner operation.declaration.key operation.naturals)

/-- The meanings of slots each perform within the cost of what fills the slot at the same
position, wherever they are called and at whatever they are given. -/
def SlotsWithin (I : Interpretation vocabulary) (meanings : List (Meaning I))
    (costs : List SlotCost) : Prop :=
  ∀ (position : Nat) (callee : Meaning I), meanings[position]? = some callee →
    ∃ fillerCost : SlotCost, costs[position]? = some fillerCost ∧
      ∀ performing given values,
        Within I performing (callee given values) (fillerCost performing given)

/-- The meanings of packages each answer, wherever they are installed, within what the cost
of what fills the package at the same position says that answering an operation costs; an
operation that the package does not provide costs what performing it costs there. -/
def PackagesWithin (I : Interpretation vocabulary) (meanings : List (PackageMeaning I))
    (costs : List PackageCost) : Prop :=
  ∀ (position : Nat) (install : PackageMeaning I), meanings[position]? = some install →
    ∃ installed : PackageCost, costs[position]? = some installed ∧
      ∀ performing given values handler, install given values = .ok handler →
        AnswersWithin I performing
          (fun key own => (installed performing given key own).getD (performing key own))
          handler

end

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-! ## A process within a budget -/

/-- What a budget asks at a node holds where the same budgets suffice after each reply. -/
theorem Within.contract_monotone (performing : Performing) :
    (Within.contract I performing).Monotone := fun node _ _ less _ =>
  match node with
  | .inl _ => fun ⟨rest, first, after⟩ => ⟨rest, first, fun reply => less reply rest (after reply)⟩
  | .inr _ => id

/-- A process within a budget has at every value what a total holds beside the budget: where the
total covers the budget and `more`, `more` is left. -/
private theorem Within.leaves {α : Type} {performing : Performing} {process : Process I α}
    {budget more total : Cost} (within : Within I performing process budget)
    (covers : ∀ counted, budget counted + more counted ≤ total counted) :
    PFunctor.FreeM.wpFold (Within.contract I performing) process
      (fun _ left => ∀ counted, more counted ≤ left counted) total := by
  induction process using OracleComp.inductionOn generalizing budget total with
  | pure value => exact fun counted => (Nat.le_add_left _ _).trans (covers counted)
  | query_bind node next after =>
    cases node with
    | inr which => trivial
    | inl operation =>
      obtain ⟨rest, first, later⟩ := within
      exact ⟨fun counted => rest counted + more counted,
        fun counted => by have := first counted; have := covers counted; dsimp only; omega,
        fun reply => after reply (later reply) fun _ => Nat.le_refl _⟩

/-- A value performs nothing. -/
theorem within_pure {α : Type} (performing : Performing) (value : α) (budget : Cost) :
    Within I performing (pure value) budget :=
  trivial

/-- An operation and then the rest: what performing the operation costs, and the rest within
what is left, whatever the reply. -/
theorem within_operation_bind {α : Type} (performing : Performing) (operation : Operation I)
    (rest : El I.carrier operation.reply → Process I α) (budget : Cost) :
    Within I performing (liftM ((signature I).query (.inl operation)) >>= rest) budget ↔
      ∃ left : Cost,
        (∀ counted, performing operation.declaration.key operation.naturals counted +
          left counted ≤ budget counted) ∧
        ∀ reply, Within I performing (rest reply) left :=
  Iff.rfl

/-- At an end the process performs nothing more. -/
theorem within_end_bind {α : Type} (performing : Performing) (which : Ending)
    (rest : control.Range which → Process I α) (budget : Cost) :
    Within I performing (liftM ((signature I).query (.inr which)) >>= rest) budget :=
  trivial

/-- An exit performs nothing. -/
theorem within_exit {α : Type} (performing : Performing) (which : Ending) (budget : Cost) :
    Within I performing (exit which : Process I α) budget :=
  within_end_bind performing which _ budget

/-- A process within a budget is within a larger one. -/
theorem within_mono {α : Type} {performing : Performing} {process : Process I α}
    {budget larger : Cost} (within : Within I performing process budget)
    (le : ∀ counted, budget counted ≤ larger counted) :
    Within I performing process larger :=
  PFunctor.FreeM.wpFold_mono (Within.contract_monotone performing) process
    (fun _ _ _ => trivial) larger (within.leaves (more := fun _ => 0) le)

/-- One process and then another: their budgets add. -/
theorem within_bind {α β : Type} {performing : Performing} {process : Process I α}
    {next : α → Process I β} {first second : Cost}
    (before : Within I performing process first)
    (after : ∀ value, Within I performing (next value) second) :
    Within I performing (process >>= next) (fun counted => first counted + second counted) :=
  (congrFun (PFunctor.FreeM.wpFold_bind _ process next _) _).mpr
    (PFunctor.FreeM.wpFold_mono (Within.contract_monotone performing) process
      (fun value _ left => within_mono (after value) left) _
      (before.leaves fun _ => Nat.le_refl _))

/-- One process and then another that performs nothing: the budget of the first. -/
theorem within_bind_nothing {α β : Type} {performing : Performing} {process : Process I α}
    {next : α → Process I β} {budget : Cost} (before : Within I performing process budget)
    (after : ∀ value, Within I performing (next value) fun _ => 0) :
    Within I performing (process >>= next) budget :=
  within_mono (within_bind before after) fun counted => by simp

/-- A function of the value of a process performs what the process does. -/
theorem within_map {α β : Type} {performing : Performing} {process : Process I α}
    (function : α → β) {budget : Cost} (within : Within I performing process budget) :
    Within I performing (function <$> process) budget :=
  (congrFun (PFunctor.FreeM.wpFold_map _ function process _) budget).mpr within

/-- An operation performed costs what performing it costs. -/
theorem within_perform (performing : Performing) (operation : Operation I) :
    Within I performing (perform operation)
      (performing operation.declaration.key operation.naturals) :=
  ⟨fun _ => 0, fun counted => by simp, fun _ => trivial⟩

/-- A value or an end performs nothing. -/
theorem within_orEnd {α : Type} (performing : Performing) (outcome : Except Ending α)
    (budget : Cost) : Within I performing (orEnd outcome) budget := by
  cases outcome with
  | ok value => exact within_pure performing value budget
  | error which => exact within_exit performing which budget

/-- A run under a handler with a state. Where the handler answers each operation within what
`inner` says that performing it costs, as `outer` measures it, and answers an end with no
operation, a process within a budget as `inner` measures it runs within the budget as `outer`
measures it, from any state. -/
theorem within_simulateQ {α σ : Type} {outer inner : Performing}
    (handler : QueryImpl (signature I) (StateT σ (Process I)))
    (answers : ∀ operation state, Within I outer ((handler (.inl operation)).run state)
      (inner operation.declaration.key operation.naturals))
    (ends : ∀ which state, Within I outer ((handler (.inr which)).run state) fun _ => 0)
    {process : Process I α} {budget : Cost} (within : Within I inner process budget)
    (state : σ) : Within I outer ((simulateQ handler process).run state) budget := by
  induction process using OracleComp.inductionOn generalizing state budget with
  | pure value => exact within_pure outer _ budget
  | query_bind node rest hypothesis =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rcases node with operation | which
    · obtain ⟨left, cost, later⟩ := (within_operation_bind inner operation rest budget).mp within
      exact within_mono (within_bind (answers operation state)
        fun result => hypothesis result.1 (later result.1) result.2) cost
    · exact within_bind_nothing (within_mono (ends which state) fun _ => Nat.zero_le _)
        fun result => nomatch (result.1 : Empty)

/-- A run under a package: where the package's handler answers within `inner`, a process
within a budget as `inner` measures it runs within the budget as `outer` measures it. -/
theorem within_underPackage {α σ : Type} {outer inner : Performing}
    {handler : QueryImpl.Stateful (signature I) (operations I) σ}
    (answers : AnswersWithin I outer inner handler) {process : Process I α} {budget : Cost}
    (within : Within I inner process budget) (state : σ) :
    Within I outer ((simulateQ (underPackage I handler) process).run state) budget := by
  refine within_simulateQ _ (fun operation state => answers operation state)
    (fun which state => ?_) within state
  simp only [underPackage, QueryImpl.add_apply_inr, StateT.run_monadLift, monadLift_self,
    bind_pure_comp]
  refine within_map _ ?_
  exact trivial

/-! ## The rounds of a loop and of a search -/

/-- The sum of a count over `remaining` rounds from `start` on. -/
private def roundsFrom (count : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | remaining + 1 => count start + roundsFrom count (start + 1) remaining

/-- The sum over one round more is the sum and the last round. -/
private theorem roundsFrom_succ (count : Nat → Nat) :
    (remaining start : Nat) →
      roundsFrom count start (remaining + 1) =
        roundsFrom count start remaining + count (start + remaining)
  | 0, start => by simp [roundsFrom]
  | remaining + 1, start => by
    have step := roundsFrom_succ count remaining (start + 1)
    have shift : start + 1 + remaining = start + (remaining + 1) := by omega
    calc roundsFrom count start (remaining + 1 + 1)
        = count start + roundsFrom count (start + 1) (remaining + 1) := rfl
      _ = count start + roundsFrom count (start + 1) remaining +
          count (start + (remaining + 1)) := by rw [step, shift, Nat.add_assoc]
      _ = roundsFrom count start (remaining + 1) + count (start + (remaining + 1)) := rfl

/-- The sum over the rounds below a bound is the sum from the first round on. -/
private theorem overRounds_eq_roundsFrom (count : Nat → Nat) :
    (bound : Nat) → overRounds count bound = roundsFrom count 0 bound
  | 0 => rfl
  | bound + 1 => by
    rw [overRounds, roundsFrom_succ, overRounds_eq_roundsFrom count bound, Nat.zero_add]

/-- The rounds of a search from a round on perform at most what they count. -/
private theorem within_searchFrom {σ ρ : Type} {performing : Performing}
    {body : Nat → σ → Process I (σ ⊕ ρ)} {count : Nat → Cost}
    (each : ∀ round state, Within I performing (body round state) (count round)) :
    (remaining round : Nat) → (state : σ) →
      Within I performing (searchFrom body remaining round state)
        fun counted => roundsFrom (count · counted) round remaining
  | 0, _, _ => within_pure performing _ _
  | remaining + 1, round, state => by
    rw [searchFrom]
    refine within_bind (each round state) fun
      | .inl next => within_searchFrom each remaining (round + 1) next
      | .inr result => within_pure performing _ _

/-- A search performs at most what all the rounds up to its bound perform. -/
theorem within_search {σ ρ : Type} {performing : Performing} {bound : Nat}
    {body : Nat → σ → Process I (σ ⊕ ρ)} {count : Nat → Cost}
    (each : ∀ round state, Within I performing (body round state) (count round)) (initial : σ) :
    Within I performing (search bound body initial)
      fun counted => overRounds (count · counted) bound := by
  simp only [overRounds_eq_roundsFrom]
  exact within_searchFrom each bound 0 initial

/-- The positions that are left to collect perform at most what they count. -/
private theorem within_collectFrom {σ : Type} {performing : Performing} {length : Nat}
    {β : Fin length → Type} {each : (position : Fin length) → StateT σ (Process I) (β position)}
    {count : Nat → Cost}
    (eachWithin : ∀ position state,
      Within I performing ((each position).run state) (count position.val)) :
    (remaining : Nat) → (collected : Array ((position : Fin length) × β position)) →
    (within : remaining ≤ length) → (size : collected.size = length - remaining) →
    (inOrder : ∀ (index : Nat) (below : index < collected.size),
      (collected[index]'below).1.val = index) → (state : σ) →
      Within I performing ((collectFrom each collected remaining within size inOrder).run state)
        fun counted => roundsFrom (count · counted) (length - remaining) remaining
  | 0, _, _, _, _, _ => within_pure performing _ _
  | remaining + 1, collected, within, size, inOrder, state => by
    rw [collectFrom, StateT.run_bind]
    have next : length - (remaining + 1) + 1 = length - remaining := by omega
    refine within_mono (within_bind (eachWithin _ state) fun result =>
      within_collectFrom eachWithin remaining _ _ _ _ result.2) fun counted => ?_
    simp only [roundsFrom, next]
    exact Nat.le_refl _

/-- A loop performs at most what all the rounds up to its bound perform. -/
theorem within_rounds {σ : Type} {performing : Performing} {bound : Nat}
    {ι : Fin bound → Type} {body : (round : Fin bound) → σ → Process I (σ × ι round)}
    {count : Nat → Cost}
    (each : ∀ round state, Within I performing (body round state) (count round.val))
    (initial : σ) :
    Within I performing (rounds bound body initial)
      fun counted => overRounds (count · counted) bound := by
  refine within_map _ ?_
  have start := within_collectFrom (each := fun round =>
      StateT.mk fun state => Prod.swap <$> body round state)
    (fun round state => within_map _ (each round state)) bound (Array.mkEmpty bound)
    (Nat.le_refl _) (by simp) (fun index below => by simp at below) initial
  simp only [Nat.sub_self] at start
  simp only [overRounds_eq_roundsFrom]
  exact start

/-! ## What the interpreter reads off the code, as the cost reads it -/

/-- The node that the interpreter builds for an operation is at the key and the naturals that
the code gives. -/
private theorem key_of_ofValues {key : OperationKey} {naturals : List Nat}
    {types : List GroundTy} {values : List (Val I.carrier)} {operation : Operation I}
    (built : Operation.ofValues I key naturals types values = .ok operation) :
    operation.declaration.key = key ∧ operation.naturals = naturals := by
  unfold Operation.ofValues at built
  split at built
  · cases built
  · rename_i declaration found
    split at built
    · split at built
      · cases built
        exact ⟨Vocabulary.operationInScope?_key found, rfl⟩
      · cases built
    · cases built

/-- A size that the interpreter gives a value is in scope, and the value is its value. -/
private theorem eval_of_sized {naturals indices : List Nat} {size : Size} {value : Nat}
    (valued : sized naturals indices size = .ok value) :
    size.wellScoped naturals.length indices.length = true ∧
      size.eval naturals indices = value := by
  rw [sized_eq] at valued
  split at valued
  · rename_i inRange
    cases valued
    exact ⟨inRange, rfl⟩
  · cases valued

/-- The values that the interpreter gives sizes are the values that the cost reads. -/
private theorem sizesAt_of_mapM_sized {naturals indices : List Nat} :
    (written : List Size) → (sizes : List Nat) →
      written.mapM (sized naturals indices) = .ok sizes →
        sizesAt naturals indices written = some sizes
  | [], sizes, mapped => by
    cases mapped
    rfl
  | size :: rest, sizes, mapped => by
    rw [List.mapM_cons] at mapped
    cases first : sized naturals indices size with
    | error which => rw [first] at mapped; cases mapped
    | ok value =>
      cases others : rest.mapM (sized naturals indices) with
      | error which => rw [first, others] at mapped; cases mapped
      | ok later =>
        rw [first, others] at mapped
        cases mapped
        have known := sizesAt_of_mapM_sized rest later others
        obtain ⟨inRange, evaluated⟩ := eval_of_sized first
        unfold sizesAt at known ⊢
        rw [List.mapM_cons, ite_eq_left inRange, evaluated, known]
        rfl

/-! ## A body performs at most what its cost counts -/

mutual

/-- A statement performs at most what its cost counts where it stands, at any values: where
the meanings of the slots and the packages perform within their costs. -/
theorem within_evalStatement (environment : Environment I) (slots : List SlotCost)
    (packages : List PackageCost) (slotsWithin : SlotsWithin I environment.slots slots)
    (packagesWithin : PackagesWithin I environment.packages packages) (naturals : List Nat) :
    (statement : Statement) → (performing : Performing) → (indices : List Nat) →
      (values : List (Val I.carrier)) →
      Within I performing (evalStatement I environment naturals statement indices values)
        (costStatement slots packages naturals statement performing indices)
  | .compute _ _, performing, _, _ => within_orEnd performing _ _
  | .call _ slot given arguments, performing, indices, values => by
    rw [evalStatement_call, callMeaning, costStatement_call]
    cases found : environment.slots[slot]? with
    | none => exact within_exit performing _ _
    | some callee =>
      obtain ⟨fillerCost, costFound, calleeWithin⟩ := slotsWithin slot callee found
      cases valued : given.mapM (sized naturals indices) with
      | error which => exact within_exit performing _ _
      | ok sizes =>
        cases valuesAt values arguments with
        | none => exact within_exit performing _ _
        | some found =>
          rw [costFound, sizesAt_of_mapM_sized given sizes valued]
          exact calleeWithin performing sizes found
  | .op _ key statics arguments, performing, indices, values => by
    rw [evalStatement_op, evalOperation, costStatement_op]
    cases valued : statics.naturals.mapM (sized naturals indices) with
    | error which => exact within_exit performing _ _
    | ok sizes =>
      rw [sizesAt_of_mapM_sized statics.naturals sizes valued]
      cases valuesAt values arguments with
      | none => exact within_exit performing _ _
      | some found =>
        dsimp only [inScope, bind, Except.bind]
        cases built : Operation.ofValues I key sizes
            (statics.families.map (·.eval naturals environment.families indices)) found with
        | error which => exact within_exit performing _ _
        | ok operation =>
          obtain ⟨sameKey, sameNaturals⟩ := key_of_ofValues built
          rw [← sameKey, ← sameNaturals]
          exact within_map _ (within_perform performing operation)
  | .exit _, performing, _, _ => within_exit performing _ _
  | .branch _ form subject arms, performing, indices, values => by
    rw [evalStatement_branch, costStatement_branch]
    dsimp only [branchMeaning]
    split <;> first
      | exact within_evalArm environment slots packages slotsWithin packagesWithin naturals arms
          _ performing indices _
      | exact within_exit performing _ _
  | .loop _ bound _ initial over _ body, performing, indices, values => by
    rw [evalStatement_loop, costStatement_loop]
    dsimp only [loopMeaning, loopRounds]
    cases values[initial]? with
    | none => exact within_exit performing _ _
    | some start =>
      cases counted : sized naturals indices bound with
      | error which => exact within_exit performing _ _
      | ok count =>
        cases valuesAt values over with
        | none => exact within_exit performing _ _
        | some read =>
          obtain ⟨known, rfl⟩ := eval_of_sized counted
          simp only [known, ite_true]
          exact within_map _ (within_rounds (fun round carried => by
            split
            · exact within_bind_nothing
                (within_evalBody environment slots packages slotsWithin packagesWithin naturals
                  body performing _ _)
                fun result => by
                  split <;> first
                    | exact within_pure performing _ _
                    | exact within_exit performing _ _
            · exact within_exit performing _ _) start)
  | .search _ bound _ initial over _ body, performing, indices, values => by
    rw [evalStatement_search, costStatement_search]
    dsimp only [searchMeaning, searchRounds]
    cases values[initial]? with
    | none => exact within_exit performing _ _
    | some start =>
      cases counted : sized naturals indices bound with
      | error which => exact within_exit performing _ _
      | ok count =>
        cases valuesAt values over with
        | none => exact within_exit performing _ _
        | some read =>
          obtain ⟨known, rfl⟩ := eval_of_sized counted
          simp only [known, ite_true]
          exact within_map _ (within_search (fun round carried => by
            split
            · exact within_bind_nothing
                (within_evalBody environment slots packages slotsWithin packagesWithin naturals
                  body performing _ _)
                fun result => by
                  split <;> first
                    | exact within_pure performing _ _
                    | exact within_exit performing _ _
            · exact within_exit performing _ _) start)
  | .run _ body package given arguments state, performing, indices, values => by
    rw [evalStatement_run, runMeaning, costStatement_run]
    cases found : environment.packages[package]? with
    | none => exact within_exit performing _ _
    | some install =>
      obtain ⟨installed, costFound, installWithin⟩ := packagesWithin package install found
      cases valued : given.mapM (sized naturals indices) with
      | error which => exact within_exit performing _ _
      | ok sizes =>
        rw [costFound, sizesAt_of_mapM_sized given sizes valued]
        cases valuesAt values arguments with
        | none => exact within_exit performing _ _
        | some found =>
          cases values[state]? with
          | none => exact within_exit performing _ _
          | some start =>
            dsimp only [inScope, bind, Except.bind]
            cases installedAt : install sizes found with
            | error which => exact within_exit performing _ _
            | ok handler =>
              exact within_map _ (within_underPackage
                (installWithin performing sizes found handler installedAt)
                (within_evalBody environment slots packages slotsWithin packagesWithin naturals
                  body _ indices values) (start, []))
termination_by structural statement => statement

/-- A body performs at most what its cost counts where it stands, at any values. -/
theorem within_evalBody (environment : Environment I) (slots : List SlotCost)
    (packages : List PackageCost) (slotsWithin : SlotsWithin I environment.slots slots)
    (packagesWithin : PackagesWithin I environment.packages packages) (naturals : List Nat) :
    (body : Body) → (performing : Performing) → (indices : List Nat) →
      (values : List (Val I.carrier)) →
      Within I performing (evalBody I environment naturals body indices values)
        (costBody slots packages naturals body performing indices)
  | .mk statements result, performing, indices, values =>
    within_evalStatements environment slots packages slotsWithin packagesWithin naturals
      statements result performing indices values
termination_by structural body => body

/-- Statements in order perform at most the sum of their costs, at any values. -/
theorem within_evalStatements (environment : Environment I) (slots : List SlotCost)
    (packages : List PackageCost) (slotsWithin : SlotsWithin I environment.slots slots)
    (packagesWithin : PackagesWithin I environment.packages packages) (naturals : List Nat) :
    (statements : List Statement) → (result : Nat) → (performing : Performing) →
      (indices : List Nat) → (values : List (Val I.carrier)) →
      Within I performing
        (evalStatements I environment naturals statements result indices values)
        (costStatements slots packages naturals statements performing indices)
  | [], _, performing, _, _ => within_orEnd performing _ _
  | statement :: rest, result, performing, indices, values =>
    within_bind
      (within_evalStatement environment slots packages slotsWithin packagesWithin naturals
        statement performing indices values)
      fun value => within_evalStatements environment slots packages slotsWithin packagesWithin
        naturals rest result performing indices (value :: values)
termination_by structural statements => statements

/-- The arm at any position performs at most the cost of the arms, at any values. -/
theorem within_evalArm (environment : Environment I) (slots : List SlotCost)
    (packages : List PackageCost) (slotsWithin : SlotsWithin I environment.slots slots)
    (packagesWithin : PackagesWithin I environment.packages packages) (naturals : List Nat) :
    (arms : List Body) → (position : Nat) → (performing : Performing) →
      (indices : List Nat) → (values : List (Val I.carrier)) →
      Within I performing (evalArm I environment naturals arms position indices values)
        (costArms slots packages naturals arms performing indices)
  | [], _, performing, _, _ => within_exit performing _ _
  | arm :: _, 0, performing, indices, values =>
    within_mono
      (within_evalBody environment slots packages slotsWithin packagesWithin naturals arm
        performing indices values)
      fun _ => Nat.le_max_left _ _
  | _ :: rest, position + 1, performing, indices, values =>
    within_mono
      (within_evalArm environment slots packages slotsWithin packagesWithin naturals rest
        position performing indices values)
      fun _ => Nat.le_max_right _ _
termination_by structural arms => arms

end

/-! ## Code in hand performs at most what its cost counts -/

/-- What fills the slots of an instance performs within its cost, where each filler does. -/
private theorem slotsWithin_meanings (own : List Nat) : (slots : List (Resolved × List Size)) →
    (∀ slot ∈ slots, ∀ performing given (values : List (Val I.carrier)),
      Within I performing (meaning I slot.1 given values) (costIn slot.1 performing given)) →
    SlotsWithin I (meanings I own slots) (costsOf own slots)
  | [], _, _, _, found => by cases found
  | _ :: rest, each, position + 1, callee, found =>
    slotsWithin_meanings own rest (fun slot member => each slot (.tail _ member)) position callee
      found
  | (_, leading) :: _, each, 0, _, found => by
    cases found
    refine ⟨_, rfl, fun performing given values => ?_⟩
    dsimp only
    cases valued : leading.mapM (sized own []) with
    | error which => exact within_exit performing _ _
    | ok sizes =>
      rw [sizesAt_of_mapM_sized leading sizes valued]
      exact each _ (.head _) performing (sizes ++ given) values

/-- What fills the packages of an instance answers within its cost, where each filler does. -/
private theorem packagesWithin_packageMeanings (own : List Nat) :
    (packages : List (ResolvedPackage × List Size)) →
      (∀ slot ∈ packages, ∀ performing given (values : List (Val I.carrier)) handler,
        packageMeaning I slot.1 given values = .ok handler → AnswersWithin I performing
          (fun key own =>
            (packageCostIn slot.1 performing given key own).getD (performing key own)) handler) →
      PackagesWithin I (packageMeanings I own packages) (packageCostsOf own packages)
  | [], _, _, _, found => by cases found
  | _ :: rest, each, position + 1, install, found =>
    packagesWithin_packageMeanings own rest (fun slot member => each slot (.tail _ member)) position
      install found
  | (_, leading) :: _, each, 0, _, found => by
    cases found
    refine ⟨_, rfl, fun performing given values handler installed => ?_⟩
    cases valued : leading.mapM (sized own []) with
    | error which => rw [valued] at installed; cases installed
    | ok sizes =>
      rw [valued] at installed
      rw [sizesAt_of_mapM_sized leading sizes valued]
      exact each _ (.head _) performing (sizes ++ given) values handler installed

/-- Beside what `within_meaning` says of a definition, a package in hand, where it is installed,
answers each operation within what its cost says that answering it costs there; an operation that
it does not provide, within what performing it costs there. -/
private theorem inHand_within :
    (∀ (code : Resolved) performing given (values : List (Val I.carrier)),
      Within I performing (meaning I code given values) (costIn code performing given)) ∧
    ∀ (code : ResolvedPackage) performing given (values : List (Val I.carrier)) handler,
      packageMeaning I code given values = .ok handler → AnswersWithin I performing
        (fun key own => (packageCostIn code performing given key own).getD (performing key own))
        handler := by
  refine inHand_induct ?_ ?_
  all_goals
    intro code naturals _ _ slots packages slotwise packagewise performing given values
    have slotsWithin := slotsWithin_meanings (given.take naturals) slots slotwise
    have packagesWithin := packagesWithin_packageMeanings (given.take naturals) packages packagewise
  · rw [meaning_mk, costIn_mk]
    unfold eval
    repeat' split
    · exact within_evalBody _ _ _ slotsWithin packagesWithin _ code.body performing [] _
    all_goals exact within_exit performing _ _
  · intro handler installed operation state
    rw [packageMeaning_mk] at installed
    split at installed
    · rw [evalPackage_tableStep installed]
      dsimp only
      rw [packageCostIn_mk]
      refine packageTableStep_cases (motive := fun process => Within I performing process _)
        (fun absent => ?_) (within_exit performing _ _)
        fun body scope read found _ => ?_
      · simp only [absent]
        exact within_map _ (within_perform performing operation)
      · simp only [found]
        exact within_bind_nothing
          (within_evalBody _ _ _ slotsWithin packagesWithin _ body performing [] _)
          fun value => within_orEnd performing _ _
    · cases installed

/-- The meaning of code in hand performs at most what its cost counts where it is called, at
the naturals that it is given and at any values. -/
theorem within_meaning (code : Resolved) (performing : Performing) (given : List Nat)
    (values : List (Val I.carrier)) :
    Within I performing (meaning I code given values) (costIn code performing given) :=
  inHand_within.1 code performing given values

end

public section

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

/-- The meaning of code in hand performs at most what the cost of the code counts, at the
same naturals and at any values. -/
theorem meaning_within_cost (code : Resolved) (given : List Nat) (values : List (Val I.carrier)) :
    Within I (fun key _ => .one (.operation key)) (meaning I code given values)
      (cost code given) :=
  within_meaning code _ given values

end

end Demonstrandum
