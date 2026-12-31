module

public import Demonstrandum.Source.Round.Means
public import Demonstrandum.Source.Round.Stands
public import Demonstrandum.Source.Tally.Tells
public import Demonstrandum.Source.Tally.Total

/-!
# What a round computes and checks without performing

A computation of everyone performs nothing: the check of a description lets it call only a slot
whose interface has no operation, and what fills such a slot is a value or an end
(`Round.shared_quiet`). So the code that runs it and the round that reads it where it stands have
the same value there, whatever answers the queries of a decision.

A told check performs what the decision of the description may. Where that is nothing, it is a
value or an end as well (`Round.check_quiet`), and the fold of the decision asks nothing
(`Round.settles_quiet`).
-/

namespace Demonstrandum.Source.Round

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v}

/-- **A step of a round that performs nothing**: its computation of everyone, or its told check,
is a value or an end at all that everyone may hold. Of the other steps it says nothing. -/
def QuietStep (bench : Bench I) : Local → Prop
  | .shared action => ∀ held, ∃ outcome, actionMeaning bench [] held action = orEnd outcome
  | .check slot naturals arguments => ∀ held, ∃ outcome,
      callMeaning bench.environment bench.naturals [] held slot naturals arguments = orEnd outcome
  | _ => True

end

public section

variable {v : Vocabulary} {I : Interpretation v}

/-- **What fills a slot with no operation performs none**, in a checked description: at every
natural and every value it is a value or an end. -/
theorem quiet_slot {root : ResolvedDescription} (typed : typedTree v root = true)
    (sizes : List Nat) {slot : Nat} {declared : Signature}
    (found : root.source.slots[slot]? = some declared) (silent : declared.interface = ⟨[], []⟩)
    {filler : Meaning I} (filled : (benchOf I root sizes).environment.slots[slot]? = some filler)
    (naturals : List Nat) (values : List (Val I.carrier)) :
    ∃ outcome, filler naturals values = orEnd outcome := by
  obtain ⟨d, own, families, bindings, slots, packages, protocols⟩ := root
  simp only [typedTree, Bool.and_eq_true] at typed
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, fitted⟩, slotsChecked⟩, -⟩, -⟩, -⟩, -⟩ := typed
  simp only [Description.fits, Header.fits, Bool.and_eq_true, beq_iff_eq] at fitted
  have fills := fitted.1.1.1.1
  exact quiet_slots slotsChecked slot
    (quiet_of_fits d.slots slots fills.1.2 fills.2 slot declared found silent) filler filled
    naturals values

/-- A call of a slot that performs nothing is a value or an end. -/
theorem quiet_call {environment : Environment I} {slot : Nat}
    (quiet : ∀ filler, environment.slots[slot]? = some filler →
      ∀ naturals values, ∃ outcome, filler naturals values = orEnd outcome)
    (naturals indices : List Nat) (held : List (Val I.carrier)) (sizes : List Size)
    (arguments : List Nat) :
    ∃ outcome, callMeaning environment naturals indices held slot sizes arguments =
      orEnd outcome := by
  unfold callMeaning
  split
  · rename_i callee given values matched
    obtain ⟨_, found, rest⟩ := Check.of_bind matched
    obtain ⟨_, _, rest⟩ := Check.of_bind rest
    obtain ⟨_, _, final⟩ := Check.of_bind rest
    cases final
    exact quiet _ (some_of_inScope found) _ _
  · rename_i which _
    exact ⟨.error which, rfl⟩

/-- The steps that read as a description declares, one by one. -/
theorem stepReads_of_mem {d : Description} {has : Nat → Bool} : {steps : List Local} →
    StepsRead d has steps → ∀ step ∈ steps, StepReads d has step
  | _ :: _, read, _, .head _ => read.1
  | _ :: _, read, step, .tail _ member => stepReads_of_mem read.2 step member

/-- **A computation of everyone performs nothing**, in the view of every group of a checked
description: it is a value or an end, at all that the group may hold. -/
theorem shared_quiet {root : ResolvedDescription} (typed : typedTree v root = true)
    {group : List Nat} {view : View} (viewed : root.source.view group = .ok view)
    (sizes : List Nat) {action : Action} (member : .shared action ∈ view.body.steps)
    (held : List (Val I.carrier)) :
    ∃ outcome, actionMeaning (benchOf I root sizes) [] held action = orEnd outcome := by
  cases action with
  | compute type value => exact ⟨_, rfl⟩
  | call type slot naturals arguments =>
    obtain ⟨declared, found, silent⟩ := stepReads_of_mem (view_reads viewed) _ member
    exact quiet_call (fun filler filled => quiet_slot typed sizes found silent filled) _ _ _ _ _

/-- **A told check performs nothing where the decision of the description may perform nothing**:
it is a value or an end, at all that everyone may hold. -/
theorem check_quiet {root : ResolvedDescription} (typed : typedTree v root = true)
    {group : List Nat} {view : View} (viewed : root.source.view group = .ok view)
    (silent : root.source.signature.decisionInterface = ⟨[], []⟩) (sizes : List Nat)
    {slot : Nat} {naturals : List Size} {arguments : List Nat}
    (member : .check slot naturals arguments ∈ view.body.steps) (held : List (Val I.carrier)) :
    ∃ outcome, callMeaning (benchOf I root sizes).environment (benchOf I root sizes).naturals []
      held slot naturals arguments = orEnd outcome := by
  have grounded : ∃ declared, root.source.slots[slot]? = some declared ∧
      declared.interface.inside root.source.signature.decisionInterface = true :=
    view_grounded viewed _ member
  obtain ⟨declared, found, inside⟩ := grounded
  rw [silent] at inside
  exact quiet_call (fun filler filled =>
    quiet_slot typed sizes found (inside_empty inside) filled) _ _ _ _ _

/-- A reading that is a value or a rejection, and then readings that are, is one. -/
theorem settled_bind {α β : Type} {first : OptionT Option α} {next : α → OptionT Option β}
    (here : Settled first) (later : ∀ value, Settled (next value)) : Settled (first >>= next) := by
  rcases first with _ | _ | value
  · exact absurd rfl here
  · exact Option.some_ne_none _
  · exact later value

/-- A process that is a value or an end is settled, whatever answers the queries. -/
theorem settled_orEnd {α : Type} (known : Known I) (outcome : Except Ending α) :
    Settled (judgedBy I known (orEnd outcome)) := by
  cases outcome with
  | ok value => rw [show orEnd (.ok value) = (pure value : Process I α) from rfl, judgedBy_pure]
                exact Option.some_ne_none _
  | error which =>
    rw [show orEnd (.error which) = (exit which : Process I α) from rfl, judgedBy_exit]
    exact Option.some_ne_none _

/-- A told check of a value is settled. -/
theorem settled_checked (known : Known I) (outcome : Val I.carrier) :
    Settled (judgedBy I known (checked outcome)) := by
  by_cases passes : outcome = .bool true
  · subst passes
    rw [show checked (.bool true : Val I.carrier) = (pure () : Process I Unit) from rfl,
      judgedBy_pure]
    exact Option.some_ne_none _
  · obtain ⟨which, ended⟩ := checked_of_ne passes
    rw [ended, judgedBy_exit]
    exact Option.some_ne_none _

/-- **The fold of a decision whose steps perform nothing asks nothing**, whatever answers the
queries, at all that everyone holds and all entries. -/
theorem settles_quiet (known : Known I) (bench : Bench I) : (steps : List Local) →
    (∀ step ∈ steps, QuietStep bench step) → ∀ held entries : List (Val I.carrier),
    Settled (settles known bench steps held entries)
  | [], _, _, _ => Option.some_ne_none _
  | step :: rest, quiet, held, entries => by
    have later := settles_quiet known bench rest fun other member =>
      quiet other (List.mem_cons_of_mem _ member)
    cases step with
    | hear type | hearHandle kind statics | given type | loop count carried over body =>
      cases entries with
      | nil => exact Option.some_ne_none _
      | cons value entries => exact later _ _
    | shared action =>
      have unfolded : settles known bench (.shared action :: rest) held entries =
          judgedBy I known (actionMeaning bench [] held action) >>= fun value =>
            settles known bench rest (value :: held) entries := by
        cases entries <;> rfl
      obtain ⟨outcome, means⟩ := quiet (.shared action) (.head _) held
      rw [unfolded, means]
      exact settled_bind (settled_orEnd known outcome) fun _ => later _ _
    | check slot naturals arguments =>
      have unfolded : settles known bench (.check slot naturals arguments :: rest) held entries =
          judgedBy I known (callMeaning bench.environment bench.naturals [] held slot naturals
            arguments >>= checked) >>= fun _ => settles known bench rest held entries := by
        cases entries <;> rfl
      obtain ⟨outcome, means⟩ := quiet (.check slot naturals arguments) (.head _) held
      rw [unfolded, means, judgedBy_bind]
      exact settled_bind (settled_bind (settled_orEnd known outcome) fun value =>
        settled_checked known value) fun _ => later _ _
    | _ => cases entries <;> exact Option.some_ne_none _

end

end Demonstrandum.Source.Round
