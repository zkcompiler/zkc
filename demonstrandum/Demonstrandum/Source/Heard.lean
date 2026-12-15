module

public import Demonstrandum.Source.Ties
public import Demonstrandum.Theory.Oracle.Served

/-!
# What the hearing of a description hears

The hearing of a group is the reading of its run, so what holds of the reading of every node
of a process holds of it. Read from universal values, a node rejects a handle at a label that
the vocabulary does not admit (`Demonstrandum.hearingAtBy_refuses`), so every process does
(`hearingOfBy_refuses`), and the hearing of a description, heard at names, serves only the
admitted labels (`publicHearing_servesOnly`).

A view whose steps stand in a line, with no branch, no loop and no call, hears at most as many
values as it has steps that hear (`Quod.Datum.heardBound`): a coin, a public computation and a
told check hear none. So does the hearing of a group with such a view
(`groupHearing_heardAtMost`), the public verifiers among them (`publicHearing_heardAtMost`).
-/

namespace Quod.Datum

@[expose] public section

/-- The values that a local step hears at most: one at a heard value or a handle, none at a
coin, a computation of an expression, a value passed on or a told check. None is known at a
call of a slot, an operation, a value said or sent, a branch, a loop or a call. -/
def Local.heardBound : Local → Option Nat
  | .hear _ | .hearHandle _ _ => some 1
  | .draw _ | .given _ | .pass _ | .check _ _ _ => some 0
  | .shared (.compute _ _) | .own (.compute _ _) => some 0
  | _ => none

/-- The values that local steps hear at most, where each has a bound. -/
def Local.heardBounds : List Local → Option Nat
  | [] => some 0
  | step :: rest => do
    let first ← step.heardBound
    let others ← Local.heardBounds rest
    pure (first + others)

/-- The values that a group of a linked description hears at most, where the steps of its
view have a bound; a description with no view of the group hears nothing. -/
def heardBound : ResolvedDescription → List Nat → Option Nat
  | .mk source _ _ _ _ _ _, group =>
    match source.view group with
    | .ok view => Local.heardBounds view.body.steps
    | .error _ => some 0

end

end Quod.Datum

namespace Demonstrandum.Source

open Quod.Datum

public section

variable {v : Vocabulary} {I : Interpretation v} {Message : Type}

/-! ## The labels served -/

/-- **A process rejects a handle at a label that the vocabulary does not admit**, read from
universal values, at every node. -/
theorem hearingOfBy_refuses {α : Type} (process : Process I α) :
    (hearingOfBy I (decode I.carrier) process).Refuses (UnadmittedHandle I) := by
  induction process using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind asked rest ih =>
    match asked with
    | .inl operation =>
      change (hearingAtBy I (decode I.carrier) operation fun reply =>
        hearingOfBy I (decode I.carrier) (rest reply)).Refuses _
      exact hearingAtBy_refuses operation ih
    | .inr _ => trivial

/-- **The hearing of a group of a linked description serves only the admitted labels.** Heard
at names from universal values, it rejects every handle at a label that the vocabulary does not
admit. -/
theorem groupHearing_servesOnly (root : ResolvedDescription) (group : List Nat)
    (sizes : List Nat) (inputs : List (Val I.carrier)) :
    ((groupHearing I (decode I.carrier) root group sizes inputs).reading
      (heardValue I)).ServesOnly fun label => label.admitted v = true := by
  rw [groupHearing_eq]
  exact Hearing.refuses_reading heardValue_unadmitted
    (Hearing.refuses_map _ (hearingOfBy_refuses _))

/-- **The public verifiers of a linked description serve only the admitted labels.** -/
theorem publicHearing_servesOnly (root : ResolvedDescription) (sizes : List Nat)
    (claim : Val I.carrier) :
    ((publicHearing I (decode I.carrier) root sizes claim).reading (heardValue I)).ServesOnly
      fun label => label.admitted v = true := by
  rw [publicHearing_group]
  exact groupHearing_servesOnly root _ sizes _

/-! ## The values heard -/

/-- The node of an operation at a key stands at that key. -/
theorem nodeAt_key {families : List (List Nat → GroundTy)} {naturals indices : List Nat}
    {key : OperationKey} {statics : StaticArgs} {operation : Operation I}
    (found : nodeAt families naturals indices key statics = some operation) :
    operation.declaration.key = key := by
  unfold nodeAt at found
  split at found
  · rename_i built
    cases found
    cases sizes : statics.naturals.mapM (sized naturals indices) with
    | error _ =>
      simp only [sizes, bind, Except.bind] at built
      cases built
    | ok sizes' =>
      simp only [sizes, bind, Except.bind] at built
      unfold Operation.ofValues at built
      split at built
      · cases built
      · rename_i declaration inScope
        split at built
        · split at built
          · cases built
            exact Vocabulary.operationInScope?_key inScope
          · cases built
        · cases built
  · cases found

/-- The reading of an end with no operation hears nothing. -/
theorem orEnd_heardAtMost {α β : Type} (read : Reader I Message) (outcome : Except Ending α)
    (rest : α → Process I β) (later : Nat)
    (after : ∀ value, (hearingOfBy I read (rest value)).heardAtMost later) :
    (hearingOfBy I read (orEnd outcome >>= rest)).heardAtMost later := by
  cases outcome with
  | ok value =>
    rw [show (orEnd (.ok value) : Process I α) = pure value from rfl, pure_bind]
    exact after value
  | error which =>
    rw [show (orEnd (.error which) : Process I α) = exit which from rfl, exit_bind,
      hearingOfBy_exit]
    trivial

/-- An operation of no argument, read, hears at most one value where its key hears a value
and none where it does not, and then what follows. -/
theorem operation_heardAtMost {α : Type} (read : Reader I Message) (place : LocalPlace I)
    (indices : List Nat) (held : List (Val I.carrier)) (key : OperationKey) (statics : StaticArgs)
    (rest : Val I.carrier → Process I α) (later : Nat)
    (after : ∀ value, (hearingOfBy I read (rest value)).heardAtMost later) :
    (hearingOfBy I read (place.operation indices held key statics [] >>= rest)).heardAtMost
      ((if Core.hearsValue key then 1 else 0) + later) := by
  unfold LocalPlace.operation
  rw [hearing_node]
  split
  · rename_i operation found
    have bound := hearingAtBy_heardAtMost read operation
      (fun reply => hearingOfBy I read (rest (encode I.carrier _ reply))) later fun _ => after _
    rwa [nodeAt_key found, Nat.add_comm] at bound
  · trivial

/-- **A local step with a bound hears at most that bound**, and then what follows. -/
theorem run_heardAtMost {α : Type} (read : Reader I Message) (place : LocalPlace I)
    (step : Local) (bound : Nat) (found : step.heardBound = some bound) (indices : List Nat)
    (held : List (Val I.carrier)) (rest : Held I → Process I α) (later : Nat)
    (after : ∀ values, (hearingOfBy I read (rest values)).heardAtMost later) :
    (hearingOfBy I read (step.run place indices held >>= rest)).heardAtMost (bound + later) := by
  cases step with
  | hear type =>
    cases found
    simp only [Local.run, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    exact operation_heardAtMost read place indices held Core.receive.key _ _ later
      fun _ => after _
  | hearHandle kind statics =>
    cases found
    simp only [Local.run, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    exact operation_heardAtMost read place indices held (.ofKind kind .receive) _ _ later
      fun _ => after _
  | draw type =>
    cases found
    simp only [Local.run, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    exact operation_heardAtMost read place indices held Core.coin.key _ _ later
      fun _ => after _
  | given type =>
    cases found
    simp only [Local.run, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    exact operation_heardAtMost read place indices held Core.getCoin.key _ _ later
      fun _ => after _
  | pass value =>
    cases found
    simp only [Local.run, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply,
      Nat.zero_add]
    exact orEnd_heardAtMost read _ _ later fun _ => after _
  | check slot naturals arguments =>
    cases found
    simp only [Local.run, pure_bind, Nat.zero_add]
    exact after _
  | shared action =>
    cases action with
    | compute type value =>
      cases found
      simp only [Local.run, LocalPlace.action, map_eq_bind_pure_comp, bind_assoc, pure_bind,
        Function.comp_apply, Nat.zero_add]
      exact orEnd_heardAtMost read _ _ later fun _ => after _
    | call type slot naturals arguments => cases found
  | own action =>
    cases action with
    | compute type value =>
      cases found
      simp only [Local.run, LocalPlace.action, map_eq_bind_pure_comp, bind_assoc, pure_bind,
        Function.comp_apply, Nat.zero_add]
      exact orEnd_heardAtMost read _ _ later fun _ => after _
    | call type slot naturals arguments => cases found
  | _ => cases found

/-- **Local steps with a bound hear at most that bound**, and then what follows. -/
theorem runs_heardAtMost {α : Type} (read : Reader I Message) (place : LocalPlace I) :
    (steps : List Local) → (bound : Nat) → Local.heardBounds steps = some bound →
    (indices : List Nat) → (held : List (Val I.carrier)) → (rest : Held I → Process I α) →
    (later : Nat) → (∀ values, (hearingOfBy I read (rest values)).heardAtMost later) →
    (hearingOfBy I read (Local.runs place steps indices held >>= rest)).heardAtMost
      (bound + later)
  | [], bound, found, _, _, rest, later, after => by
    cases found
    simp only [Local.runs, pure_bind, Nat.zero_add]
    exact after _
  | step :: others, bound, found, indices, held, rest, later, after => by
    simp only [Local.heardBounds, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at found
    obtain ⟨first, firstFound, second, secondFound, rfl⟩ := found
    simp only [Local.runs, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    rw [Nat.add_assoc]
    exact run_heardAtMost read place step first firstFound indices held _ (second + later)
      fun values => runs_heardAtMost read place others second secondFound indices values.1 _
        later fun _ => after _

/-- **A view whose steps have a bound hears at most that bound**, at every place and values. -/
theorem view_heardAtMost (read : Reader I Message) (place : LocalPlace I) (view : View)
    (bound : Nat) (found : Local.heardBounds view.body.steps = some bound)
    (values : List (Val I.carrier)) :
    (hearingOfBy I read (view.run place values)).heardAtMost bound := by
  unfold View.run
  refine runs_heardAtMost read place view.body.steps bound found [] values.reverse _ 0
    fun last => ?_
  split
  · rw [hearingOfBy_exit]
    trivial
  · rw [← bind_pure (orEnd _)]
    exact orEnd_heardAtMost read _ pure 0 fun _ => trivial

/-- **The hearing of a group of a linked description hears at most the bound of the group's
view**, at every reader, naturals and inputs. -/
theorem groupHearing_heardAtMost (read : Reader I Message) (root : ResolvedDescription)
    (group : List Nat) (sizes : List Nat) (inputs : List (Val I.carrier)) (bound : Nat)
    (found : heardBound root group = some bound) :
    (groupHearing I read root group sizes inputs).heardAtMost bound := by
  rw [groupHearing_eq]
  refine Hearing.heardAtMost_map _ _ _ ?_
  obtain ⟨source, own, families, bindings, slots, packages, protocols⟩ := root
  simp only [heardBound] at found
  simp only [ResolvedDescription.run]
  split
  · rw [hearingOfBy_exit]
    trivial
  · rename_i view viewed
    simp only [viewed] at found
    split
    · split
      · exact view_heardAtMost read _ view bound found _
      · rw [hearingOfBy_exit]
        trivial
    · rw [hearingOfBy_exit]
      trivial

/-- **The public verifiers of a linked description hear at most the bound of their view.** -/
theorem publicHearing_heardAtMost (read : Reader I Message) (root : ResolvedDescription)
    (sizes : List Nat) (claim : Val I.carrier) (bound : Nat)
    (found : heardBound root root.source.signature.verifiers = some bound) :
    (publicHearing I read root sizes claim).heardAtMost bound := by
  rw [publicHearing_group]
  exact groupHearing_heardAtMost read root _ sizes _ bound found

end

end Demonstrandum.Source
