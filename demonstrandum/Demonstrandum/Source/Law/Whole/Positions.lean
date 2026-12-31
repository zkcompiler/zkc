module

public import Demonstrandum.Source.Decides
public import Demonstrandum.Source.Meaning
public import Quod.Description.Local
import Demonstrandum.Source.Round.Renamed

/-!
# A computation in a group's positions

A computation in a group's positions gives what the joint computation gives, where the group's
values are the joint ones along the positions (`Along`).

`evalExpression_rename`: an expression with its positions sent through a renaming has, at values
that agree with the joint values along the renaming, the value of the expression at the joint
values. `actionMeaning_local`, `placeAction_local`: the same of the action that projection gives a
group (`Quod.Datum.Action.local`), for a reader and for a running group. `action_same`: so the
actions that projection gives two groups of one joint action have one meaning, which the tie of
steps to a part asks at every computation of everyone.

`Holds` says that a group holds the joint values at its levels, and is kept as the scope grows.
-/

namespace Demonstrandum.Source.Law

open Quod.Datum

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {ε α : Type}

/-- A group's values are the joint ones along a renaming of positions. -/
def Along (rename : Nat → Except ε Nat) (joint held : List α) : Prop :=
  ∀ position renamed, rename position = .ok renamed → held[renamed]? = joint[position]?

theorem valuesAt_rename {rename : Nat → Except ε Nat} {joint held : List α}
    (along : Along rename joint held) {positions renamed : List Nat}
    (same : positions.mapM rename = .ok renamed) :
    valuesAt held renamed = valuesAt joint positions :=
  Round.valuesAt_renamed (second := fun position => (.ok position : Except ε Nat))
    (fun position _ _ mine theirs => by cases theirs; exact along position _ mine) positions same
    (Round.mapM_ok positions)

theorem evalExpression_rename (environment : Environment I) (naturals indices : List Nat)
    {rename : Nat → Except ε Nat} {joint held : List (Val I.carrier)}
    (along : Along rename joint held) {value renamed : Expression}
    (same : value.rename rename = .ok renamed) :
    evalExpression I environment naturals indices held renamed =
      evalExpression I environment naturals indices joint value :=
  Round.evalExpression_renamed environment naturals indices
    (second := fun position => (.ok position : Except ε Nat))
    (fun position _ _ mine theirs => by cases theirs; exact along position _ mine) value same
    (Round.rename_ok value)

/-- **The action that projection gives a group means the joint action**, at a reader. -/
theorem actionMeaning_local (bench : Bench I) (indices : List Nat) {names : GroupLevels}
    {joint held : List (Val I.carrier)} (along : Along names.position joint held)
    {action given : Action} (same : action.local names = .ok given) :
    actionMeaning bench indices held given = actionMeaning bench indices joint action := by
  cases action with
  | compute type value =>
    obtain ⟨renamed, found, rfl⟩ := Except.map_eq_ok.mp same
    simp only [actionMeaning, evalExpression_rename _ _ _ along found]
  | call type slot naturals arguments =>
    obtain ⟨places, found, rfl⟩ := Except.map_eq_ok.mp same
    simp only [actionMeaning, callMeaning, valuesAt_rename along found]

/-- The same at a group that runs. -/
theorem placeAction_local (place : LocalPlace I) (indices : List Nat) {names : GroupLevels}
    {joint held : List (Val I.carrier)} (along : Along names.position joint held)
    {action given : Action} (same : action.local names = .ok given) :
    place.action indices held given =
      (match action with
        | .compute _ value =>
          orEnd (evalExpression I place.environment place.naturals indices joint value)
        | .call _ slot naturals arguments =>
          callMeaning place.environment place.naturals indices joint slot naturals arguments) := by
  cases action with
  | compute type value =>
    obtain ⟨renamed, found, rfl⟩ := Except.map_eq_ok.mp same
    simp only [LocalPlace.action, evalExpression_rename _ _ _ along found]
  | call type slot naturals arguments =>
    obtain ⟨places, found, rfl⟩ := Except.map_eq_ok.mp same
    simp only [LocalPlace.action, callMeaning, valuesAt_rename along found]

/-- **Two groups of one joint action compute one value**: the actions that projection gives a
reader and a running group, each at its own values, have one meaning where the reader's bench and
the group's place have one environment and the same naturals. -/
theorem action_same (place : LocalPlace I) (bench : Bench I) (indices : List Nat)
    (environment : place.environment = bench.environment)
    (naturals : place.naturals = bench.naturals)
    {group reader : GroupLevels} {joint live shown : List (Val I.carrier)}
    (lives : Along group.position joint live) (shows : Along reader.position joint shown)
    {action mine theirs : Action} (first : action.local group = .ok mine)
    (second : action.local reader = .ok theirs) :
    place.action indices live mine = actionMeaning bench indices shown theirs := by
  rw [placeAction_local place indices lives first, actionMeaning_local bench indices shows second,
    environment, naturals]
  cases action <;> rfl

/-! ## The values of a group along a scope that grows -/

/-- **A group holds the joint values at its levels**: as many values as its depth, and at the
position of each joint value that it holds, that value. -/
def Holds (names : GroupLevels) (joint held : List α) : Prop :=
  held.length = names.depth ∧ ∀ position level : Nat, names.levels[position]? = some (some level) →
    level < names.depth ∧ held[names.depth - 1 - level]? = joint[position]?

theorem Holds.along {names : GroupLevels} {joint held : List α} (holds : Holds names joint held) :
    Along names.position joint held := by
  intro position renamed found
  unfold GroupLevels.position at found
  split at found
  · next level stands =>
    cases found
    exact (holds.2 position level stands).2
  · cases found

/-- No value yet. -/
theorem Holds.empty : Holds (α := α) ⟨[], 0⟩ [] [] :=
  ⟨rfl, fun position level stands => by simp at stands⟩

/-- A value that the group holds too. -/
theorem Holds.held {names : GroupLevels} {joint held : List α} (holds : Holds names joint held)
    (value : α) : Holds (names.bind true) (value :: joint) (value :: held) := by
  refine ⟨by simp [GroupLevels.bind, holds.1], fun position level stands => ?_⟩
  simp only [GroupLevels.bind, ite_true] at stands ⊢
  cases position with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at stands
    subst stands
    exact ⟨Nat.lt_succ_self _, by simp⟩
  | succ position =>
    simp only [List.getElem?_cons_succ] at stands
    obtain ⟨below, same⟩ := holds.2 position level stands
    refine ⟨Nat.lt_succ_of_lt below, ?_⟩
    have place : names.depth + 1 - 1 - level = (names.depth - 1 - level) + 1 := by omega
    rw [place, List.getElem?_cons_succ, List.getElem?_cons_succ]
    exact same

/-- A value that the group does not hold. -/
theorem Holds.other {names : GroupLevels} {joint held : List α} (holds : Holds names joint held)
    (value : α) : Holds (names.bind false) (value :: joint) held := by
  refine ⟨by simp [GroupLevels.bind, holds.1], fun position level stands => ?_⟩
  simp only [GroupLevels.bind, Bool.false_eq_true, ite_false] at stands ⊢
  cases position with
  | zero => simp at stands
  | succ position =>
    simp only [List.getElem?_cons_succ] at stands ⊢
    exact holds.2 position level stands

end

end Demonstrandum.Source.Law
