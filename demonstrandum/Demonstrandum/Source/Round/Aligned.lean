module

public import Quod.Description.Local

/-!
# What two groups hold of the same values

The projection of a description gives each group its own positions: a group names a value of
the joint environment by its place among the values that the group holds
(`Quod.Datum.GroupLevels`). So the view of a group of roles and the view of no role write the same
computation with different positions, and what makes them the same computation is that the two
groups hold the same value wherever both hold one.

`Round.Aligned` says this of two groups with the values that they hold, of every value that the
second group holds. It is kept by a value that both come to hold (`Aligned.push`), by one that
the first alone comes to hold (`Aligned.keep`) and by one that neither does (`Aligned.skip`),
which are the three ways a step of a description of a round binds a value. A loop brings the values
that it carries into scope in their order (`Aligned.keepInOrder`). A position that both
have is then of the same value (`Aligned.position`).

The joint environment is the case of a group that holds every value (`Round.wholeLevels`), with
the types of the values in the place of the values: so the types that the check of a description
gave are the types of what a group holds, by the same statement.
-/

namespace Demonstrandum.Source.Round

open Quod.Datum

@[expose] public section

/-- The value that a group holds of a value of the joint environment, among its values, the latest
first. None where the group does not hold it. -/
def valueAt {α : Type} (names : GroupLevels) (held : List α) (joint : Nat) : Option α :=
  match names.levels[joint]? with
  | some (some level) => held.reverse[level]?
  | _ => none

/-- **A group holds what everyone holds.** `held` are the values of a group of roles where the
projection of its view stands at `names`, and `shown` those of the view of no role where its
projection stands at `everyone`. Each has as many values as its projection counts, and of every
value of the joint environment that everyone holds, the two hold the same value. -/
structure Aligned {α : Type} (names : GroupLevels) (held : List α) (everyone : GroupLevels)
    (shown : List α) : Prop where
  deep : held.length = names.depth
  shallow : shown.length = everyone.depth
  below : ∀ (joint level : Nat), names.levels[joint]? = some (some level) → level < names.depth
  within : ∀ (joint level : Nat), everyone.levels[joint]? = some (some level) →
    level < everyone.depth
  same : ∀ (joint level : Nat), everyone.levels[joint]? = some (some level) →
    valueAt names held joint = shown.reverse[level]?

/-- Where the projection stands for a group that holds every one of `count` values. -/
def wholeLevels (count : Nat) : GroupLevels :=
  ⟨(List.range count).reverse.map some, count⟩

end

public section

variable {α : Type} {names everyone : GroupLevels} {held shown : List α}

/-! ## Positions -/

/-- The position of a value that a group holds counts from its latest value. -/
theorem position_ok {joint position : Nat} :
    names.position joint = .ok position ↔
      ∃ level, names.levels[joint]? = some (some level) ∧ position = names.depth - 1 - level := by
  unfold GroupLevels.position
  split
  · rename_i level found
    constructor
    · intro same
      exact ⟨level, found, (Except.ok.inj same).symm⟩
    · rintro ⟨other, there, rfl⟩
      rw [found] at there
      cases there
      rfl
  · rename_i absent
    constructor
    · intro same
      cases same
    · rintro ⟨level, there, -⟩
      exact absurd there (absent level)

/-- The value of a group at the position of a value that it holds. -/
theorem valueAt_position (deep : held.length = names.depth)
    (below : ∀ (joint level : Nat), names.levels[joint]? = some (some level) → level < names.depth)
    {joint position : Nat} (found : names.position joint = .ok position) :
    valueAt names held joint = held[position]? ∧ position < held.length := by
  obtain ⟨level, there, rfl⟩ := position_ok.mp found
  have inside := below joint level there
  refine ⟨?_, by omega⟩
  unfold valueAt
  rw [there]
  dsimp only
  rw [List.getElem?_reverse (by omega), deep]

/-! ## A value that a step binds -/

theorem valueAt_bind_succ (deep : held.length = names.depth)
    (below : ∀ (joint level : Nat), names.levels[joint]? = some (some level) → level < names.depth)
    (value : α) (joint : Nat) :
    valueAt (names.bind true) (value :: held) (joint + 1) = valueAt names held joint := by
  change (match (some names.depth :: names.levels)[joint + 1]? with
    | some (some level) => (value :: held).reverse[level]?
    | _ => none) = valueAt names held joint
  unfold valueAt
  rw [List.getElem?_cons_succ]
  cases found : names.levels[joint]? with
  | none => rfl
  | some entry =>
    cases entry with
    | none => rfl
    | some level =>
      have inside := below joint level found
      dsimp only
      rw [List.reverse_cons, List.getElem?_append_left (by simpa [deep] using inside)]

theorem valueAt_bind_zero (deep : held.length = names.depth) (value : α) :
    valueAt (names.bind true) (value :: held) 0 = some value := by
  change (value :: held).reverse[names.depth]? = some value
  rw [List.reverse_cons, List.getElem?_append_right (by simp [deep])]
  simp [deep]

theorem valueAt_skip_succ (joint : Nat) :
    valueAt (names.bind false) held (joint + 1) = valueAt names held joint := rfl

/-- No group holds anything before the first value. -/
theorem Aligned.nil : Aligned (α := α) ⟨[], 0⟩ [] ⟨[], 0⟩ [] where
  deep := rfl
  shallow := rfl
  below _ _ found := by simp at found
  within _ _ found := by simp at found
  same _ _ found := by simp at found

/-- **A value that both groups come to hold.** -/
theorem Aligned.push (aligned : Aligned names held everyone shown) (value : α) :
    Aligned (names.bind true) (value :: held) (everyone.bind true) (value :: shown) where
  deep := congrArg (· + 1) aligned.deep
  shallow := congrArg (· + 1) aligned.shallow
  below joint level found := by
    change (some names.depth :: names.levels)[joint]? = some (some level) at found
    change level < names.depth + 1
    cases joint with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      omega
    | succ joint =>
      rw [List.getElem?_cons_succ] at found
      exact Nat.lt_succ_of_lt (aligned.below joint level found)
  within joint level found := by
    change (some everyone.depth :: everyone.levels)[joint]? = some (some level) at found
    change level < everyone.depth + 1
    cases joint with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      omega
    | succ joint =>
      rw [List.getElem?_cons_succ] at found
      exact Nat.lt_succ_of_lt (aligned.within joint level found)
  same joint level found := by
    change (some everyone.depth :: everyone.levels)[joint]? = some (some level) at found
    cases joint with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst found
      rw [valueAt_bind_zero aligned.deep, List.reverse_cons,
        List.getElem?_append_right (by simp [aligned.shallow])]
      simp [aligned.shallow]
    | succ joint =>
      rw [List.getElem?_cons_succ] at found
      have inside := aligned.within joint level found
      rw [valueAt_bind_succ aligned.deep aligned.below, aligned.same joint level found,
        List.reverse_cons, List.getElem?_append_left (by simpa [aligned.shallow] using inside)]

/-- **A value that the first group alone comes to hold.** -/
theorem Aligned.keep (aligned : Aligned names held everyone shown) (value : α) :
    Aligned (names.bind true) (value :: held) (everyone.bind false) shown where
  deep := congrArg (· + 1) aligned.deep
  shallow := aligned.shallow
  below := (aligned.push value).below
  within joint level found := by
    change (none :: everyone.levels)[joint]? = some (some level) at found
    cases joint with
    | zero => simp at found
    | succ joint =>
      rw [List.getElem?_cons_succ] at found
      exact aligned.within joint level found
  same joint level found := by
    change (none :: everyone.levels)[joint]? = some (some level) at found
    cases joint with
    | zero => simp at found
    | succ joint =>
      rw [List.getElem?_cons_succ] at found
      rw [valueAt_bind_succ aligned.deep aligned.below, aligned.same joint level found]

/-- **A value that neither group comes to hold.** -/
theorem Aligned.skip (aligned : Aligned names held everyone shown) :
    Aligned (names.bind false) held (everyone.bind false) shown where
  deep := aligned.deep
  shallow := aligned.shallow
  below joint level found := by
    change (none :: names.levels)[joint]? = some (some level) at found
    cases joint with
    | zero => simp at found
    | succ joint =>
      rw [List.getElem?_cons_succ] at found
      exact aligned.below joint level found
  within joint level found := by
    change (none :: everyone.levels)[joint]? = some (some level) at found
    cases joint with
    | zero => simp at found
    | succ joint =>
      rw [List.getElem?_cons_succ] at found
      exact aligned.within joint level found
  same joint level found := by
    change (none :: everyone.levels)[joint]? = some (some level) at found
    cases joint with
    | zero => simp at found
    | succ joint =>
      rw [List.getElem?_cons_succ] at found
      rw [valueAt_skip_succ, aligned.same joint level found]

/-- **Values that neither group comes to hold.** -/
theorem Aligned.skipAll (aligned : Aligned names held everyone shown) (has : Nat → Bool) :
    (bounds : List Bound) → (∀ bound ∈ bounds, bound.holders.heldBy has = false) →
    (∀ bound ∈ bounds, bound.holders.heldBy ([] : List Nat).contains = false) →
    Aligned (names.bindAll has bounds) held
      (everyone.bindAll ([] : List Nat).contains bounds) shown
  | [], _, _ => aligned
  | bound :: rest, mine, theirs => by
    have others := Aligned.skipAll aligned has rest
      (fun other member => mine other (List.mem_cons_of_mem _ member))
      (fun other member => theirs other (List.mem_cons_of_mem _ member))
    change Aligned ((names.bindAll has rest).bind (bound.holders.heldBy has)) held
      ((everyone.bindAll ([] : List Nat).contains rest).bind
        (bound.holders.heldBy ([] : List Nat).contains)) shown
    rw [mine bound (.head _), theirs bound (.head _)]
    exact others.skip

/-- **Values of which the second group comes to hold none**: the first comes to hold those that
it has a role of, each its own. So the roles that speak start with a witness each. -/
theorem Aligned.keepEach (aligned : Aligned names held everyone shown) (has : Nat → Bool) :
    (bounds : List Bound) → (values : List α) →
    values.length = (bounds.filter (·.holders.heldBy has)).length →
    (∀ bound ∈ bounds, bound.holders.heldBy ([] : List Nat).contains = false) →
    Aligned (names.bindAll has bounds) (values ++ held)
      (everyone.bindAll ([] : List Nat).contains bounds) shown
  | [], values, counted, _ => by
    obtain rfl := List.eq_nil_of_length_eq_zero counted
    exact aligned
  | bound :: rest, values, counted, theirs => by
    have unseen := fun other member => theirs other (List.mem_cons_of_mem _ member)
    change Aligned ((names.bindAll has rest).bind (bound.holders.heldBy has)) _
      ((everyone.bindAll ([] : List Nat).contains rest).bind
        (bound.holders.heldBy ([] : List Nat).contains)) shown
    rw [theirs bound (.head _)]
    cases own : bound.holders.heldBy has with
    | false =>
      rw [List.filter_cons_of_neg (by simp [own])] at counted
      exact (Aligned.keepEach aligned has rest values counted unseen).skip
    | true =>
      rw [List.filter_cons_of_pos (by simp [own]), List.length_cons] at counted
      cases values with
      | nil => cases counted
      | cons value values =>
        exact (Aligned.keepEach aligned has rest values (Nat.succ.inj counted) unseen).keep value

/-- **Values that come into scope one after another, of which the second group comes to hold
none**: the first comes to hold those that it has, each its own. So a round of a loop starts, with
the values that the loop carries. -/
theorem Aligned.keepInOrder {β : Type} (first second : β → Bool) : (items : List β) →
    ∀ {names everyone : GroupLevels} {held : List α}, Aligned names held everyone shown →
    ∀ values : List α, values.length = (items.filter first).length →
    (∀ item ∈ items, second item = false) →
    Aligned (items.foldl (fun inner item => inner.bind (first item)) names)
      (values.reverse ++ held)
      (items.foldl (fun inner item => inner.bind (second item)) everyone) shown
  | [], _, _, _, aligned, values, counted, _ => by
    obtain rfl := List.eq_nil_of_length_eq_zero counted
    exact aligned
  | item :: rest, _, _, _, aligned, values, counted, unseen => by
    have later := fun other member => unseen other (List.mem_cons_of_mem _ member)
    rw [List.foldl_cons, List.foldl_cons, unseen item (.head _)]
    cases own : first item with
    | false =>
      rw [List.filter_cons_of_neg (by simp [own])] at counted
      exact Aligned.keepInOrder first second rest aligned.skip values counted later
    | true =>
      rw [List.filter_cons_of_pos (by simp [own]), List.length_cons] at counted
      cases values with
      | nil => cases counted
      | cons value values =>
        rw [List.reverse_cons, List.append_assoc]
        exact Aligned.keepInOrder first second rest (aligned.keep value) values
          (Nat.succ.inj counted) later

/-! ## A position that both groups have -/

/-- **A position that both groups have is of the same value.** -/
theorem Aligned.position (aligned : Aligned names held everyone shown) {joint mine theirs : Nat}
    (first : names.position joint = .ok mine) (second : everyone.position joint = .ok theirs) :
    held[mine]? = shown[theirs]? := by
  obtain ⟨level, there, rfl⟩ := position_ok.mp second
  have inside := aligned.within joint level there
  rw [← (valueAt_position aligned.deep aligned.below first).1, aligned.same joint level there,
    List.getElem?_reverse (by have := aligned.shallow; omega), aligned.shallow]

/-- A position that the first group has is of a value that it holds. -/
theorem Aligned.found (aligned : Aligned names held everyone shown) {joint mine : Nat}
    (first : names.position joint = .ok mine) : mine < held.length :=
  (valueAt_position aligned.deep aligned.below first).2

/-- A position that the second group has is of a value that it holds. -/
theorem Aligned.shownAt (aligned : Aligned names held everyone shown) {joint theirs : Nat}
    (second : everyone.position joint = .ok theirs) : theirs < shown.length := by
  obtain ⟨level, there, rfl⟩ := position_ok.mp second
  have inside := aligned.within joint level there
  have := aligned.shallow
  omega

/-! ## The group that holds every value -/

theorem wholeLevels_bind (count : Nat) :
    (wholeLevels count).bind true = wholeLevels (count + 1) := by
  simp [wholeLevels, GroupLevels.bind, List.range_succ]

/-- The group that holds every value names each by its own position. -/
theorem wholeLevels_position {count joint : Nat} (inside : joint < count) :
    (wholeLevels count).position joint = .ok joint := by
  refine position_ok.mpr ⟨count - 1 - joint, ?_, ?_⟩
  · simp [wholeLevels, inside]
  · change joint = count - 1 - (count - 1 - joint)
    omega

/-- A value that the second group comes to hold, of the joint environment. -/
theorem Aligned.wholePush {context : List α}
    (aligned : Aligned (wholeLevels context.length) context everyone shown) (value : α) :
    Aligned (wholeLevels (value :: context).length) (value :: context) (everyone.bind true)
      (value :: shown) := by
  rw [List.length_cons, ← wholeLevels_bind]
  exact aligned.push value

/-- **Values of the joint environment**, of which a group comes to hold those that it has a role
of. -/
theorem Aligned.wholeEach {context : List α}
    (aligned : Aligned (wholeLevels context.length) context everyone shown) (has : Nat → Bool)
    (read : Bound → α) : (bounds : List Bound) →
    Aligned (wholeLevels (bounds.map read ++ context).length) (bounds.map read ++ context)
      (everyone.bindAll has bounds)
      ((bounds.filter (·.holders.heldBy has)).map read ++ shown)
  | [] => aligned
  | bound :: rest => by
    have others := Aligned.wholeEach aligned has read rest
    change Aligned (wholeLevels (read bound :: (rest.map read ++ context)).length)
      (read bound :: (rest.map read ++ context))
      ((everyone.bindAll has rest).bind (bound.holders.heldBy has)) _
    cases own : bound.holders.heldBy has with
    | false =>
      rw [List.filter_cons_of_neg (by simp [own]), List.length_cons, ← wholeLevels_bind]
      exact others.keep (read bound)
    | true =>
      rw [List.filter_cons_of_pos (by simp [own])]
      exact others.wholePush (read bound)

/-- Values of the joint environment of which a group comes to hold none. -/
theorem Aligned.wholeSkip {context : List α}
    (aligned : Aligned (wholeLevels context.length) context everyone shown) (has : Nat → Bool)
    (read : Bound → α) (bounds : List Bound)
    (unheld : ∀ bound ∈ bounds, bound.holders.heldBy has = false) :
    Aligned (wholeLevels (bounds.map read ++ context).length) (bounds.map read ++ context)
      (everyone.bindAll has bounds) shown := by
  have none : bounds.filter (·.holders.heldBy has) = [] :=
    List.filter_eq_nil_iff.mpr fun bound member => by simp [unheld bound member]
  simpa only [none, List.map_nil, List.nil_append] using aligned.wholeEach has read bounds

/-- **A position of the second group is of the value of the joint environment that it names.** -/
theorem Aligned.wholePosition {context : List α}
    (aligned : Aligned (wholeLevels context.length) context everyone shown) {joint theirs : Nat}
    (second : everyone.position joint = .ok theirs) : context[joint]? = shown[theirs]? := by
  by_cases scope : joint < context.length
  · exact aligned.position (wholeLevels_position scope) second
  · obtain ⟨level, there, rfl⟩ := position_ok.mp second
    have inside := aligned.within joint level there
    have same := aligned.same joint level there
    have absent : valueAt (wholeLevels context.length) context joint = none := by
      unfold valueAt wholeLevels
      rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt scope)]
    have present : level < shown.reverse.length := by simpa [aligned.shallow] using inside
    rw [absent, List.getElem?_eq_getElem present] at same
    cases same

end

end Demonstrandum.Source.Round
