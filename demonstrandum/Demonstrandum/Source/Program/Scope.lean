module

public import Demonstrandum.Source.Meaning

/-!
# The values of code and of a group at a scope

The live code of a group binds more values than the group holds: the tuple that a call or a
loop gives, the tuple of a round's wire, the value of a send. The scope of the code
(`Quod.Datum.CodeScope`) says, for each value of the group, the level of the code's value that
it is, and likewise for the values on the wire of the block so far. This module states that
relation between the two lists of values (`Tied`) and how each move of the scope keeps it.
-/

namespace Demonstrandum.Source

open Quod.Datum

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-! ## Values at positions -/

/-- As many values as positions. -/
theorem valuesAt_length {α : Type} (values : List α) :
    (positions : List Nat) → (found : List α) → valuesAt values positions = some found →
    found.length = positions.length
  | [], found, same => by cases same; rfl
  | position :: rest, found, same => by
    rw [valuesAt] at same
    split at same
    · rename_i value others _ inner
      cases same
      simp [valuesAt_length values rest others inner]
    · cases same

theorem valuesAt_succ {α : Type} (value : α) (values : List α) : (positions : List Nat) →
    valuesAt (value :: values) (positions.map (· + 1)) = valuesAt values positions
  | [] => rfl
  | position :: rest => by
    simp only [List.map_cons, valuesAt, List.getElem?_cons_succ, valuesAt_succ value values rest]

/-- Positions inside a list have values. -/
theorem valuesAt_inside {α : Type} {values : List α} : (positions : List Nat) →
    (∀ position ∈ positions, position < values.length) →
    ∃ found, valuesAt values positions = some found
  | [], _ => ⟨[], rfl⟩
  | position :: rest, inside => by
    obtain ⟨others, later⟩ := valuesAt_inside rest fun position member =>
      inside position (List.mem_cons_of_mem _ member)
    have here := List.getElem?_eq_getElem (inside position List.mem_cons_self)
    exact ⟨values[position]'(inside position List.mem_cons_self) :: others, by
      simp only [valuesAt, here, later]⟩

theorem mapM_some_length {α β : Type} (f : α → Option β) :
    (items : List α) → (found : List β) → items.mapM f = some found → found.length = items.length
  | [], found, mapped => by cases mapped; rfl
  | item :: rest, found, mapped => by
    rw [List.mapM_cons] at mapped
    cases first : f item with
    | none => rw [first] at mapped; cases mapped
    | some value =>
      cases others : rest.mapM f with
      | none => rw [first, others] at mapped; cases mapped
      | some values =>
        rw [first, others] at mapped
        obtain rfl : value :: values = found := Option.some.inj mapped
        simp [mapM_some_length f rest values others]

theorem mapM_map_except {ε α β γ : Type} (f : α → β) (g : β → Except ε γ) :
    (items : List α) → (items.map f).mapM g = items.mapM fun item => g (f item)
  | [] => rfl
  | item :: rest => by
    rw [List.map_cons, List.mapM_cons, List.mapM_cons, mapM_map_except f g rest]

/-- What is made from each item of a list is at the item's position, and they are as many. -/
theorem mapM_ok_at {ε α β : Type} {make : α → Except ε β} :
    (items : List α) → (made : List β) → items.mapM make = .ok made →
    made.length = items.length ∧
      ∀ (index : Nat) (item : α), items[index]? = some item →
        ∃ value : β, made[index]? = some value ∧ make item = .ok value
  | [], made, mapped => by
    cases mapped
    exact ⟨rfl, fun index item found => by simp at found⟩
  | first :: rest, made, mapped => by
    rw [List.mapM_cons] at mapped
    cases head : make first with
    | error _ => rw [head] at mapped; cases mapped
    | ok value =>
      cases others : rest.mapM make with
      | error _ => rw [head, others] at mapped; cases mapped
      | ok values =>
        rw [head, others] at mapped
        cases mapped
        obtain ⟨counted, each⟩ := mapM_ok_at rest values others
        refine ⟨by rw [List.length_cons, List.length_cons, counted], fun index item found => ?_⟩
        cases index with
        | zero =>
          rw [List.getElem?_cons_zero] at found
          cases found
          exact ⟨value, rfl, head⟩
        | succ index => exact each index item found

/-! ## The code's values and a group's values -/

/-- The code's value at a level. -/
def atLevel (values : List (Val I.carrier)) (level : Nat) : Option (Val I.carrier) :=
  values.reverse[level]?

theorem atLevel_cons (value : Val I.carrier) (values : List (Val I.carrier)) {level : Nat}
    (below : level < values.length) : atLevel (value :: values) level = atLevel values level := by
  simp [atLevel, List.getElem?_append_left, below]

theorem atLevel_top (value : Val I.carrier) (values : List (Val I.carrier)) :
    atLevel (value :: values) values.length = some value := by
  simp [atLevel]

theorem atLevel_some {values : List (Val I.carrier)} {level : Nat} {value : Val I.carrier}
    (found : atLevel values level = some value) : level < values.length := by
  unfold atLevel at found
  obtain ⟨within, _⟩ := List.getElem?_eq_some_iff.mp found
  simpa using within

theorem atLevel_position {values : List (Val I.carrier)} {level : Nat}
    (below : level < values.length) :
    values[values.length - 1 - level]? = atLevel values level := by
  unfold atLevel
  rw [List.getElem?_reverse below]

theorem atLevel_append (front values : List (Val I.carrier)) {level : Nat}
    (below : level < values.length) : atLevel (front ++ values) level = atLevel values level := by
  simp [atLevel, List.getElem?_append_left, below]

/-- The values of the code and of a group at a scope: the code holds as many values as the
scope counts, the group's values are the code's at the levels of the context, and the wire of
the block so far is the code's values at the levels of the wire. -/
structure Tied (scope : CodeScope) (values held wired : List (Val I.carrier)) : Prop where
  depth : values.length = scope.depth
  held : scope.context.map (atLevel values) = held.map some
  wire : scope.wire.reverse.map (atLevel values) = wired.map some

namespace Tied

variable {scope : CodeScope} {values held wired : List (Val I.carrier)}

theorem below (tied : Tied scope values held wired) {level : Nat}
    (within : level ∈ scope.context) : level < values.length := by
  have listed : atLevel values level ∈ held.map some :=
    tied.held ▸ List.mem_map_of_mem within
  obtain ⟨value, _, same⟩ := List.mem_map.mp listed
  exact atLevel_some same.symm

theorem wireBelow (tied : Tied scope values held wired) {level : Nat}
    (within : level ∈ scope.wire) : level < values.length := by
  have listed : atLevel values level ∈ wired.map some :=
    tied.wire ▸ List.mem_map_of_mem (List.mem_reverse.mpr within)
  obtain ⟨value, _, same⟩ := List.mem_map.mp listed
  exact atLevel_some same.symm

theorem extra (tied : Tied scope values held wired) (value : Val I.carrier) :
    Tied scope.extra (value :: values) held wired where
  depth := by simp [CodeScope.extra, tied.depth]
  held := by
    rw [← tied.held]
    exact List.map_congr_left fun level within => atLevel_cons value values (tied.below within)
  wire := by
    rw [← tied.wire]
    exact List.map_congr_left fun level within =>
      atLevel_cons value values (tied.wireBelow (List.mem_reverse.mp within))

theorem bind (tied : Tied scope values held wired) (value : Val I.carrier) :
    Tied scope.bind (value :: values) (value :: held) wired where
  depth := by simp [CodeScope.bind, tied.depth]
  held := by
    have rest := (tied.extra value).held
    simp only [CodeScope.extra] at rest
    simp only [CodeScope.bind, List.map_cons, rest, ← tied.depth, atLevel_top]
  wire := (tied.extra value).wire

theorem bindAt (tied : Tied scope values held wired) {level : Nat} {value : Val I.carrier}
    (found : atLevel values level = some value) :
    Tied (scope.bindAt level) values (value :: held) wired where
  depth := tied.depth
  held := by simp only [CodeScope.bindAt, List.map_cons, found, tied.held]
  wire := tied.wire

theorem onWire (tied : Tied scope values held wired) {level : Nat} {value : Val I.carrier}
    (found : atLevel values level = some value) :
    Tied (scope.onWire level) values held (wired ++ [value]) where
  depth := tied.depth
  held := tied.held
  wire := by
    simp only [CodeScope.onWire, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      found, tied.wire]

/-- A value of the group is the code's value at its level. -/
theorem level (tied : Tied scope values held wired) {position level : Nat}
    (found : scope.level position = .ok level) :
    ∃ value, held[position]? = some value ∧ atLevel values level = some value := by
  unfold CodeScope.level at found
  split at found
  · rename_i listed same
    cases found
    have at_ : (scope.context.map (atLevel values))[position]? = some (atLevel values level) := by
      rw [List.getElem?_map, same]; rfl
    rw [tied.held, List.getElem?_map] at at_
    cases here : held[position]? with
    | none => rw [here] at at_; cases at_
    | some value =>
      rw [here] at at_
      exact ⟨value, rfl, (Option.some.inj at_).symm⟩
  · cases found

/-- A value of the group is the code's value at its position. -/
theorem position (tied : Tied scope values held wired) {position place : Nat}
    (found : scope.position position = .ok place) :
    ∃ value, held[position]? = some value ∧ values[place]? = some value := by
  unfold CodeScope.position at found
  cases leveled : scope.level position with
  | error _ => rw [leveled] at found; cases found
  | ok level =>
    rw [leveled] at found
    cases found
    obtain ⟨value, here, there⟩ := tied.level leveled
    refine ⟨value, here, ?_⟩
    rw [CodeScope.at, ← tied.depth, atLevel_position (atLevel_some there), there]

/-- The values of the group at positions are the code's values at the places of the
positions. -/
theorem found (tied : Tied scope values held wired) :
    (positions places : List Nat) → positions.mapM scope.position = .ok places →
    ∃ found, valuesAt held positions = some found ∧ valuesAt values places = some found
  | [], places, mapped => by
    cases mapped
    exact ⟨[], rfl, rfl⟩
  | position :: rest, places, mapped => by
    rw [List.mapM_cons] at mapped
    cases first : scope.position position with
    | error _ => rw [first] at mapped; cases mapped
    | ok place =>
      cases others : rest.mapM scope.position with
      | error _ => rw [first, others] at mapped; cases mapped
      | ok more =>
        rw [first, others] at mapped
        obtain rfl : place :: more = places := Except.ok.inj mapped
        obtain ⟨value, here, there⟩ := tied.position first
        obtain ⟨found, heldAt, valuesAt⟩ := tied.found rest more others
        exact ⟨value :: found, by simp only [Demonstrandum.valuesAt, here, heldAt],
          by simp only [Demonstrandum.valuesAt, there, valuesAt]⟩

theorem sites {scope : CodeScope} {values held wired : List (Val I.carrier)}
    (tied : Tied scope values held wired) (sites : Array CallSite) :
    Tied { scope with sites } values held wired :=
  ⟨tied.depth, tied.held, tied.wire⟩

/-- The values at the start of an arm are tied whatever the call sites are. -/
theorem arm {payload : Nat} (sites : Array CallSite)
    (tied : Tied (if payload == 0 then scope else scope.bind) values held wired) :
    Tied (if payload == 0 then { scope with sites := sites }
      else ({ scope with sites := sites } : CodeScope).bind) values held wired := by
  cases decided : payload == 0
  · rw [decided] at tied
    exact ⟨tied.depth, tied.held, tied.wire⟩
  · rw [decided] at tied
    exact ⟨tied.depth, tied.held, tied.wire⟩

end Tied

/-- **The values at the start of a view's code**: the code's parameters are the group's
values, the claim first. -/
theorem Tied.start (values : List (Val I.carrier)) :
    Tied (CodeScope.start values.length) values.reverse values.reverse [] where
  depth := by simp [CodeScope.start]
  held := by
    have all : (List.range values.length).map (atLevel values.reverse) = values.map some := by
      apply List.ext_getElem?
      intro position
      by_cases within : position < values.length <;> simp [atLevel, within]
    simp only [CodeScope.start, List.map_reverse, all]
  wire := rfl

/-! ## Positions of the code -/

theorem mapM_position (scope : CodeScope) : (positions levels : List Nat) →
    positions.mapM scope.level = .ok levels →
    positions.mapM scope.position = .ok (levels.map scope.at)
  | [], levels, mapped => by cases mapped; rfl
  | position :: rest, levels, mapped => by
    rw [List.mapM_cons] at mapped ⊢
    cases first : scope.level position with
    | error _ => rw [first] at mapped; cases mapped
    | ok level =>
      cases others : rest.mapM scope.level with
      | error _ => rw [first, others] at mapped; cases mapped
      | ok more =>
        rw [first, others] at mapped
        obtain rfl : level :: more = levels := Except.ok.inj mapped
        rw [mapM_position scope rest more others, CodeScope.position, first]
        rfl

/-- The values at the places of levels that hold values. -/
theorem valuesAt_levels (scope : CodeScope) (values : List (Val I.carrier))
    (depth : values.length = scope.depth) : (levels : List Nat) → (found : List (Val I.carrier)) →
    levels.map (atLevel values) = found.map some →
    valuesAt values (levels.map scope.at) = some found
  | [], [], _ => rfl
  | [], _ :: _, same => by cases same
  | _ :: _, [], same => by cases same
  | level :: rest, value :: others, same => by
    rw [List.map_cons, List.map_cons] at same
    obtain ⟨first, more⟩ := List.cons.inj same
    have here : values[scope.at level]? = some value := by
      rw [CodeScope.at, ← depth, atLevel_position (atLevel_some first), first]
    simp only [List.map_cons, valuesAt, here, valuesAt_levels scope values depth rest others more]

namespace Tied

variable {scope : CodeScope} {values held wired : List (Val I.carrier)}

/-- The values on the wire are the code's values at the positions of the wire. -/
theorem onWires (tied : Tied scope values held wired) :
    valuesAt values scope.wirePositions = some wired :=
  valuesAt_levels scope values tied.depth _ _ tied.wire

/-- A block starts with nothing on its wire. -/
theorem block (tied : Tied scope values held wired) :
    Tied { scope with wire := [] } values held [] :=
  ⟨tied.depth, tied.held, rfl⟩

/-- Values bound one after another. -/
theorem binds {α : Type} : {scope : CodeScope} → {values held : List (Val I.carrier)} →
    Tied scope values held wired → (over : List α) → (items : List (Val I.carrier)) →
    items.length = over.length →
    Tied (over.foldl (fun (inner : CodeScope) _ => inner.bind) scope) (items.reverse ++ values)
      (items.reverse ++ held) wired
  | _, _, _, tied, [], [], _ => by simpa using tied
  | _, _, _, _, [], _ :: _, same => by simp at same
  | _, _, _, _, _ :: _, [], same => by simp at same
  | _, _, _, tied, _ :: over, item :: items, same => by
    simpa [List.reverse_cons, List.append_assoc] using
      (tied.bind item).binds over items (by simpa using same)

end Tied

theorem foldl_bind_sites {α : Type} : (over : List α) → (scope : CodeScope) →
    (over.foldl (fun (inner : CodeScope) _ => inner.bind) scope).sites = scope.sites
  | [], _ => rfl
  | _ :: rest, scope => foldl_bind_sites rest scope.bind

end

end Demonstrandum.Source
