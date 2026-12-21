module

public import Quod.Datum.Binders

/-!
# The two readings of code with binders

Code with binders is written once over any type of variables, and is read twice: at levels,
which gives its body, and at values, which gives its run. The two readings of one piece of code
are related (`Binders.Code.Related`): they have the same form, and where the one names a level
the other holds the value that the scope has at that level (`Binders.Names`). The relation is
stated of a scope, the values in scope from the latest back; a binder extends it by the value
bound.

For code written once over any type of variables the relation holds by its constructors with
nothing to say, each use of a variable being the variable:
`repeat (first | intro _ | exact rfl | constructor)` proves it.

Code that binds a variable for each item of a list (`Binders.Code.each`) is related by one
lemma (`Binders.Code.Related.each`): its items are paired, the statement formed from an item
relates what follows it at every scope that extends the scope, and what follows all of them is
related at the variables bound, which the levels from the scope's length on name
(`Binders.NamesAll.bound`, `Binders.bound_named`). A use of a variable bound before the list is
behind the list's variables (`Binders.Names.behind`), a use of a variable of the list at a rank
is `Binders.Names.getD`, a part of the list is a part of the pairing (`Binders.PairedAll.drop`,
`Binders.PairedAll.take`, `Binders.NamesAll.of_paired`), and arms generated from a list are
related arm by arm (`Binders.Code.RelatedArms.generated`). Where the statement of an item binds
values of its own before the one that it gives what follows, one more lemma relates the code
(`Binders.Code.Related.each_with_locals`): what follows a statement is related at every scope
that extends the scope by such values, and what follows all of them at every scope that extends
it, at levels that name the values given. `Binders.Code.Related.each` asks what follows all of
them at the one scope of the values given, so neither lemma is a case of the other.

Adequacy is stated of two related readings.
-/

namespace Quod.Datum.Binders

public section

/-- A level names a value among the values in scope. -/
@[expose] def Names {α : Type} (values : List α) (level : Nat) (value : α) : Prop :=
  values[distance values.length level]? = some value

/-- Levels name values among the values in scope, one by one. -/
inductive NamesAll {α : Type} (values : List α) : List Nat → List α → Prop
  | nil : NamesAll values [] []
  | cons {level value levels found} : Names values level value → NamesAll values levels found →
    NamesAll values (level :: levels) (value :: found)

theorem NamesAll.length_eq {α : Type} {values : List α} {levels : List Nat} {found : List α}
    (related : NamesAll values levels found) : levels.length = found.length := by
  induction related with
  | nil => rfl
  | cons _ _ rest => exact congrArg (· + 1) rest

/-- Two readings of an expression in a scope. -/
inductive Expression.Related {α : Type} (values : List α) : Expression Nat → Expression α → Prop
  | function {key statics levels found} : NamesAll values levels found →
    Expression.Related values (.function key statics levels) (.function key statics found)
  | natural {value} : Expression.Related values (.natural value) (.natural value)
  | boolean {value} : Expression.Related values (.boolean value) (.boolean value)
  | bytes {value} : Expression.Related values (.bytes value) (.bytes value)
  | tuple {levels found} : NamesAll values levels found →
    Expression.Related values (.tuple levels) (.tuple found)
  | project {level value position} : Names values level value →
    Expression.Related values (.project level position) (.project value position)
  | inject {level value position} : Names values level value →
    Expression.Related values (.inject position level) (.inject position value)
  | sequence {levels found} : NamesAll values levels found →
    Expression.Related values (.sequence levels) (.sequence found)
  | handleName {level value} : Names values level value →
    Expression.Related values (.handleName level) (.handleName value)
  | namedHandle {kind statics level value} : Names values level value →
    Expression.Related values (.namedHandle kind statics level) (.namedHandle kind statics value)

mutual

/-- Two readings of code in a scope, the values in scope from the latest back. -/
inductive Code.Related {α : Type} : List α → Code Nat → Code α → Prop
  | ret {values level value} :
    Names values level value → Code.Related values (.ret level) (.ret value)
  | compute {values type left right} {restLeft : Nat → Code Nat} {restRight : α → Code α} :
    Expression.Related values left right →
    (∀ bound, Code.Related (bound :: values) (restLeft values.length) (restRight bound)) →
    Code.Related values (.compute type left restLeft) (.compute type right restRight)
  | call {values type slot static levels found} {restLeft : Nat → Code Nat}
      {restRight : α → Code α} :
    NamesAll values levels found →
    (∀ bound, Code.Related (bound :: values) (restLeft values.length) (restRight bound)) →
    Code.Related values (.call type slot static levels restLeft)
      (.call type slot static found restRight)
  | op {values type key statics levels found} {restLeft : Nat → Code Nat}
      {restRight : α → Code α} :
    NamesAll values levels found →
    (∀ bound, Code.Related (bound :: values) (restLeft values.length) (restRight bound)) →
    Code.Related values (.op type key statics levels restLeft)
      (.op type key statics found restRight)
  | exit {values which} {restLeft : Nat → Code Nat} {restRight : α → Code α} :
    (∀ bound, Code.Related (bound :: values) (restLeft values.length) (restRight bound)) →
    Code.Related values (.exit which restLeft) (.exit which restRight)
  | branch {values type level value noLeft yesLeft noRight yesRight}
      {restLeft : Nat → Code Nat} {restRight : α → Code α} :
    Names values level value → Code.Related values noLeft noRight →
    Code.Related values yesLeft yesRight →
    (∀ bound, Code.Related (bound :: values) (restLeft values.length) (restRight bound)) →
    Code.Related values (.branch type level noLeft yesLeft restLeft)
      (.branch type value noRight yesRight restRight)
  | natural {values type level value armsLeft armsRight}
      {restLeft : Nat → Code Nat} {restRight : α → Code α} :
    Names values level value → Code.RelatedArms values armsLeft armsRight →
    (∀ bound, Code.Related (bound :: values) (restLeft values.length) (restRight bound)) →
    Code.Related values (.natural type level armsLeft restLeft)
      (.natural type value armsRight restRight)
  | cases {values type level value armsLeft armsRight}
      {restLeft : Nat → Code Nat} {restRight : α → Code α} :
    Names values level value → Code.RelatedCases values armsLeft armsRight →
    (∀ bound, Code.Related (bound :: values) (restLeft values.length) (restRight bound)) →
    Code.Related values (.cases type level armsLeft restLeft)
      (.cases type value armsRight restRight)
  | loop {values type bound state item initialLevel initial overLevels over}
      {bodyLeft : Nat → Round Nat} {bodyRight : α → Round α}
      {restLeft : Nat → Code Nat} {restRight : α → Code α} :
    Names values initialLevel initial → NamesAll values overLevels over →
    (∀ carried, Round.Related values carried overLevels.length
      (bodyLeft (values.length + overLevels.length)) (bodyRight carried)) →
    (∀ bound, Code.Related (bound :: values) (restLeft values.length) (restRight bound)) →
    Code.Related values (.loop type bound state initialLevel overLevels item bodyLeft restLeft)
      (.loop type bound state initial over item bodyRight restRight)
  | search {values type bound state result initialLevel initial overLevels over}
      {bodyLeft : Nat → Round Nat} {bodyRight : α → Round α}
      {restLeft : Nat → Code Nat} {restRight : α → Code α} :
    Names values initialLevel initial → NamesAll values overLevels over →
    (∀ carried, Round.Related values carried overLevels.length
      (bodyLeft (values.length + overLevels.length)) (bodyRight carried)) →
    (∀ bound, Code.Related (bound :: values) (restLeft values.length) (restRight bound)) →
    Code.Related values (.search type bound state initialLevel overLevels result bodyLeft restLeft)
      (.search type bound state initial over result bodyRight restRight)
  | under {values type package static levels found stateLevel state bodyLeft bodyRight}
      {restLeft : Nat → Code Nat} {restRight : α → Code α} :
    Code.Related values bodyLeft bodyRight → NamesAll values levels found →
    Names values stateLevel state →
    (∀ bound, Code.Related (bound :: values) (restLeft values.length) (restRight bound)) →
    Code.Related values (.under type bodyLeft package static levels stateLevel restLeft)
      (.under type bodyRight package static found state restRight)

/-- Arms of a branch on a natural, arm by arm. -/
inductive Code.RelatedArms {α : Type} : List α → List (Code Nat) → List (Code α) → Prop
  | nil {values} : Code.RelatedArms values [] []
  | cons {values left right lefts rights} : Code.Related values left right →
    Code.RelatedArms values lefts rights →
    Code.RelatedArms values (left :: lefts) (right :: rights)

/-- Arms of a branch on a variant, arm by arm, at every payload. -/
inductive Code.RelatedCases {α : Type} :
    List α → List (Nat → Code Nat) → List (α → Code α) → Prop
  | nil {values} : Code.RelatedCases values [] []
  | cons {values lefts rights} {left : Nat → Code Nat} {right : α → Code α} :
    (∀ payload, Code.Related (payload :: values) (left values.length) (right payload)) →
    Code.RelatedCases values lefts rights →
    Code.RelatedCases values (left :: lefts) (right :: rights)

/-- A round that binds `count` items, in a scope and at a carried value. -/
inductive Round.Related {α : Type} : List α → α → Nat → Round Nat → Round α → Prop
  | item {scope carried count} {nextLeft : Nat → Round Nat} {nextRight : α → Round α} :
    (∀ value, Round.Related (value :: scope) carried count (nextLeft scope.length)
      (nextRight value)) →
    Round.Related scope carried (count + 1) (.item nextLeft) (.item nextRight)
  | code {scope carried bodyLeft bodyRight} :
    Code.Related (carried :: scope) bodyLeft bodyRight →
    Round.Related scope carried 0 (.code bodyLeft) (.code bodyRight)

end

/-- Related arms are as many on the two sides. -/
theorem Code.RelatedArms.length_eq {α : Type} {values : List α} {lefts : List (Code Nat)}
    {rights : List (Code α)} (related : Code.RelatedArms values lefts rights) :
    lefts.length = rights.length :=
  match related with
  | .nil => rfl
  | .cons _ rest => congrArg (· + 1) (Code.RelatedArms.length_eq rest)
termination_by structural related

/-! ## The bodies of arms -/

/-- The bodies of arms are as many as the arms. -/
theorem Code.armBodies_length (depth : Nat) :
    ∀ arms : List (Code Nat), (Code.armBodies arms depth).length = arms.length
  | [] => rfl
  | _ :: arms => congrArg (· + 1) (Code.armBodies_length depth arms)

/-! ## The variables bound after a scope -/

/-- The level of the latest value names it. -/
theorem Names.latest {α : Type} (value : α) (values : List α) :
    Names (value :: values) values.length value := by
  simp [Names, distance]

/-- A level in scope keeps naming its value where values are bound after it. -/
theorem Names.extend {α : Type} {values : List α} {level : Nat} {value : α}
    (named : Names values level value) (inside : level < values.length) (extra : List α) :
    Names (extra ++ values) level value := by
  unfold Names distance at *
  rw [List.length_append, List.getElem?_append_right (by omega),
    show extra.length + values.length - 1 - level - extra.length = values.length - 1 - level by
      omega]
  exact named

/-- A level that names a value of a scope names it behind the values bound after the scope. -/
theorem Names.behind {α : Type} {values : List α} {level : Nat} {value : α} (extra : List α)
    (found : values[distance values.length level]? = some value) (inside : level < values.length) :
    Names (extra ++ values) level value :=
  Names.extend found inside extra

/-- The value bound at a scope's length is named by that level, behind the values bound after
it. -/
theorem Names.recent {α : Type} (front : List α) (value : α) (values : List α) :
    Names (front ++ value :: values) values.length value :=
  (Names.latest value values).extend (by simp) front

/-- Levels that name values one by one, at each item of a list. -/
theorem NamesAll.map {α ι : Type} {values : List α} (left : ι → Nat) (right : ι → α) :
    ∀ items : List ι, (∀ item ∈ items, Names values (left item) (right item)) →
      NamesAll values (items.map left) (items.map right)
  | [], _ => .nil
  | first :: others, each =>
    .cons (each first (.head _)) (NamesAll.map left right others fun item inside =>
      each item (.tail _ inside))

/-- One level that names a value, as many times as wanted. -/
theorem NamesAll.replicate {α : Type} {values : List α} {level : Nat} {value : α}
    (named : Names values level value) :
    ∀ count : Nat, NamesAll values (List.replicate count level) (List.replicate count value)
  | 0 => .nil
  | count + 1 => .cons named (NamesAll.replicate named count)

/-- The variables bound after a scope, the first bound first, are named by the levels from the
scope's length on. -/
theorem Names.bound {α : Type} (values bounds : List α) (rank : Nat)
    (below : rank < bounds.length) :
    Names (bounds.reverse ++ values) (values.length + rank) bounds[rank] := by
  unfold Names distance
  rw [List.length_append, List.length_reverse,
    show bounds.length + values.length - 1 - (values.length + rank) = bounds.length - 1 - rank by
      omega,
    List.getElem?_append_left (by simp only [List.length_reverse]; omega),
    List.getElem?_reverse (by omega),
    show bounds.length - 1 - (bounds.length - 1 - rank) = rank by omega,
    List.getElem?_eq_getElem below]

/-- The variables bound after a scope are named, one by one, by the levels from the scope's
length on. -/
theorem NamesAll.bound {α : Type} (values : List α) :
    ∀ bounds : List α,
      NamesAll (bounds.reverse ++ values) (List.range' values.length bounds.length) bounds
  | [] => .nil
  | first :: others => by
    have rest := NamesAll.bound (first :: values) others
    rw [List.reverse_cons, List.append_assoc, List.length_cons, List.range'_succ]
    refine .cons ?_ rest
    have named := Names.bound values (first :: others) 0 (by simp)
    simpa [List.reverse_cons, List.append_assoc] using named

/-- Two lists paired item by item. -/
inductive PairedAll {ι κ : Type} (paired : ι → κ → Prop) : List ι → List κ → Prop
  | nil : PairedAll paired [] []
  | cons {left right lefts rights} : paired left right → PairedAll paired lefts rights →
    PairedAll paired (left :: lefts) (right :: rights)

/-- The variables bound after a scope, paired with the levels from the scope's length on: each
level is in the scope and names its variable. -/
theorem bound_named {α : Type} (values : List α) :
    ∀ bounds : List α,
      PairedAll (fun level value => level < (bounds.reverse ++ values).length ∧
          Names (bounds.reverse ++ values) level value)
        (List.range' values.length bounds.length) bounds
  | [] => .nil
  | first :: others => by
    have rest := bound_named (first :: values) others
    rw [List.reverse_cons, List.append_assoc, List.length_cons, List.range'_succ]
    refine .cons ⟨by simp only [List.length_append, List.length_reverse, List.length_cons,
      List.length_nil]; omega, ?_⟩ rest
    have named := Names.bound values (first :: others) 0 (by simp)
    simpa [List.reverse_cons, List.append_assoc] using named

/-- A pairing without its first items. -/
theorem PairedAll.drop {ι κ : Type} {paired : ι → κ → Prop} :
    ∀ {lefts : List ι} {rights : List κ} (count : Nat), PairedAll paired lefts rights →
      PairedAll paired (lefts.drop count) (rights.drop count)
  | _, _, 0, all => all
  | _, _, _ + 1, .nil => .nil
  | _, _, count + 1, .cons _ rest => PairedAll.drop count rest

/-- The first items of a pairing. -/
theorem PairedAll.take {ι κ : Type} {paired : ι → κ → Prop} :
    ∀ {lefts : List ι} {rights : List κ} (count : Nat), PairedAll paired lefts rights →
      PairedAll paired (lefts.take count) (rights.take count)
  | _, _, 0, _ => .nil
  | _, _, _ + 1, .nil => .nil
  | _, _, count + 1, .cons first rest => .cons first (PairedAll.take count rest)

/-- Levels in a scope that name values there name them in a scope that extends it. -/
theorem NamesAll.of_paired {α : Type} {values : List α} (extra : List α) :
    ∀ {levels : List Nat} {found : List α},
      PairedAll (fun level value => level < values.length ∧ Names values level value) levels
        found →
      NamesAll (extra ++ values) levels found
  | _, _, .nil => .nil
  | _, _, .cons first rest =>
    .cons (first.2.extend first.1 extra) (NamesAll.of_paired extra rest)

/-- The level and the value at a rank of paired levels and values, or a default of each. -/
theorem Names.getD {α : Type} {values : List α} (extra : List α) :
    ∀ {levels : List Nat} {found : List α},
      PairedAll (fun level value => level < values.length ∧ Names values level value) levels
        found →
      ∀ (rank : Nat) {level : Nat} {value : α}, Names (extra ++ values) level value →
        Names (extra ++ values) (levels.getD rank level) (found.getD rank value)
  | _, _, .nil, _, _, _, default => by simpa using default
  | _, _, .cons first _, 0, _, _, _ => by simpa using first.2.extend first.1 extra
  | _, _, .cons _ rest, rank + 1, _, _, default => by
    simpa using Names.getD extra rest rank default

/-- A list paired with itself, item by item. -/
theorem paired_self {ι : Type} : ∀ items : List ι, PairedAll Eq items items
  | [] => .nil
  | _ :: others => .cons rfl (paired_self others)

/-! ## Arms generated from a list -/

/-- Arms generated from the items of a list, and a last arm, are related where each is. -/
theorem Code.RelatedArms.generated {α ι : Type} {values : List α} (left : ι → Code Nat)
    (right : ι → Code α) {lastLeft : Code Nat} {lastRight : Code α}
    (last : Code.Related values lastLeft lastRight) :
    ∀ items : List ι, (∀ item, Code.Related values (left item) (right item)) →
      Code.RelatedArms values (items.map left ++ [lastLeft]) (items.map right ++ [lastRight])
  | [], _ => .cons last .nil
  | first :: others, each =>
    .cons (each first) (Code.RelatedArms.generated left right last others each)

/-! ## Code that binds a variable for each item of a list -/

/-- The relation of code that binds a variable for each item of a list, at a scope that extends
the scope by values bound before. -/
theorem Code.Related.each_from {α ι κ : Type} {values : List α} {paired : ι → κ → Prop}
    {left : ι → (Nat → Code Nat) → Code Nat} {right : κ → (α → Code α) → Code α}
    (formed : ∀ itemLeft itemRight, paired itemLeft itemRight → ∀ (extra : List α)
      (restLeft : Nat → Code Nat) (restRight : α → Code α),
      (∀ bound, Code.Related (bound :: (extra ++ values)) (restLeft (extra ++ values).length)
        (restRight bound)) →
      Code.Related (extra ++ values) (left itemLeft restLeft) (right itemRight restRight)) :
    ∀ {itemsLeft : List ι} {itemsRight : List κ}, PairedAll paired itemsLeft itemsRight →
      ∀ (extra : List α) (restLeft : List Nat → Code Nat) (restRight : List α → Code α),
      (∀ bounds : List α, bounds.length = itemsLeft.length →
        Code.Related (bounds.reverse ++ (extra ++ values))
          (restLeft (List.range' (extra ++ values).length itemsLeft.length)) (restRight bounds)) →
      Code.Related (extra ++ values) (Code.each left itemsLeft restLeft)
        (Code.each right itemsRight restRight)
  | _, _, .nil, _, _, _, rests => rests [] rfl
  | _, _, .cons first rest, extra, restLeft, restRight, rests =>
    formed _ _ first extra _ _ fun bound => by
      have step := Code.Related.each_from formed rest (bound :: extra)
        (fun bounds => restLeft ((extra ++ values).length :: bounds))
        (fun bounds => restRight (bound :: bounds)) (fun bounds counted => by
          have whole := rests (bound :: bounds) (by simp [counted])
          simpa [List.range'_succ, List.reverse_cons, List.append_assoc] using whole)
      simpa using step

/-- **The two readings of code that binds a variable for each item of a list are related** where
the items are paired, the statements formed from paired items relate what follows them at every
scope that extends the scope, and what follows all of them is related at the variables bound. -/
theorem Code.Related.each {α ι κ : Type} {values : List α} {paired : ι → κ → Prop}
    {left : ι → (Nat → Code Nat) → Code Nat} {right : κ → (α → Code α) → Code α}
    (formed : ∀ itemLeft itemRight, paired itemLeft itemRight → ∀ (extra : List α)
      (restLeft : Nat → Code Nat) (restRight : α → Code α),
      (∀ bound, Code.Related (bound :: (extra ++ values)) (restLeft (extra ++ values).length)
        (restRight bound)) →
      Code.Related (extra ++ values) (left itemLeft restLeft) (right itemRight restRight))
    {itemsLeft : List ι} {itemsRight : List κ} (items : PairedAll paired itemsLeft itemsRight)
    {restLeft : List Nat → Code Nat} {restRight : List α → Code α}
    (rests : ∀ bounds : List α, bounds.length = itemsLeft.length →
      Code.Related (bounds.reverse ++ values)
        (restLeft (List.range' values.length itemsLeft.length)) (restRight bounds)) :
    Code.Related values (Code.each left itemsLeft restLeft)
      (Code.each right itemsRight restRight) :=
  Code.Related.each_from formed items [] restLeft restRight rests

/-- **The two readings of code that binds a variable for each item of a list, where each
statement binds values of its own** before the one that it gives what follows: the statement
formed from paired items relates what follows it at every scope that extends the scope by
values bound before the one given, and what follows all of them is related at every scope that
extends the scope, at levels that name the values given. -/
theorem Code.Related.each_with_locals {α ι κ : Type} {values : List α} {paired : ι → κ → Prop}
    {left : ι → (Nat → Code Nat) → Code Nat} {right : κ → (α → Code α) → Code α}
    (formed : ∀ itemLeft itemRight, paired itemLeft itemRight → ∀ (extra : List α)
      (restLeft : Nat → Code Nat) (restRight : α → Code α),
      (∀ (deeper : List α) bound, Code.Related (bound :: (deeper ++ (extra ++ values)))
          (restLeft (deeper ++ (extra ++ values)).length) (restRight bound)) →
      Code.Related (extra ++ values) (left itemLeft restLeft) (right itemRight restRight)) :
    ∀ {itemsLeft : List ι} {itemsRight : List κ}, PairedAll paired itemsLeft itemsRight →
      ∀ (extra : List α) (restLeft : List Nat → Code Nat) (restRight : List α → Code α),
      (∀ (more : List α) (levels : List Nat) (bounds : List α),
        PairedAll (fun level value => level < (more ++ (extra ++ values)).length ∧
          Names (more ++ (extra ++ values)) level value) levels bounds →
        Code.Related (more ++ (extra ++ values)) (restLeft levels) (restRight bounds)) →
      Code.Related (extra ++ values) (Code.each left itemsLeft restLeft)
        (Code.each right itemsRight restRight)
  | _, _, .nil, _, _, _, rests => rests [] [] [] .nil
  | _, _, .cons first rest, extra, restLeft, restRight, rests =>
    formed _ _ first extra _ _ fun deeper bound => by
      have step := Code.Related.each_with_locals formed rest (bound :: (deeper ++ extra))
        (fun levels => restLeft ((deeper ++ (extra ++ values)).length :: levels))
        (fun bounds => restRight (bound :: bounds)) (fun more levels bounds pairs => by
          have same : more ++ ((bound :: (deeper ++ extra)) ++ values) =
              (more ++ bound :: deeper) ++ (extra ++ values) := by simp
          rw [same] at pairs ⊢
          refine rests (more ++ bound :: deeper) _ (bound :: bounds) (.cons ⟨?_, ?_⟩ pairs)
          · simp only [List.length_append, List.length_cons]
            omega
          · have named := (Names.latest bound (deeper ++ (extra ++ values))).extend
              (by simp) more
            simpa [List.append_assoc] using named)
      rw [show (bound :: (deeper ++ extra)) ++ values = bound :: (deeper ++ (extra ++ values)) by
        simp] at step
      exact step

end

end Quod.Datum.Binders
