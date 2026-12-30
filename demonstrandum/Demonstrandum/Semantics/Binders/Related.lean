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

/-! ## The latest value of a scope -/

/-- The level of the latest value names it. -/
theorem Names.latest {α : Type} (value : α) (values : List α) :
    Names (value :: values) values.length value := by
  simp [Names, distance]

end

end Quod.Datum.Binders
