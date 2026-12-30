module

public import Demonstrandum.Semantics.Binders.Run
public import Demonstrandum.Semantics.Binders.Related
public import Demonstrandum.Semantics.Steps

/-!
# Adequacy of code with binders

**The interpreter at the body of code with binders is its run** (`Binders.Code.adequate`): for
two related readings of one piece of code in a scope, the interpreter at the statements of the
reading at levels, at the values of the scope, is the run of the reading at values. It is
proved once, by the steps of the interpreter at each form of a statement, and no law of a unit
whose code is written with binders reads a position again.
-/

namespace Quod.Datum.Binders

open Demonstrandum OracleSpec OracleComp

public section

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary) (environment : Environment I)
  (naturals : List Nat)

/-! ## Values in scope -/

/-- The values at the distances of levels that name values are those values. -/
theorem valuesAt_of {α : Type} {values : List α} {levels : List Nat} {found : List α}
    (related : NamesAll values levels found) :
    valuesAt values (levels.map (distance values.length)) = some found := by
  induction related with
  | nil => rfl
  | cons head _ rest =>
    have here : values[distance values.length _]? = some _ := head
    simp only [List.map_cons, valuesAt, here, rest]

/-- Positions after the first read the values after the first. -/
theorem valuesAt_shift {α : Type} (first : α) (values : List α) (count : Nat) :
    ∀ start, valuesAt (first :: values) (List.range' (start + 1) count) =
      valuesAt values (List.range' start count) := by
  induction count with
  | zero => intro start; rfl
  | succ count ih =>
    intro start
    simp only [List.range'_succ, valuesAt, List.getElem?_cons_succ, ih (start + 1)]

/-- The positions of a scope in order read the scope. -/
theorem valuesAt_all {α : Type} : ∀ values : List α,
    valuesAt values (List.range' 0 values.length) = some values
  | [] => rfl
  | first :: values => by
    simp only [List.length_cons, List.range'_succ, valuesAt, List.getElem?_cons_zero,
      valuesAt_shift, valuesAt_all values]

/-- In the scope of a round, the positions after the carried value read the sequences. -/
theorem valuesAt_tail {α : Type} (first : α) (values : List α) :
    valuesAt (first :: values) (List.range' 1 values.length) = some values := by
  rw [valuesAt_shift first values values.length 0, valuesAt_all]

/-- A list mapped where every item is found has the length of the list. -/
theorem mapM_length {α β : Type} (f : α → Option β) :
    ∀ (list : List α) (found : List β), list.mapM f = some found → found.length = list.length
  | [], found, mapped => by
    simp only [List.mapM_nil] at mapped
    cases mapped
    rfl
  | head :: tail, found, mapped => by
    rw [List.mapM_cons] at mapped
    cases atHead : f head with
    | none => simp [atHead] at mapped
    | some first =>
      cases atTail : tail.mapM f with
      | none => simp [atHead, atTail] at mapped
      | some others =>
        simp only [atHead, atTail, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
          Option.some.injEq] at mapped
        subst mapped
        simp [mapM_length f tail others atTail]

/-- The items at a round are as many as the sequences. -/
theorem itemsAt_length {carrier : Carriers} {sequences : List (Val carrier)} {position : Nat}
    {items : List (Val carrier)} (found : itemsAt sequences position = some items) :
    items.length = sequences.length :=
  mapM_length _ _ _ found

/-! ## Each form of a statement -/

/-- The interpreter at the positional reading of an expression is the value of its reading at
values. -/
theorem Expression.adequate {values : List (Val I.carrier)} {left : Expression Nat}
    {right : Expression (Val I.carrier)}
    (related : Expression.Related values left right) (indices : List Nat) :
    evalExpression I environment naturals indices values (left.positional values.length) =
      right.value I environment naturals indices := by
  cases related with
  | function arguments =>
    rename_i key statics levels found
    simp only [Expression.positional, evalExpression, Expression.value, valuesAt_of arguments,
      inScope]
    cases statics.naturals.mapM (sized naturals indices) <;> rfl
  | natural => rfl
  | boolean => rfl
  | bytes => rfl
  | tuple items =>
    simp only [Expression.positional, evalExpression, Expression.value, valuesAt_of items, inScope]
    rfl
  | project named =>
    rename_i level value position
    have here : values[distance values.length level]? = some value := named
    simp only [Expression.positional, evalExpression, Expression.value, here]
    cases value <;> rfl
  | inject named =>
    rename_i level value position
    have here : values[distance values.length level]? = some value := named
    simp only [Expression.positional, evalExpression, Expression.value, here]
    rfl
  | sequence items =>
    simp only [Expression.positional, evalExpression, Expression.value, valuesAt_of items, inScope]
    rfl
  | handleName named =>
    rename_i level value
    have here : values[distance values.length level]? = some value := named
    simp only [Expression.positional, evalExpression, Expression.value, here]
    cases value <;> rfl
  | namedHandle named =>
    rename_i kind statics level value
    have here : values[distance values.length level]? = some value := named
    simp only [Expression.positional, evalExpression, Expression.value, here]
    cases statics.naturals.mapM (sized naturals indices) <;> cases value <;> rfl

/-- An operation at the distances of its arguments is the operation at their values. -/
theorem perform_adequate {values : List (Val I.carrier)} {levels : List Nat}
    {found : List (Val I.carrier)} (related : NamesAll values levels found)
    (indices : List Nat) (key : OperationKey) (statics : StaticArgs) :
    evalOperation I environment naturals indices values key statics
        (levels.map (distance values.length)) =
      performAt I environment naturals indices key statics found := by
  simp only [evalOperation, performAt, valuesAt_of related, inScope]
  cases statics.naturals.mapM (sized naturals indices) <;> rfl

/-- A call of a slot at the distances of its arguments is the call at their values. -/
theorem call_adequate {values : List (Val I.carrier)} {levels : List Nat}
    {found : List (Val I.carrier)} (related : NamesAll values levels found)
    (indices : List Nat) (slot : Nat) (static : List Size) :
    callMeaning environment naturals indices values slot static
        (levels.map (distance values.length)) =
      callAt I environment naturals indices slot static found := by
  simp only [callMeaning, callAt, valuesAt_of related, inScope]
  cases environment.slots[slot]? <;> try rfl
  cases static.mapM (sized naturals indices) <;> rfl

/-- Code under a package at the distances of its arguments and state is the same at their
values. -/
theorem under_adequate {values : List (Val I.carrier)} {levels : List Nat}
    {found : List (Val I.carrier)} (related : NamesAll values levels found)
    {stateLevel : Nat} {state : Val I.carrier} (atState : Names values stateLevel state)
    (indices : List Nat) (package : Nat) (static : List Size) (body : Process I (Val I.carrier)) :
    runMeaning environment naturals indices values package static
        (levels.map (distance values.length))
        (distance values.length stateLevel) body =
      underAt I environment naturals indices package static found state body := by
  have here : values[distance values.length stateLevel]? = some state := atState
  simp only [runMeaning, underAt, valuesAt_of related, here]
  rfl

/-- A Boolean branch whose arms are two runs is the run chosen by the subject. -/
theorem branch_adequate (value : Val I.carrier) (values : List (Val I.carrier))
    (indices : List Nat) (first second : Body) (no yes : Process I (Val I.carrier))
    (atNo : evalBody I environment naturals first indices values = no)
    (atYes : evalBody I environment naturals second indices values = yes) :
    branchMeaning .boolean (some value) [first, second].length values
        (fun position values => evalArm I environment naturals [first, second] position
          indices values) =
      (match value with
        | .bool false => no
        | .bool true => yes
        | _ => exit .fault) := by
  subst atNo atYes
  cases value with
  | bool flag => cases flag <;> rfl
  | _ => rfl

/-- A branch on a natural whose arms are runs is the run of the arm chosen. -/
theorem natural_adequate (value : Val I.carrier) (values : List (Val I.carrier))
    (indices : List Nat) (arms : List Body) (armsRight : List (Code (Val I.carrier)))
    (counted : arms.length = armsRight.length)
    (atArm : ∀ position, evalArm I environment naturals arms position indices values =
      Code.runArm I environment naturals armsRight position indices) :
    branchMeaning .natural (some value) arms.length values
        (fun position values => evalArm I environment naturals arms position indices values) =
      (match value with
        | .nat chosen =>
          Code.runArm I environment naturals armsRight (min chosen (armsRight.length - 1)) indices
        | _ => exit .fault) := by
  cases value with
  | nat chosen =>
    rw [← counted]
    exact atArm _
  | _ => rfl

/-- A branch on a variant whose arms are runs at the payload is the run of the case. -/
theorem cases_adequate (value : Val I.carrier) (values : List (Val I.carrier))
    (indices : List Nat) (arms : List Body)
    (armsRight : List (Val I.carrier → Code (Val I.carrier)))
    (atArm : ∀ position payload,
      evalArm I environment naturals arms position indices (payload :: values) =
        Code.runCase I environment naturals armsRight position payload indices) :
    branchMeaning .variant (some value) arms.length values
        (fun position values => evalArm I environment naturals arms position indices values) =
      (match value with
        | .inject position payload =>
          Code.runCase I environment naturals armsRight position payload indices
        | _ => exit .fault) := by
  cases value with
  | inject position payload => exact atArm _ _
  | _ => rfl

/-- A loop reads its scope at the carried value and the sequences alone: rounds that agree at
items as many as the sequences give one loop. -/
theorem loop_local {values : List (Val I.carrier)} {initialLevel : Nat} {overLevels : List Nat}
    {initial : Val I.carrier} {over : List (Val I.carrier)}
    (atInitial : Names values initialLevel initial)
    (atOver : NamesAll values overLevels over) (indices : List Nat) (bound : Size)
    (first second : Nat → Nat → Val I.carrier → List (Val I.carrier) →
      Process I (Val I.carrier))
    (same : ∀ done after carried items, items.length = over.length →
      first done after carried items = second done after carried items) :
    loopMeaning naturals indices values bound (distance values.length initialLevel)
        (overLevels.map (distance values.length)) first =
      loopMeaning naturals indices (initial :: over) bound 0 (List.range' 1 over.length)
        second := by
  have hereInitial : values[distance values.length initialLevel]? = some initial := atInitial
  simp only [loopMeaning, loopRounds, hereInitial, valuesAt_of atOver, valuesAt_tail,
    List.getElem?_cons_zero, inScope]
  cases sized naturals indices bound with
  | error which => rfl
  | ok count =>
    show (fun result => Val.tuple [result.1, .sequence (Array.ofFn result.2)]) <$>
        rounds count _ initial =
      (fun result => Val.tuple [result.1, .sequence (Array.ofFn result.2)]) <$>
        rounds count _ initial
    congr 2
    funext index carried
    cases found : itemsAt over index.val with
    | none => rfl
    | some items => simp only [same _ _ _ _ (itemsAt_length found)]

/-- A search reads its scope at the carried value and the sequences alone. -/
theorem search_local {values : List (Val I.carrier)} {initialLevel : Nat}
    {overLevels : List Nat} {initial : Val I.carrier} {over : List (Val I.carrier)}
    (atInitial : Names values initialLevel initial)
    (atOver : NamesAll values overLevels over) (indices : List Nat) (bound : Size)
    (first second : Nat → Nat → Val I.carrier → List (Val I.carrier) →
      Process I (Val I.carrier))
    (same : ∀ done after carried items, items.length = over.length →
      first done after carried items = second done after carried items) :
    searchMeaning naturals indices values bound (distance values.length initialLevel)
        (overLevels.map (distance values.length)) first =
      searchMeaning naturals indices (initial :: over) bound 0 (List.range' 1 over.length)
        second := by
  have hereInitial : values[distance values.length initialLevel]? = some initial := atInitial
  simp only [searchMeaning, searchRounds, hereInitial, valuesAt_of atOver, valuesAt_tail,
    List.getElem?_cons_zero, inScope]
  cases sized naturals indices bound with
  | error which => rfl
  | ok count =>
    show (fun
        | .inl last => Val.inject 0 last
        | .inr result => Val.inject 1 result) <$> search count _ initial =
      (fun
        | .inl last => Val.inject 0 last
        | .inr result => Val.inject 1 result) <$> search count _ initial
    congr 2
    funext index carried
    cases found : itemsAt over index with
    | none => rfl
    | some items => simp only [same _ _ _ _ (itemsAt_length found)]

/-! ## The theorem -/

mutual

/-- **Adequacy**: the interpreter at the statements of the reading at levels, at the values of
the scope, is the run of the reading at values. -/
theorem Code.adequate {values : List (Val I.carrier)} {left : Code Nat}
    {right : Code (Val I.carrier)}
    (related : Code.Related values left right) :
    ∀ indices, evalStatements I environment naturals (left.statements values.length).1
        (left.statements values.length).2 indices values =
      right.run I environment naturals indices :=
  match related with
  | .ret named => fun indices => by
    have here : _ = some _ := named
    simp only [Code.statements, evalStatements_nil, Code.run, here]
    rfl
  | .compute expression rest => fun indices => by
    simp only [Code.statements, evalStatements_cons, evalStatement_compute, Code.run,
      Expression.adequate I environment naturals expression]
    exact bind_congr fun bound => Code.adequate (rest bound) indices
  | .call arguments rest => fun indices => by
    simp only [Code.statements, evalStatements_cons, evalStatement_call, Code.run,
      call_adequate I environment naturals arguments]
    exact bind_congr fun bound => Code.adequate (rest bound) indices
  | .op arguments rest => fun indices => by
    simp only [Code.statements, evalStatements_cons, evalStatement_op, Code.run,
      perform_adequate I environment naturals arguments]
    exact bind_congr fun bound => Code.adequate (rest bound) indices
  | .exit rest => fun indices => by
    simp only [Code.statements, evalStatements_cons, evalStatement_exit, Code.run]
    exact bind_congr fun bound => Code.adequate (rest bound) indices
  | .branch named no yes rest => fun indices => by
    have here : _ = some _ := named
    simp only [Code.statements, evalStatements_cons, evalStatement_branch, Code.run, here]
    rw [branch_adequate I environment naturals _ _ indices _ _ _ _
      ((evalBody_mk I environment naturals indices _ _ _).trans (Code.adequate no indices))
      ((evalBody_mk I environment naturals indices _ _ _).trans (Code.adequate yes indices))]
    exact bind_congr fun bound => Code.adequate (rest bound) indices
  | .natural named arms rest => fun indices => by
    have here : _ = some _ := named
    simp only [Code.statements, evalStatements_cons, evalStatement_branch, Code.run, here]
    rw [natural_adequate I environment naturals _ _ indices _ _
      ((Code.armBodies_length _ _).trans (Code.RelatedArms.length_eq arms))
      (fun position => Code.adequate_arms arms position indices)]
    exact bind_congr fun bound => Code.adequate (rest bound) indices
  | .cases named arms rest => fun indices => by
    have here : _ = some _ := named
    simp only [Code.statements, evalStatements_cons, evalStatement_branch, Code.run, here]
    rw [cases_adequate I environment naturals _ _ indices _ _
      (fun position payload => Code.adequate_cases arms position payload indices)]
    exact bind_congr fun bound => Code.adequate (rest bound) indices
  | @Code.Related.loop _ scope _ bound _ _ _ _ overLevels _ bodyLeft bodyRight _ _ atInitial atOver
      round rest => fun indices => by
    simp only [Code.statements, evalStatements_cons, evalStatement_loop, Code.run]
    have step := loop_local I naturals atInitial atOver indices bound
      (fun done after carried items => evalBody I environment naturals
        (Body.mk ((bodyLeft (scope.length + overLevels.length)).statements scope.length).1
          ((bodyLeft (scope.length + overLevels.length)).statements scope.length).2)
        (done :: after :: indices) (carried :: items.reverse ++ scope))
      (fun done after carried items =>
        (bodyRight carried).run I environment naturals items (done :: after :: indices))
      (fun done after carried items counted =>
        (evalBody_mk I environment naturals _ _ _ _).trans
          (Round.adequate (round carried) items (counted.trans atOver.length_eq.symm)
            (done :: after :: indices)))
    rw [step]
    exact bind_congr fun bound => Code.adequate (rest bound) indices
  | @Code.Related.search _ scope _ bound _ _ _ _ overLevels _ bodyLeft bodyRight _ _ atInitial
      atOver
      round rest => fun indices => by
    simp only [Code.statements, evalStatements_cons, evalStatement_search, Code.run]
    have step := search_local I naturals atInitial atOver indices bound
      (fun done after carried items => evalBody I environment naturals
        (Body.mk ((bodyLeft (scope.length + overLevels.length)).statements scope.length).1
          ((bodyLeft (scope.length + overLevels.length)).statements scope.length).2)
        (done :: after :: indices) (carried :: items.reverse ++ scope))
      (fun done after carried items =>
        (bodyRight carried).run I environment naturals items (done :: after :: indices))
      (fun done after carried items counted =>
        (evalBody_mk I environment naturals _ _ _ _).trans
          (Round.adequate (round carried) items (counted.trans atOver.length_eq.symm)
            (done :: after :: indices)))
    rw [step]
    exact bind_congr fun bound => Code.adequate (rest bound) indices
  | .under body arguments atState rest => fun indices => by
    simp only [Code.statements, evalStatements_cons, evalStatement_run, evalBody_mk,
      Code.adequate body indices, Code.run, under_adequate I environment naturals arguments atState]
    exact bind_congr fun bound => Code.adequate (rest bound) indices
termination_by structural related

/-- Adequacy of the arms of a branch on a natural. -/
theorem Code.adequate_arms {values : List (Val I.carrier)} {lefts : List (Code Nat)}
    {rights : List (Code (Val I.carrier))} (related : Code.RelatedArms values lefts rights) :
    ∀ position indices, evalArm I environment naturals (Code.armBodies lefts values.length)
        position indices values = Code.runArm I environment naturals rights position indices :=
  match related with
  | .nil => fun position indices => by cases position <;> rfl
  | .cons head tail => fun position indices => by
    cases position with
    | zero => exact (evalBody_mk I environment naturals _ _ _ _).trans (Code.adequate head indices)
    | succ position => exact Code.adequate_arms tail position indices
termination_by structural related

/-- Adequacy of the arms of a branch on a variant, each at its payload. -/
theorem Code.adequate_cases {values : List (Val I.carrier)} {lefts : List (Nat → Code Nat)}
    {rights : List (Val I.carrier → Code (Val I.carrier))}
    (related : Code.RelatedCases values lefts rights) :
    ∀ position payload indices, evalArm I environment naturals
        (Code.caseBodies lefts values.length) position indices (payload :: values) =
      Code.runCase I environment naturals rights position payload indices :=
  match related with
  | .nil => fun position payload indices => by cases position <;> rfl
  | .cons head tail => fun position payload indices => by
    cases position with
    | zero =>
      exact (evalBody_mk I environment naturals _ _ _ _).trans
        (Code.adequate (head payload) indices)
    | succ position => exact Code.adequate_cases tail position payload indices
termination_by structural related

/-- Adequacy of a round, at items as many as its binders. -/
theorem Round.adequate {scope : List (Val I.carrier)} {carried : Val I.carrier} {count : Nat}
    {left : Round Nat} {right : Round (Val I.carrier)}
    (related : Round.Related scope carried count left right) :
    ∀ items : List (Val I.carrier), items.length = count → ∀ indices,
      evalStatements I environment naturals (left.statements scope.length).1
          (left.statements scope.length).2 indices (carried :: items.reverse ++ scope) =
        right.run I environment naturals items indices :=
  match related with
  | .item next => fun items counted indices => by
    cases items with
    | nil => cases counted
    | cons first others =>
      have inner := Round.adequate (next first) others (Nat.succ.inj counted) indices
      simp only [Round.statements, Round.run]
      simp only [List.reverse_cons, List.cons_append, List.append_assoc] at inner ⊢
      exact inner
  | .code body => fun items counted indices => by
    cases items with
    | nil =>
      simp only [Round.statements, Round.run]
      exact Code.adequate body indices
    | cons _ _ => cases counted
termination_by structural related

end

/-- **Adequacy at a body**: the interpreter at the body of the reading at levels is the run of
the reading at values. -/
theorem Code.adequate_body {values : List (Val I.carrier)} {left : Code Nat}
    {right : Code (Val I.carrier)} (related : Code.Related values left right)
    (indices : List Nat) :
    evalBody I environment naturals (left.body values.length) indices values =
      right.run I environment naturals indices :=
  (evalBody_mk I environment naturals indices _ _ _).trans
    (Code.adequate I environment naturals related indices)

end

end Quod.Datum.Binders
