module

public import Demonstrandum.Semantics.Checked.Safe
public import Demonstrandum.Semantics.Steps
public import Quod.Datum.Check.Total
import Demonstrandum.Semantics.Checked.Iteration

/-!
# Code that cannot stop never stops

A process of code ends with a stop only where the code asks for one: an exit `stop`, a guarded
function outside its domain, a natural with no strict value. Code that the check of totality
admits (`Quod.Datum.Resolved.stopFree`) asks for none, in itself or in what fills its slots and
packages, so no path of its meaning ends with a stop, whatever replies what it performs gets
(`meaning_neverStops`). A run under a world is one way of replying, so no run of such code ends
with a stop either (`Model.runs_no_stop`, `Demonstrandum.Bridge.World.Total`).

The law asks for the check of totality alone. It asks neither that the code is checked nor
that it is given what it declares: unchecked code and code given other naturals or values end
with a fault, which is no stop, and a definition whose vocabulary the interpretation's does not
hold ends with a fault before its body runs.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {vocabulary : Vocabulary}

/-- No path of a process ends with a stop, at every reply of what it performs, and every value
that it gives is good. -/
def Unstopped {I : Interpretation vocabulary} {α : Type} (good : α → Prop) :
    Process I α → Prop :=
  OracleComp.construct (C := fun _ => Prop) (fun value => good value)
    fun asked _ after =>
      match asked with
      | .inl _ => ∀ reply, after reply
      | .inr which => which ≠ .stop

/-- Whether no path of a process ends with a stop, at every reply of what it performs. -/
def NeverStops {I : Interpretation vocabulary} {α : Type} (process : Process I α) : Prop :=
  Unstopped (fun _ => True) process

end

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-! ## Through what the interpreter builds a process with -/

/-- A good value does not stop. -/
theorem unstopped_pure {α : Type} {good : α → Prop} {value : α} (isGood : good value) :
    Unstopped good (pure value : Process I α) := isGood

/-- An end that is no stop, at any condition on values. -/
theorem unstopped_exit {α : Type} {good : α → Prop} {which : Ending} (noStop : which ≠ .stop) :
    Unstopped good (exit which : Process I α) := noStop

/-- A process that does not stop, followed at each of its values by one that does not, does
not stop. -/
theorem unstopped_bind {α β : Type} {mid : α → Prop} {good : β → Prop}
    {process : Process I α} {rest : α → Process I β} (first : Unstopped mid process)
    (next : ∀ value, mid value → Unstopped good (rest value)) :
    Unstopped good (process >>= rest) := by
  induction process using OracleComp.inductionOn with
  | pure value => simpa only [pure_bind] using next value first
  | query_bind node continuation after =>
    rw [bind_assoc]
    cases node with
    | inl operation => exact fun reply => after reply (first reply)
    | inr which => exact first

/-- A value is no stop. -/
theorem neverStops_pure {α : Type} (value : α) : NeverStops (pure value : Process I α) :=
  trivial

/-- An end that is no stop. -/
theorem neverStops_exit {α : Type} {which : Ending} (noStop : which ≠ .stop) :
    NeverStops (exit which : Process I α) := noStop

/-- An operation, performed, is no stop. -/
theorem neverStops_perform (operation : Operation I) : NeverStops (perform operation) :=
  fun _ => trivial

/-- A process that never stops followed by what never stops, never stops. -/
theorem neverStops_bind {α β : Type} {process : Process I α} {rest : α → Process I β}
    (first : NeverStops process) (next : ∀ value, NeverStops (rest value)) :
    NeverStops (process >>= rest) :=
  unstopped_bind first fun value _ => next value

/-- A change of values does not stop. -/
theorem neverStops_map {α β : Type} {process : Process I α} (change : α → β)
    (first : NeverStops process) : NeverStops (change <$> process) := by
  rw [map_eq_bind_pure_comp]
  exact neverStops_bind first fun value => neverStops_pure (change value)

/-- A weaker condition on the values of a process that does not stop. -/
theorem unstopped_mono {α : Type} {good better : α → Prop} {process : Process I α}
    (held : Unstopped good process) (weaker : ∀ value, good value → better value) :
    Unstopped better process := by
  induction process using OracleComp.inductionOn with
  | pure value => exact weaker value held
  | query_bind node continuation after =>
    cases node with
    | inl operation => exact fun reply => after reply (held reply)
    | inr which => exact held

/-- A value or an end never stops where the end is no stop. -/
theorem neverStops_orEnd {α : Type} {outcome : Except Ending α}
    (noStop : outcome ≠ .error .stop) : NeverStops (orEnd outcome : Process I α) := by
  cases outcome with
  | error which => exact neverStops_exit fun same => noStop (same ▸ rfl)
  | ok value => exact neverStops_pure value

private def stopRule (I : Interpretation vocabulary) : ProcessRule I where
  holds := Unstopped
  pure := unstopped_pure
  bind := unstopped_bind

/-- The rounds of a loop never stop where each round never stops. -/
theorem neverStops_rounds {σ : Type} (bound : Nat) {ι : Fin bound → Type}
    (body : (round : Fin bound) → σ → Process I (σ × ι round))
    (each : ∀ round state, NeverStops (body round state)) (initial : σ) :
    NeverStops (rounds bound body initial) :=
  unstopped_mono ((stopRule I).rounds_hold bound body (fun _ _ => True) (fun _ _ => True)
    (fun round state _ => unstopped_mono (each round state) fun _ _ => ⟨trivial, trivial⟩)
    initial trivial) fun _ _ => trivial

/-- The rounds of a search never stop where each round never stops. -/
theorem neverStops_search {σ ρ : Type} (bound : Nat) (body : Nat → σ → Process I (σ ⊕ ρ))
    (each : ∀ round state, NeverStops (body round state)) (initial : σ) :
    NeverStops (search bound body initial) :=
  unstopped_mono ((stopRule I).search_hold bound body (fun _ _ => True) (fun _ => True)
    (fun round state _ _ => unstopped_mono (each round state) fun next _ => by
      cases next <;> trivial)
    initial trivial) fun _ _ => trivial

/-- A body under a handler never stops where the body and every answer of the handler never
stop. -/
theorem neverStops_underPackage {α : Type}
    {handler : QueryImpl.Stateful (signature I) (operations I) (Val I.carrier)}
    (answers : ∀ operation state, NeverStops ((handler operation).run state))
    (body : Process I α) (never : NeverStops body) (start : Val I.carrier) :
    NeverStops ((simulateQ (underPackage I handler) body).run start) := by
  induction body using OracleComp.inductionOn generalizing start with
  | pure value => trivial
  | query_bind node continuation after =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    cases node with
    | inl operation =>
      change NeverStops ((handler operation).run start >>= _)
      exact neverStops_bind (answers operation start) fun result =>
        after result.1 (never result.1) result.2
    | inr which =>
      change NeverStops ((liftM (liftM ((signature I).query (.inr which)) :
        Process I (control.Range which)) : StateT (Val I.carrier) (Process I) _).run start >>= _)
      rw [StateT.run_monadLift, bind_assoc]
      exact never

/-! ## Values: where an outcome is no stop -/

/-- An outcome that is no stop, followed by outcomes that are none, is no stop. -/
theorem noStop_bind {α β : Type} {outcome : Except Ending α} {next : α → Except Ending β}
    (first : outcome ≠ .error .stop) (rest : ∀ value, next value ≠ .error .stop) :
    outcome >>= next ≠ .error .stop := by
  cases outcome with
  | error which =>
    exact fun same => first (congrArg Except.error (Except.error.inj same))
  | ok value => exact rest value

/-- A change of the value of an outcome that is no stop is no stop. -/
theorem noStop_map {α β : Type} {outcome : Except Ending α} (change : α → β)
    (first : outcome ≠ .error .stop) : change <$> outcome ≠ .error .stop := by
  cases outcome with
  | error which =>
    exact fun same => first (congrArg Except.error (Except.error.inj same))
  | ok value => exact nofun

/-- A value is no stop. -/
theorem ok_noStop {α : Type} (value : α) : (pure value : Except Ending α) ≠ .error .stop :=
  nofun

/-- What is out of scope is a fault, which is no stop. -/
theorem inScope_noStop {α : Type} (found : Option α) : inScope found ≠ .error .stop := by
  cases found <;> exact nofun

/-- A size with no value is a fault, which is no stop. -/
theorem sized_noStop (naturals indices : List Nat) (size : Size) :
    sized naturals indices size ≠ .error .stop := by
  unfold sized
  split <;> exact nofun

/-- Outcomes in turn, none of which is a stop, are no stop. -/
theorem mapM_noStop {α β : Type} {each : α → Except Ending β}
    (noStop : ∀ item, each item ≠ .error .stop) :
    (items : List α) → items.mapM each ≠ .error .stop
  | [] => nofun
  | item :: rest => by
    rw [List.mapM_cons]
    exact noStop_bind (noStop item) fun _ =>
      noStop_bind (mapM_noStop noStop rest) fun _ => nofun

/-- A natural with no subtraction and no division has a strict value wherever its positions
are in scope. -/
theorem NatExpr.eval?_isSome_of_total (naturals indices : List Nat) :
    (value : NatExpr) → value.total = true →
    value.wellScoped naturals.length indices.length = true →
    (value.eval? naturals indices).isSome = true
  | .literal _, _, _ => rfl
  | .parameter position, _, within => by
    simpa [NatExpr.eval?, NatExpr.wellScoped] using within
  | .index depth, _, within => by
    simpa [NatExpr.eval?, NatExpr.wellScoped] using within
  | .add left right, total, within | .mul left right, total, within
  | .pow left right, total, within => by
    simp only [NatExpr.total, NatExpr.wellScoped, Bool.and_eq_true] at total within
    have first := NatExpr.eval?_isSome_of_total naturals indices left total.1 within.1
    have second := NatExpr.eval?_isSome_of_total naturals indices right total.2 within.2
    obtain ⟨_, first⟩ := Option.isSome_iff_exists.mp first
    obtain ⟨_, second⟩ := Option.isSome_iff_exists.mp second
    simp [NatExpr.eval?, first, second]
  | .bitLength inner, total, within => by
    simp only [NatExpr.total, NatExpr.wellScoped] at total within
    obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp
      (NatExpr.eval?_isSome_of_total naturals indices inner total within)
    simp [NatExpr.eval?, found]
  | .sub _ _, total, _ | .div _ _, total, _ => by simp [NatExpr.total] at total

/-- The strict value of a natural with no subtraction and no division is no stop. -/
theorem strict_noStop (naturals indices : List Nat) (value : NatExpr)
    (total : value.total = true) : strict naturals indices value ≠ .error .stop := by
  unfold strict
  cases found : value.eval? naturals indices with
  | some size => exact nofun
  | none =>
    by_cases within : value.wellScoped naturals.length indices.length = true
    · have has := NatExpr.eval?_isSome_of_total naturals indices value total within
      rw [found] at has
      exact nomatch has
    · simp [within]

/-- A function that a vocabulary which the interpretation's holds declares unguarded gives no
stop. -/
theorem Interpretation.apply_noStop (I : Interpretation vocabulary) {part : Vocabulary}
    (held : vocabulary.holds part = true) {key : Key} (total : part.guarded key = false)
    (statics : Statics) (arguments : List (Val I.carrier)) :
    I.apply key statics arguments ≠ .error .stop := by
  unfold Vocabulary.guarded at total
  cases found : part.functionInScope? key with
  | none => simp [found] at total
  | some declaration =>
    simp only [found, Option.map_some, Option.getD_some] at total
    obtain ⟨meaning, typed⟩ :=
      I.typed?_of_functionInScope? (Vocabulary.functionInScope?_of_holds held found)
    unfold Interpretation.apply
    rw [typed]
    change meaning.call statics arguments ≠ .error .stop
    unfold FunctionMeaning.call
    split
    · refine noStop_bind (inScope_noStop _) fun values => ?_
      unfold FunctionMeaning.finish inDomain
      rw [total]
      split <;> exact nofun
    · exact nofun

/-- The value of an expression that cannot stop is no stop. -/
theorem evalExpression_noStop (I : Interpretation vocabulary) (environment : Environment I)
    (naturals indices : List Nat) (values : List (Val I.carrier)) (guarded : Key → Bool)
    (functions : ∀ key, guarded key = false → ∀ statics arguments,
      I.apply key statics arguments ≠ .error .stop) :
    (value : Expression) → value.stopFree guarded = true →
    evalExpression I environment naturals indices values value ≠ .error .stop
  | .function key statics arguments, free => by
    simp only [Expression.stopFree, Bool.not_eq_true'] at free
    simp only [evalExpression]
    exact noStop_bind (mapM_noStop (sized_noStop naturals indices) _) fun _ =>
      noStop_bind (inScope_noStop _) fun _ => functions key free _ _
  | .natural value, free => by
    simp only [Expression.stopFree] at free
    simp only [evalExpression]
    exact noStop_map _ (strict_noStop naturals indices value free)
  | .boolean _, _ | .bytes _, _ => nofun
  | .tuple _, _ | .inject _ _, _ | .sequence _, _ => by
    simp only [evalExpression]
    exact noStop_map _ (inScope_noStop _)
  | .project tuple position, _ => by
    simp only [evalExpression]
    split
    · exact inScope_noStop _
    · exact nofun
  | .handleName _, _ => by
    simp only [evalExpression]
    split <;> exact nofun
  | .namedHandle _ _ _, _ => by
    simp only [evalExpression]
    refine noStop_bind (mapM_noStop (sized_noStop naturals indices) _) fun _ => ?_
    split <;> exact nofun

/-- An operation of code, performed, never stops. -/
theorem evalOperation_neverStops (I : Interpretation vocabulary) (environment : Environment I)
    (naturals indices : List Nat) (values : List (Val I.carrier)) (key : OperationKey)
    (statics : StaticArgs) (arguments : List Nat) :
    NeverStops (evalOperation I environment naturals indices values key statics arguments) := by
  unfold evalOperation
  split
  · exact neverStops_map _ (neverStops_perform _)
  · rename_i which ended
    refine neverStops_exit fun same => ?_
    subst same
    refine noStop_bind (mapM_noStop (sized_noStop naturals indices) _) (fun _ =>
      noStop_bind (inScope_noStop _) fun _ => ?_) ended
    unfold Operation.ofValues
    split
    · exact nofun
    · split
      · split <;> exact nofun
      · exact nofun

/-! ## What fills an environment -/

/-- What an environment links never stops: no meaning in a slot stops, and no package stops
where it is installed or where its handler answers. -/
structure Environment.NeverStops (environment : Environment I) : Prop where
  slots : ∀ (position : Nat) (callee : Meaning I), environment.slots[position]? = some callee →
    ∀ sizes values, Demonstrandum.NeverStops (callee sizes values)
  installs : ∀ (position : Nat) (install : PackageMeaning I),
    environment.packages[position]? = some install →
    ∀ sizes values, install sizes values ≠ Except.error Ending.stop
  handlers : ∀ (position : Nat) (install : PackageMeaning I),
    environment.packages[position]? = some install →
    ∀ sizes values handler, install sizes values = Except.ok handler →
      ∀ operation state, Demonstrandum.NeverStops ((handler operation).run state)

/-! ## The constructs -/

/-- A call never stops where what fills the slots never does. -/
theorem callMeaning_neverStops {environment : Environment I} (fillers : environment.NeverStops)
    (naturals indices : List Nat) (values : List (Val I.carrier)) (position : Nat)
    (static : List Size) (arguments : List Nat) :
    NeverStops (callMeaning environment naturals indices values position static arguments) := by
  unfold callMeaning
  cases slot : environment.slots[position]? with
  | none => exact neverStops_exit nofun
  | some callee =>
    have noStop := mapM_noStop (sized_noStop naturals indices) static
    cases sized : static.mapM (sized naturals indices) with
    | error which =>
      exact neverStops_exit fun same => noStop (sized.trans (same ▸ rfl))
    | ok sizes =>
      cases valued : valuesAt values arguments with
      | none => exact neverStops_exit nofun
      | some found => exact fillers.slots position callee slot _ _

/-- A branch never stops where no arm does. -/
theorem branchMeaning_neverStops (form : BranchForm) (subject : Option (Val I.carrier))
    (count : Nat) (values : List (Val I.carrier))
    (arm : Nat → List (Val I.carrier) → Process I (Val I.carrier))
    (arms : ∀ position values, NeverStops (arm position values)) :
    NeverStops (branchMeaning form subject count values arm) := by
  unfold branchMeaning
  split
  · exact arms _ _
  · exact arms _ _
  · exact arms _ _
  · exact arms _ _
  · exact neverStops_exit nofun

/-- A loop never stops where no round does. -/
theorem loopMeaning_neverStops (naturals indices : List Nat) (values : List (Val I.carrier))
    (bound : Size) (initial : Nat) (over : List Nat)
    (round : Nat → Nat → Val I.carrier → List (Val I.carrier) → Process I (Val I.carrier))
    (rounds : ∀ done after carried items, NeverStops (round done after carried items)) :
    NeverStops (loopMeaning naturals indices values bound initial over round) := by
  unfold loopMeaning
  split
  · refine neverStops_map _ (neverStops_rounds _ _ (fun index carried => ?_) _)
    split
    · refine neverStops_bind (rounds _ _ _ _) fun result => ?_
      split
      · exact neverStops_pure _
      · exact neverStops_exit nofun
    · exact neverStops_exit nofun
  · rename_i which ended
    refine neverStops_exit fun same => ?_
    subst same
    exact noStop_bind (inScope_noStop _) (fun _ =>
      noStop_bind (sized_noStop naturals indices bound) fun _ =>
        noStop_bind (inScope_noStop _) fun _ => ok_noStop _) ended

/-- A search never stops where no round does. -/
theorem searchMeaning_neverStops (naturals indices : List Nat) (values : List (Val I.carrier))
    (bound : Size) (initial : Nat) (over : List Nat)
    (round : Nat → Nat → Val I.carrier → List (Val I.carrier) → Process I (Val I.carrier))
    (rounds : ∀ done after carried items, NeverStops (round done after carried items)) :
    NeverStops (searchMeaning naturals indices values bound initial over round) := by
  unfold searchMeaning
  split
  · refine neverStops_map _ (neverStops_search _ _ (fun index carried => ?_) _)
    split
    · refine neverStops_bind (rounds _ _ _ _) fun result => ?_
      split
      · exact neverStops_pure _
      · exact neverStops_pure _
      · exact neverStops_exit nofun
    · exact neverStops_exit nofun
  · rename_i which ended
    refine neverStops_exit fun same => ?_
    subst same
    exact noStop_bind (inScope_noStop _) (fun _ =>
      noStop_bind (sized_noStop naturals indices bound) fun _ =>
        noStop_bind (inScope_noStop _) fun _ => ok_noStop _) ended

/-- A body under a package never stops where the body and what fills the packages never do. -/
theorem runMeaning_neverStops {environment : Environment I} (fillers : environment.NeverStops)
    (naturals indices : List Nat) (values : List (Val I.carrier)) (position : Nat)
    (static : List Size) (arguments : List Nat) (state : Nat) (body : Process I (Val I.carrier))
    (never : NeverStops body) :
    NeverStops (runMeaning environment naturals indices values position static arguments state
      body) := by
  unfold runMeaning
  cases package : environment.packages[position]? with
  | none => exact neverStops_exit nofun
  | some install =>
    have noStop := mapM_noStop (sized_noStop naturals indices) static
    cases sized : static.mapM (sized naturals indices) with
    | error which =>
      exact neverStops_exit fun same => noStop (sized.trans (same ▸ rfl))
    | ok sizes =>
      cases valued : valuesAt values arguments with
      | none => exact neverStops_exit nofun
      | some found =>
        cases started : values[state]? with
        | none => exact neverStops_exit nofun
        | some start =>
          cases installed : install sizes found with
          | error which =>
            have never := fillers.installs position install package sizes found
            simp only [inScope, bind, Except.bind]
            rw [installed]
            exact neverStops_exit fun same => never (installed.trans (same ▸ rfl))
          | ok handler =>
            simp only [inScope, bind, Except.bind, pure, Except.pure]
            rw [installed]
            exact neverStops_map _ (neverStops_underPackage
              (fillers.handlers position install package sizes found handler installed) body
              never start)

/-! ## The induction over the code -/

section Code

variable (I) (guarded : Key → Bool)

mutual

/-- A statement that cannot stop never stops, where what the environment links never does. -/
theorem evalStatement_neverStops (functions : ∀ key, guarded key = false → ∀ statics arguments,
      I.apply key statics arguments ≠ .error .stop)
    (environment : Environment I) (fillers : environment.NeverStops) (naturals : List Nat) :
    (statement : Statement) → statement.stopFree guarded = true →
    ∀ indices values, NeverStops (evalStatement I environment naturals statement indices values)
  | .compute _ value, free, indices, values => by
    rw [evalStatement_compute]
    exact neverStops_orEnd (evalExpression_noStop I environment naturals indices values guarded
      functions value (by simpa only [Statement.stopFree] using free))
  | .call _ slot given arguments, _, indices, values => by
    rw [evalStatement_call]
    exact callMeaning_neverStops fillers naturals indices values slot given arguments
  | .op _ key statics arguments, _, indices, values => by
    rw [evalStatement_op]
    exact evalOperation_neverStops I environment naturals indices values key statics arguments
  | .exit .stop, free, _, _ => by simp [Statement.stopFree] at free
  | .exit .reject, _, _, _ => by
    rw [evalStatement_exit]
    exact neverStops_exit nofun
  | .branch _ form subject arms, free, indices, values => by
    rw [evalStatement_branch]
    exact branchMeaning_neverStops form _ _ values _ fun position values =>
      evalArm_neverStops functions environment fillers naturals arms
        (by simpa only [Statement.stopFree] using free) position indices values
  | .loop _ bound _ initial over _ body, free, indices, values => by
    rw [evalStatement_loop]
    exact loopMeaning_neverStops naturals indices values bound initial over _
      fun done after carried items =>
        evalBody_neverStops functions environment fillers naturals body
          (by simpa only [Statement.stopFree] using free) _ _
  | .search _ bound _ initial over _ body, free, indices, values => by
    rw [evalStatement_search]
    exact searchMeaning_neverStops naturals indices values bound initial over _
      fun done after carried items =>
        evalBody_neverStops functions environment fillers naturals body
          (by simpa only [Statement.stopFree] using free) _ _
  | .run _ body package given arguments state, free, indices, values => by
    rw [evalStatement_run]
    exact runMeaning_neverStops fillers naturals indices values package given arguments state _
      (evalBody_neverStops functions environment fillers naturals body
        (by simpa only [Statement.stopFree] using free) indices values)
termination_by structural statement => statement

/-- A body that cannot stop never stops. -/
theorem evalBody_neverStops (functions : ∀ key, guarded key = false → ∀ statics arguments,
      I.apply key statics arguments ≠ .error .stop)
    (environment : Environment I) (fillers : environment.NeverStops) (naturals : List Nat) :
    (body : Body) → body.stopFree guarded = true →
    ∀ indices values, NeverStops (evalBody I environment naturals body indices values)
  | .mk statements result, free, indices, values => by
    rw [evalBody_mk]
    exact evalStatements_neverStops functions environment fillers naturals statements
      (by simpa only [Body.stopFree] using free) result indices values
termination_by structural body => body

/-- Statements that cannot stop never stop. -/
theorem evalStatements_neverStops (functions : ∀ key, guarded key = false → ∀ statics arguments,
      I.apply key statics arguments ≠ .error .stop)
    (environment : Environment I) (fillers : environment.NeverStops) (naturals : List Nat) :
    (statements : List Statement) → Statement.stopFreeAll guarded statements = true →
    ∀ result indices values,
      NeverStops (evalStatements I environment naturals statements result indices values)
  | [], _, result, indices, values => by
    rw [evalStatements_nil]
    exact neverStops_orEnd (inScope_noStop _)
  | statement :: rest, free, result, indices, values => by
    simp only [Statement.stopFreeAll, Bool.and_eq_true] at free
    rw [evalStatements_cons]
    exact neverStops_bind
      (evalStatement_neverStops functions environment fillers naturals statement free.1 indices
        values)
      fun value => evalStatements_neverStops functions environment fillers naturals rest free.2
        result indices (value :: values)
termination_by structural statements => statements

/-- An arm of bodies that cannot stop never stops. -/
theorem evalArm_neverStops (functions : ∀ key, guarded key = false → ∀ statics arguments,
      I.apply key statics arguments ≠ .error .stop)
    (environment : Environment I) (fillers : environment.NeverStops) (naturals : List Nat) :
    (arms : List Body) → Body.stopFreeAll guarded arms = true →
    ∀ position indices values,
      NeverStops (evalArm I environment naturals arms position indices values)
  | [], _, position, indices, values => by
    rw [evalArm_nil]
    exact neverStops_exit nofun
  | arm :: rest, free, 0, indices, values => by
    simp only [Body.stopFreeAll, Bool.and_eq_true] at free
    rw [evalArm_zero]
    exact evalBody_neverStops functions environment fillers naturals arm free.1 indices values
  | arm :: rest, free, position + 1, indices, values => by
    simp only [Body.stopFreeAll, Bool.and_eq_true] at free
    rw [evalArm_succ]
    exact evalArm_neverStops functions environment fillers naturals rest free.2 position indices
      values
termination_by structural arms => arms

end

end Code

/-! ## A definition and a package in an environment -/

/-- Each of bodies that cannot stop cannot stop. -/
theorem Body.stopFree_of_stopFreeAll (guarded : Key → Bool) :
    (bodies : List Body) → Body.stopFreeAll guarded bodies = true →
    ∀ body ∈ bodies, body.stopFree guarded = true
  | [], _ => fun _ absent => nomatch absent
  | first :: rest, free => by
    simp only [Body.stopFreeAll, Bool.and_eq_true] at free
    intro body member
    cases member with
    | head => exact free.1
    | tail _ inside => exact Body.stopFree_of_stopFreeAll guarded rest free.2 body inside

/-- The meaning of a definition whose body cannot stop never stops, where what the environment
links never does. The functions that the body may apply are unguarded in the definition's
vocabulary, which the interpretation's holds wherever the body runs. -/
theorem eval_neverStops (I : Interpretation vocabulary) {environment : Environment I}
    (fillers : environment.NeverStops) (definition : Def)
    (free : definition.body.stopFree definition.vocabulary.guarded = true)
    (naturals : List Nat) (values : List (Val I.carrier)) :
    NeverStops (eval I environment definition naturals values) := by
  unfold eval
  split
  · rename_i given
    simp only [Bool.and_eq_true] at given
    exact evalBody_neverStops I _ (fun key total => I.apply_noStop given.1.1 total)
      environment fillers naturals definition.body free [] values.reverse
  · exact neverStops_exit nofun

/-- The meaning of a package whose operations cannot stop: no stop where it is installed, and
no stop in what its handler answers, where what the environment links never stops. -/
theorem evalPackage_neverStops (I : Interpretation vocabulary) {environment : Environment I}
    (fillers : environment.NeverStops) (package : Package)
    (free : Body.stopFreeAll package.vocabulary.guarded (package.operations.map (·.2)) = true)
    (naturals : List Nat) (values : List (Val I.carrier)) :
    evalPackage I environment package naturals values ≠ .error .stop ∧
      ∀ handler, evalPackage I environment package naturals values = .ok handler →
        ∀ operation state, NeverStops ((handler operation).run state) := by
  unfold evalPackage
  split
  · rename_i given
    simp only [Bool.and_eq_true] at given
    refine ⟨nofun, fun handler installed operation state => ?_⟩
    cases installed
    change NeverStops (match package.body? operation.declaration.key with
      | none => _
      | some body => _)
    cases found : package.body? operation.declaration.key with
    | none => exact neverStops_map _ (neverStops_perform operation)
    | some body =>
      have member : body ∈ package.operations.map (·.2) := by
        unfold Package.body? at found
        obtain ⟨entry, at_, rfl⟩ := Option.map_eq_some_iff.mp found
        exact List.mem_map.mpr ⟨entry, List.mem_of_find?_eq_some at_, rfl⟩
      have widened : Environment.NeverStops { environment with
          families := environment.families ++ operation.statics.families } :=
        ⟨fillers.slots, fillers.installs, fillers.handlers⟩
      refine neverStops_bind (evalBody_neverStops I _
        (fun key total => I.apply_noStop given.1.1 total) _ widened _ body
        (Body.stopFree_of_stopFreeAll _ _ free body member) _ _) fun result => ?_
      split
      · exact neverStops_map _ (neverStops_orEnd (inScope_noStop _))
      · exact neverStops_exit nofun
  · exact ⟨nofun, nofun⟩

/-! ## Code in hand -/

mutual

/-- **Code that cannot stop never stops**: no path of the meaning of code that the check of
totality admits ends with a stop, at any naturals and values, whatever replies what it
performs gets. -/
theorem meaning_neverStops (I : Interpretation vocabulary) :
    (code : Resolved) → code.stopFree = true →
    ∀ given values, NeverStops (meaning I code given values)
  | .mk definition own families interfaces slots packages, free => by
    simp only [Resolved.stopFree, Bool.and_eq_true] at free
    intro given values
    rw [meaning_mk]
    split
    · exact eval_neverStops I
        ⟨meanings_neverStops I slots free.1.2 _,
          fun position install found sizes values =>
            (packageMeanings_neverStops I packages free.2 _ position install found sizes
              values).1,
          fun position install found sizes values =>
            (packageMeanings_neverStops I packages free.2 _ position install found sizes
              values).2⟩
        definition free.1.1 _ values
    · exact neverStops_exit nofun
termination_by structural code => code

/-- A package in hand that cannot stop: no stop where it is installed, and no stop in what its
handler answers. -/
theorem packageMeaning_neverStops (I : Interpretation vocabulary) :
    (code : ResolvedPackage) → code.stopFree = true →
    ∀ given values, packageMeaning I code given values ≠ .error .stop ∧
      ∀ handler, packageMeaning I code given values = .ok handler →
        ∀ operation state, NeverStops ((handler operation).run state)
  | .mk package own families interfaces slots packages, free => by
    simp only [ResolvedPackage.stopFree, Bool.and_eq_true] at free
    intro given values
    rw [packageMeaning_mk]
    split
    · exact evalPackage_neverStops I
        ⟨meanings_neverStops I slots free.1.2 _,
          fun position install found sizes values =>
            (packageMeanings_neverStops I packages free.2 _ position install found sizes
              values).1,
          fun position install found sizes values =>
            (packageMeanings_neverStops I packages free.2 _ position install found sizes
              values).2⟩
        package free.1.1 _ values
    · exact ⟨nofun, nofun⟩
termination_by structural code => code

/-- What fills slots with code that cannot stop never stops. -/
theorem meanings_neverStops (I : Interpretation vocabulary) :
    (slots : List (Resolved × List Size)) → stopFreeSlots slots = true →
    ∀ (own : List Nat) (position : Nat) (callee : Meaning I),
      (meanings I own slots)[position]? = some callee →
      ∀ sizes values, NeverStops (callee sizes values)
  | [], _ => fun _ _ _ found => by simp [meanings_nil] at found
  | (filler, leading) :: rest, free => by
    simp only [stopFreeSlots, Bool.and_eq_true] at free
    have here := meaning_neverStops I filler free.1
    have later := meanings_neverStops I rest free.2
    intro own position callee found sizes values
    rw [meanings_cons] at found
    cases position with
    | zero =>
      cases Option.some.inj found
      change NeverStops (match leading.mapM (sized own []) with
        | .ok sizes' => _
        | .error which => _)
      have noStop := mapM_noStop (sized_noStop own []) leading
      cases sized : leading.mapM (sized own []) with
      | ok sizes' => exact here _ values
      | error which => exact neverStops_exit fun same => noStop (sized.trans (same ▸ rfl))
    | succ position => exact later own position callee found sizes values
termination_by structural slots => slots

/-- What fills packages with code that cannot stop: no stop where one is installed, and no
stop in what its handler answers. -/
theorem packageMeanings_neverStops (I : Interpretation vocabulary) :
    (packages : List (ResolvedPackage × List Size)) → stopFreePackages packages = true →
    ∀ (own : List Nat) (position : Nat) (install : PackageMeaning I),
      (packageMeanings I own packages)[position]? = some install →
      ∀ sizes values, install sizes values ≠ .error .stop ∧
        ∀ handler, install sizes values = .ok handler →
          ∀ operation state, NeverStops ((handler operation).run state)
  | [], _ => fun _ _ _ found => by simp [packageMeanings_nil] at found
  | (filler, leading) :: rest, free => by
    simp only [stopFreePackages, Bool.and_eq_true] at free
    have here := packageMeaning_neverStops I filler free.1
    have later := packageMeanings_neverStops I rest free.2
    intro own position install found sizes values
    rw [packageMeanings_cons] at found
    cases position with
    | zero =>
      cases Option.some.inj found
      change (leading.mapM (sized own [])).bind _ ≠ .error .stop ∧
        ∀ handler, (leading.mapM (sized own [])).bind _ = .ok handler → _
      have noStop := mapM_noStop (sized_noStop own []) leading
      cases sized : leading.mapM (sized own []) with
      | ok sizes' => exact here _ values
      | error which =>
        exact ⟨fun same => noStop (sized.trans (congrArg Except.error (Except.error.inj same))),
          nofun⟩
    | succ position => exact later own position install found sizes values
termination_by structural packages => packages

end

end

end Demonstrandum
