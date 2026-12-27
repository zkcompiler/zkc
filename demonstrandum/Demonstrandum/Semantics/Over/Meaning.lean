module

public import Demonstrandum.Semantics.Checked.Package
public import Demonstrandum.Semantics.Over
import Demonstrandum.Semantics.Checked.Body
import Demonstrandum.Semantics.Checked.Law
import Demonstrandum.Semantics.Checked.Operation
import Demonstrandum.Semantics.Checked.SafeLaws
import Demonstrandum.Semantics.Checked.Strict
import Demonstrandum.Semantics.Function
import Demonstrandum.Semantics.PackageStep
import Demonstrandum.Semantics.Steps

/-!
# What code means depends on its own vocabulary alone

Code in hand that passes the check in a vocabulary has the meaning that it has there at every
interpretation that holds the vocabulary and gives its functions the same meanings (`meaning_over`).
So what a text's code means can be said at the vocabulary of the text, and it is said of every
deployment that has this vocabulary with the same meanings, whatever other units stand in it.

The two sides are processes. They are the same at all static naturals and all values, those at which
code ends with a fault among them, and also where the code runs under packages: an installed package
answers alike at both (`packageMeaning_over`). Of a package nothing is asked but its check, which
the check of the code has in it.

Both premises are needed. Code that calls a function which the smaller vocabulary does not have ends
there with a fault, and may have a value at the interpretation. And an interpretation that gives a
function another meaning gives the code another one.

The law says which process code is. It says nothing of what answers the operations of the process,
as what a table of a hash holds or how a coin is drawn. So of a run under the services of a
deployment it says that the process that runs is this one, and no more.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v small : Vocabulary} {I : Interpretation v} {checked : small.check = .ok ()}
  {functions : FunctionMeanings I.carrier small.functions}

section Code

variable (held : v.holds small = true)

/-! ## Expressions and operations -/

/-- An expression reads functions that the smaller vocabulary has in scope, so it has one value. -/
theorem evalExpression_over (has : I.Has small.functions functions) {place : Place}
    (holds : small.holds place.vocabulary = true) {wide : Environment I}
    {narrow : Environment (I.over small checked functions)}
    (families : wide.families = narrow.families) {indices : Nat} {context : List Ty} {type : Ty}
    {expression : Expression}
    (passes : place.checkExpression indices context type expression = .ok ())
    (naturals localIndices : List Nat) (values : List (Val I.carrier)) :
    evalExpression I wide naturals localIndices values expression =
      evalExpression (I.over small checked functions) narrow naturals localIndices values
        expression := by
  cases expression with
  | function key statics arguments =>
    simp only [Place.checkExpression] at passes
    split at passes
    · cases passes
    rename_i declaration found
    simp only [evalExpression, families, Interpretation.apply_over (checked := checked) has
      (Vocabulary.functionInScope?_of_holds holds found)]
  | namedHandle kind statics name =>
    simp only [evalExpression, families]
    refine bind_congr fun sizes => ?_
    cases values[name]? with
    | none => rfl
    | some value => cases value <;> rfl
  | project tuple position =>
    simp only [evalExpression]
    cases values[tuple]? with
    | none => rfl
    | some value => cases value <;> rfl
  | handleName handle =>
    simp only [evalExpression]
    cases values[handle]? with
    | none => rfl
    | some value => cases value <;> rfl
  | _ => rfl

/-- A checked statement that asks an operation asks the same one at both, or ends in one way. -/
theorem evalOperation_over {place : Place} {bindings : List (List OperationKey)}
    {wide : Environment I} {narrow : Environment (I.over small checked functions)}
    {naturals : List Nat} (families : wide.families = narrow.families)
    (fits : Fits (I.over small checked functions) place bindings narrow naturals)
    {allowed : Interface} {indices : List Nat} {context : List Ty} {type : Ty} {key : OperationKey}
    {statics : StaticArgs} {arguments : List Nat}
    (passes : place.checkStatement allowed indices.length context
      (.op type key statics arguments) = .ok ()) (values : List (Val I.carrier)) :
    evalOperation I wide naturals indices values key statics arguments =
      Process.widen held (evalOperation (I.over small checked functions) narrow naturals indices
        values key statics arguments) := by
  obtain ⟨declaration, found, admitted⟩ := admits_of_check _ fits passes
  have sizes : statics.naturals.mapM (sized naturals indices) =
      .ok (statics.naturals.map (·.eval naturals indices)) := by
    simp only [Place.checkStatement] at passes
    split at passes
    · exact nomatch passes
    have rules := holds_of_firstRefused _ passes
    simp only [Place.staticRules, OperationStatics.signature, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.length_map,
      beq_iff_eq] at rules
    obtain ⟨-, -, formed, -⟩ := rules
    have within := Place.wellScoped_of_sizesAll formed
    rw [← fits.naturals] at within
    exact mapM_sized_of_wellScoped _ _ _ within
  unfold evalOperation
  simp only [sizes, bind, Except.bind, families]
  cases inScope (valuesAt values arguments) with
  | error which => exact (Process.widen_exit held which).symm
  | ok read =>
    simp only [Operation.ofValues_over (I := I) (checked := checked) (functions := functions) held
      found admitted read]
    cases Operation.ofValues (I.over small checked functions) key _ _ read with
    | error which => exact (Process.widen_exit held which).symm
    | ok operation =>
      simp only [Except.map, Process.widen_map]
      rfl

/-! ## What holds code -/

/-- A handler of the larger interpretation answers each operation of the smaller as a handler
there does. -/
def Widened (wide : PackageHandler I) (narrow : PackageHandler (I.over small checked functions)) :
    Prop :=
  ∀ (operation : Operation (I.over small checked functions)) (state : PackageState I),
    (wide (operation.widen held)).run state = Process.widen held ((narrow operation).run state)

/-- Two installations at the same naturals and values: both end the run in one way, or both give a
handler, and the one answers as the other. -/
def Installed : Except Ending (PackageHandler I) →
    Except Ending (PackageHandler (I.over small checked functions)) → Prop
  | .ok wide, .ok narrow => Widened held wide narrow
  | .error which, .error other => which = other
  | _, _ => False

/-- What linking binds at the larger interpretation is what it binds at the smaller. -/
structure Environment.Widened (wide : Environment I)
    (narrow : Environment (I.over small checked functions)) : Prop where
  families : wide.families = narrow.families
  slots : wide.slots = narrow.slots.map fun callee sizes values =>
    Process.widen held (callee sizes values)
  packages : List.Forall₂ (fun install inner => ∀ sizes values,
    Installed held (install sizes values) (inner sizes values)) wide.packages narrow.packages

private theorem underPackage_perform {w : Vocabulary} {K : Interpretation w}
    (handler : PackageHandler K) (operation : Operation K) {α : Type}
    (rest : El K.carrier operation.reply → Process K α) (state : PackageState K) :
    (simulateQ (underPackage K handler) (perform operation >>= rest)).run state =
      (handler operation).run state >>= fun result =>
        (simulateQ (underPackage K handler) (rest result.1)).run result.2 := by
  rw [simulateQ_bind, StateT.run_bind]
  exact congrArg (· >>= _) (congrArg (fun step => StateT.run step state) (simulateQ_spec_query _ _))

private theorem underPackage_end {w : Vocabulary} {K : Interpretation w}
    (handler : PackageHandler K) (which : Ending) {α : Type}
    (rest : (signature K).Range (.inr which) → Process K α) (state : PackageState K) :
    (simulateQ (underPackage K handler) ((liftM ((signature K).query (.inr which)) :
      Process K ((signature K).Range (.inr which))) >>= rest)).run state = exit which := by
  rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  change ((liftM (liftM ((signature K).query (.inr which)) : Process K (control.Range which)) :
    StateT (PackageState K) (Process K) _).run state >>= _) = _
  rw [StateT.run_monadLift, bind_assoc]
  exact congrArg _ (funext fun impossible => nomatch (impossible : Empty))

private theorem underPackage_over_perform {wide : PackageHandler I}
    {narrow : PackageHandler (I.over small checked functions)} (same : Widened held wide narrow)
    {α : Type} (operation : Operation (I.over small checked functions))
    (rest : El I.carrier operation.reply → Process (I.over small checked functions) α)
    (after : ∀ reply state,
      (simulateQ (underPackage I wide) (Process.widen held (rest reply))).run state =
        Process.widen held ((simulateQ (underPackage _ narrow) (rest reply)).run state))
    (state : PackageState I) :
    (simulateQ (underPackage I wide) (Process.widen held (perform operation >>= rest))).run state =
      Process.widen held
        ((simulateQ (underPackage _ narrow) (perform operation >>= rest)).run state) := by
  rw [Process.widen_bind, Process.widen_perform]
  refine (underPackage_perform wide (operation.widen held) _ state).trans ?_
  rw [underPackage_perform narrow operation rest state, Process.widen_bind, same operation state]
  exact bind_congr fun result => after result.1 result.2

/-- A process under a package is the same process under a package that answers alike. -/
theorem underPackage_over {wide : PackageHandler I}
    {narrow : PackageHandler (I.over small checked functions)} (same : Widened held wide narrow)
    {α : Type} (process : Process (I.over small checked functions) α) (state : PackageState I) :
    (simulateQ (underPackage I wide) (Process.widen held process)).run state =
      Process.widen held ((simulateQ (underPackage _ narrow) process).run state) := by
  induction process using OracleComp.inductionOn generalizing state with
  | pure value => rfl
  | query_bind node rest ih =>
    cases node with
    | inl operation => exact underPackage_over_perform held same operation rest ih state
    | inr which =>
      have ends : ((liftM ((signature (I.over small checked functions)).query (.inr which)) :
          Process (I.over small checked functions) _) >>= rest) = exit which :=
        congrArg _ (funext fun impossible => nomatch (impossible : Empty))
      refine Eq.trans ?_ (congrArg (Process.widen held)
        (underPackage_end narrow which rest state)).symm
      rw [ends, Process.widen_exit, Process.widen_exit]
      exact underPackage_end wide which _ state

variable {wide : Environment I} {narrow : Environment (I.over small checked functions)}

/-- A call of a slot is the call of the same process. -/
theorem callMeaning_over (same : wide.Widened held narrow) (naturals indices : List Nat)
    (values : List (Val I.carrier)) (position : Nat) (static : List Size) (arguments : List Nat) :
    callMeaning wide naturals indices values position static arguments =
      Process.widen held
        (callMeaning narrow naturals indices values position static arguments) := by
  unfold callMeaning
  rw [same.slots, List.getElem?_map]
  cases narrow.slots[position]? with
  | none => exact (Process.widen_exit held _).symm
  | some callee =>
    cases static.mapM (sized naturals indices) with
    | error which => exact (Process.widen_exit held which).symm
    | ok sizes =>
      cases inScope (valuesAt values arguments) with
      | error which => exact (Process.widen_exit held which).symm
      | ok read => rfl

/-- A branch over arms that are the same processes is the same process. -/
theorem branchMeaning_over (form : BranchForm) (subject : Option (Val I.carrier)) (count : Nat)
    (values : List (Val I.carrier))
    {arm : Nat → List (Val I.carrier) → Process I (Val I.carrier)}
    {inner : Nat → List (Val I.carrier) →
      Process (I.over small checked functions) (Val I.carrier)}
    (same : ∀ position values, arm position values = Process.widen held (inner position values)) :
    branchMeaning form subject count values arm =
      Process.widen held (branchMeaning (I := I.over small checked functions) form subject count
        values inner) := by
  unfold branchMeaning
  split <;> simp [same]

/-- A loop over rounds that are the same processes is the same process. -/
theorem loopMeaning_over (naturals indices : List Nat) (values : List (Val I.carrier))
    (bound : Size) (initial : Nat) (over : List Nat)
    {round : Nat → Nat → Val I.carrier → List (Val I.carrier) → Process I (Val I.carrier)}
    {inner : Nat → Nat → Val I.carrier → List (Val I.carrier) →
      Process (I.over small checked functions) (Val I.carrier)}
    (same : ∀ done after carried items,
      round done after carried items = Process.widen held (inner done after carried items)) :
    loopMeaning naturals indices values bound initial over round =
      Process.widen held (loopMeaning (I := I.over small checked functions) naturals indices values
        bound initial over inner) := by
  unfold loopMeaning
  cases inScope values[initial]? with
  | error which => exact (Process.widen_exit held which).symm
  | ok start =>
    cases sized naturals indices bound with
    | error which => exact (Process.widen_exit held which).symm
    | ok count =>
      cases inScope (valuesAt values over) with
      | error which => exact (Process.widen_exit held which).symm
      | ok read =>
        show (_ <$> rounds count _ start : Process I _) =
          Process.widen held (_ <$> rounds count _ start)
        rw [Process.widen_map, Process.widen_rounds]
        congr 2
        funext index carried
        cases itemsAt read index.val with
        | none => exact (Process.widen_exit held _).symm
        | some items =>
          simp only [same, Process.widen_bind]
          refine bind_congr fun value => ?_
          split
          · rfl
          · exact (Process.widen_exit held _).symm

/-- A search over rounds that are the same processes is the same process. -/
theorem searchMeaning_over (naturals indices : List Nat) (values : List (Val I.carrier))
    (bound : Size) (initial : Nat) (over : List Nat)
    {round : Nat → Nat → Val I.carrier → List (Val I.carrier) → Process I (Val I.carrier)}
    {inner : Nat → Nat → Val I.carrier → List (Val I.carrier) →
      Process (I.over small checked functions) (Val I.carrier)}
    (same : ∀ done after carried items,
      round done after carried items = Process.widen held (inner done after carried items)) :
    searchMeaning naturals indices values bound initial over round =
      Process.widen held (searchMeaning (I := I.over small checked functions) naturals indices
        values bound initial over inner) := by
  unfold searchMeaning
  cases inScope values[initial]? with
  | error which => exact (Process.widen_exit held which).symm
  | ok start =>
    cases sized naturals indices bound with
    | error which => exact (Process.widen_exit held which).symm
    | ok count =>
      cases inScope (valuesAt values over) with
      | error which => exact (Process.widen_exit held which).symm
      | ok read =>
        show (_ <$> search count _ start : Process I _) =
          Process.widen held (_ <$> search count _ start)
        rw [Process.widen_map]
        unfold search
        rw [Process.widen_searchFrom]
        congr 2
        · funext outcome
          cases outcome <;> rfl
        funext index carried
        cases itemsAt read index with
        | none => exact (Process.widen_exit held _).symm
        | some items =>
          simp only [same, Process.widen_bind]
          refine bind_congr fun value => ?_
          split
          · rfl
          · rfl
          · exact (Process.widen_exit held _).symm

private theorem ok_bind {ε α β : Type} (value : α) (next : α → Except ε β) :
    ((.ok value : Except ε α) >>= next) = next value := rfl

/-- A body run under a package is the same process, where the packages answer alike. -/
theorem runMeaning_over (same : wide.Widened held narrow) (naturals indices : List Nat)
    (values : List (Val I.carrier)) (position : Nat) (static : List Size) (arguments : List Nat)
    (state : Nat) (body : Process (I.over small checked functions) (Val I.carrier)) :
    runMeaning wide naturals indices values position static arguments state
        (Process.widen held body) =
      Process.widen held (runMeaning narrow naturals indices values position static arguments state
        body) := by
  unfold runMeaning
  cases outer : wide.packages[position]? with
  | none =>
    have under : narrow.packages[position]? = none := by
      rw [List.getElem?_eq_none_iff] at outer ⊢
      rw [← same.packages.length_eq]
      exact outer
    rw [under]
    exact (Process.widen_exit held _).symm
  | some install =>
    obtain ⟨inner, under, alike⟩ := forall₂_getElem? same.packages outer
    rw [under]
    cases static.mapM (sized naturals indices) with
    | error which => exact (Process.widen_exit held which).symm
    | ok sizes =>
      cases inScope (valuesAt values arguments) with
      | error which => exact (Process.widen_exit held which).symm
      | ok read =>
        cases inScope values[state]? with
        | error which => exact (Process.widen_exit held which).symm
        | ok start =>
          have here := alike sizes read
          simp only [inScope, ok_bind]
          cases outerIs : install sizes read with
          | error which =>
            cases innerIs : inner sizes read with
            | error other =>
              rw [outerIs, innerIs] at here
              cases (here : which = other)
              exact (Process.widen_exit held which).symm
            | ok handler => rw [outerIs, innerIs] at here; exact here.elim
          | ok handler =>
            cases innerIs : inner sizes read with
            | error other => rw [outerIs, innerIs] at here; exact here.elim
            | ok under =>
              rw [outerIs, innerIs] at here
              simp only [ok_bind]
              show (_ <$> _ : Process I _) = Process.widen held (_ <$> _)
              rw [Process.widen_map, underPackage_over held here]

/-! ## Bodies -/

mutual

/-- A checked statement is one process at both. -/
theorem evalStatement_over (has : I.Has small.functions functions) {place : Place}
    {bindings : List (List OperationKey)} {naturals : List Nat} (same : wide.Widened held narrow)
    (fits : Fits (I.over small checked functions) place bindings narrow naturals) :
    (code : Statement) → {allowed : Interface} → {indices : List Nat} → {context : List Ty} →
    place.checkStatement allowed indices.length context code = .ok () →
    ∀ values, evalStatement I wide naturals code indices values =
      Process.widen held (evalStatement (I.over small checked functions) narrow naturals code
        indices values)
  | .compute type expression, _, indices, _, passes, values => by
    rw [evalStatement_compute, evalStatement_compute, Process.widen_orEnd,
      evalExpression_over has fits.holds same.families (type := type) (expression := expression)
        passes]
  | .call .., _, _, _, _, _ => by
    rw [evalStatement_call, evalStatement_call]
    exact callMeaning_over held same ..
  | .op .., _, _, _, passes, _ => by
    rw [evalStatement_op, evalStatement_op]
    exact evalOperation_over held same.families fits passes _
  | .exit .., _, _, _, _, _ => by
    rw [evalStatement_exit, evalStatement_exit, Process.widen_exit]
  | .branch _ _ _ arms, _, _, _, passes, _ => by
    simp only [Place.checkStatement] at passes
    split at passes
    · cases passes
    rw [evalStatement_branch, evalStatement_branch]
    exact branchMeaning_over held _ _ _ _ fun position values =>
      evalArm_over has same fits arms _ passes position values
  | .loop _ _ _ _ _ _ inner, _, _, _, passes, _ => by
    simp only [Place.checkStatement] at passes
    obtain ⟨⟨⟩, _, passes⟩ := ok_of_bind passes
    split at passes
    · cases passes
    obtain ⟨_, passes, _⟩ := ok_of_bind passes
    rw [evalStatement_loop, evalStatement_loop]
    exact loopMeaning_over held _ _ _ _ _ _ fun _ _ _ _ =>
      evalBody_over has same fits inner passes _
  | .search _ _ _ _ _ _ inner, _, _, _, passes, _ => by
    simp only [Place.checkStatement] at passes
    obtain ⟨⟨⟩, _, passes⟩ := ok_of_bind passes
    split at passes
    · cases passes
    obtain ⟨_, passes, _⟩ := ok_of_bind passes
    rw [evalStatement_search, evalStatement_search]
    exact searchMeaning_over held _ _ _ _ _ _ fun _ _ _ _ =>
      evalBody_over has same fits inner passes _
  | .run _ inner _ _ _ _, _, _, _, passes, _ => by
    simp only [Place.checkStatement] at passes
    split at passes
    · cases passes
    obtain ⟨⟨⟩, _, passes⟩ := ok_of_bind passes
    obtain ⟨_, passes, _⟩ := ok_of_bind passes
    rw [evalStatement_run, evalStatement_run, evalBody_over has same fits inner passes]
    exact runMeaning_over held same ..
termination_by structural code => code

/-- A checked body is one process at both. -/
theorem evalBody_over (has : I.Has small.functions functions) {place : Place}
    {bindings : List (List OperationKey)} {naturals : List Nat} (same : wide.Widened held narrow)
    (fits : Fits (I.over small checked functions) place bindings narrow naturals) :
    (code : Body) → {allowed : Interface} → {indices : List Nat} → {context : List Ty} →
    {result : Ty} → place.checkBody allowed indices.length context code = .ok result →
    ∀ values, evalBody I wide naturals code indices values =
      Process.widen held (evalBody (I.over small checked functions) narrow naturals code indices
        values)
  | .mk code target, _, _, _, _, passes, _ => by
    simp only [Place.checkBody] at passes
    rw [evalBody_mk, evalBody_mk]
    exact evalStatements_over has same fits code target passes _
termination_by structural code => code

/-- Checked statements in turn are one process at both. -/
theorem evalStatements_over (has : I.Has small.functions functions) {place : Place}
    {bindings : List (List OperationKey)} {naturals : List Nat} (same : wide.Widened held narrow)
    (fits : Fits (I.over small checked functions) place bindings narrow naturals) :
    (code : List Statement) → (target : Nat) → {allowed : Interface} → {indices : List Nat} →
    {context : List Ty} → {result : Ty} →
    place.checkStatements allowed indices.length context code target = .ok result →
    ∀ values, evalStatements I wide naturals code target indices values =
      Process.widen held (evalStatements (I.over small checked functions) narrow naturals code
        target indices values)
  | [], _, _, _, _, _, _, _ => by
    rw [evalStatements_nil, evalStatements_nil, Process.widen_orEnd]
  | first :: rest, target, _, _, _, _, passes, _ => by
    simp only [Place.checkStatements] at passes
    obtain ⟨⟨⟩, _, passes⟩ := ok_of_bind passes
    obtain ⟨⟨⟩, head, tail⟩ := ok_of_bind passes
    rw [evalStatements_cons, evalStatements_cons, evalStatement_over has same fits first head,
      Process.widen_bind]
    exact bind_congr fun value => evalStatements_over has same fits rest target tail _
termination_by structural code => code

/-- Each checked arm of a branch is one process at both. -/
theorem evalArm_over (has : I.Has small.functions functions) {place : Place}
    {bindings : List (List OperationKey)} {naturals : List Nat} (same : wide.Widened held narrow)
    (fits : Fits (I.over small checked functions) place bindings narrow naturals) :
    (arms : List Body) → (payloads : List (Option Ty)) → {allowed : Interface} →
    {indices : List Nat} → {context : List Ty} → {type : Ty} →
    place.checkArms allowed indices.length context type arms payloads = .ok () →
    ∀ position values, evalArm I wide naturals arms position indices values =
      Process.widen held (evalArm (I.over small checked functions) narrow naturals arms position
        indices values)
  | [], _, _, _, _, _, _, _, _ => by rw [evalArm_nil, evalArm_nil, Process.widen_exit]
  | _ :: _, [], _, _, _, _, passes, _, _ => by simp [Place.checkArms] at passes
  | first :: rest, _ :: payloads, _, _, _, _, passes, position, _ => by
    simp only [Place.checkArms] at passes
    obtain ⟨_, head, passes⟩ := ok_of_bind passes
    obtain ⟨⟨⟩, _, tail⟩ := ok_of_bind passes
    cases position with
    | zero =>
      rw [evalArm_zero, evalArm_zero]
      exact evalBody_over has same fits first head _
    | succ position =>
      rw [evalArm_succ, evalArm_succ]
      exact evalArm_over has same fits rest payloads tail position _
termination_by structural arms => arms

end

/-! ## A package -/

private theorem at?_over (table : HeldTable I) (label : OracleLabel) (name : Nat) :
    HeldTable.at? (I := I.over small checked functions) table label name =
      table.at? label name := by
  unfold HeldTable.at?
  cases table[name]? <;> rfl

/-- An answer of a package that holds the payloads heard is the same process at both. -/
theorem heldStep_over {run : List (Val I.carrier) → Process I (Val I.carrier)}
    {inner : List (Val I.carrier) → Process (I.over small checked functions) (Val I.carrier)}
    (same : ∀ scope, run scope = Process.widen held (inner scope)) (kind : Key)
    (action : KindOperation) (operation : Operation (I.over small checked functions))
    (state : PackageState I) :
    heldStep I run kind action (operation.widen held) state =
      Process.widen held (heldStep (I.over small checked functions) inner kind action operation
        state) := by
  unfold heldStep
  cases action with
  | receive | send =>
    simp only [same, Process.widen_bind]
    refine bind_congr fun value => ?_
    split
    · rw [Process.widen_map, Process.widen_orEnd]
    · exact (Process.widen_exit held _).symm
  | query =>
    dsimp only
    split
    · rename_i name index _
      have label : (operation.widen held).label kind = operation.label kind := rfl
      rw [at?_over (checked := checked) (functions := functions), label]
      cases state.2.at? (operation.label kind) name with
      | none => exact (Process.widen_exit held _).symm
      | some found =>
        simp only [same, Process.widen_bind]
        refine bind_congr fun value => ?_
        split
        · rw [Process.widen_map, Process.widen_orEnd]
        · exact (Process.widen_exit held _).symm
    · exact (Process.widen_exit held _).symm

/-- An answer of a package to an operation is the same process at both, where the body that it is
made of is. -/
theorem tableStep_over (holds : Key → Bool) (body? : Option Body)
    {run : Body → List (Val I.carrier) → Process I (Val I.carrier)}
    {inner : Body → List (Val I.carrier) →
      Process (I.over small checked functions) (Val I.carrier)}
    (operation : Operation (I.over small checked functions))
    (same : ∀ body, body? = some body → ∀ scope,
      run body scope = Process.widen held (inner body scope)) (state : PackageState I) :
    tableStep I holds body? run (operation.widen held) state =
      Process.widen held (tableStep (I.over small checked functions) holds body? inner operation
        state) := by
  cases body? with
  | none =>
    simp only [tableStep, stateStep, Process.widen_map]
    rfl
  | some body =>
    have step : stateStep I (some body) run (operation.widen held) state.1 =
        Process.widen held (stateStep (I.over small checked functions) (some body) inner operation
          state.1) := by
      simp only [stateStep, same body rfl, Process.widen_bind]
      refine bind_congr fun value => ?_
      split
      · simp only [Process.widen_map, Process.widen_orEnd]
      · exact (Process.widen_exit held _).symm
    unfold tableStep
    dsimp only
    split
    · rw [step, Process.widen_map]
    · split
      · exact heldStep_over held (same body rfl) _ _ operation state
      · rw [step, Process.widen_map]

/-- A checked package answers alike at both, or ends in one way where it is installed. -/
theorem evalPackage_over (has : I.Has small.functions functions) {package : Package}
    {statement : Bool} (passes : package.check statement = .ok ())
    {bindings : List (List OperationKey)} (same : wide.Widened held narrow)
    (holds : small.holds package.vocabulary = true)
    (fits : ∀ naturals : List Nat, naturals.length = package.naturals →
      Fits (I.over small checked functions) (packagePlace package statement) bindings narrow
        naturals) (sizes : List Nat) (values : List (Val I.carrier)) :
    Installed held (evalPackage I wide package sizes values)
      (evalPackage (I.over small checked functions) narrow package sizes values) := by
  unfold evalPackage
  simp only [holds, Vocabulary.holds_trans held holds, Bool.true_and]
  split
  · rename_i counts
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at counts
    intro operation state
    refine tableStep_over held _ _ operation (fun body found scope => ?_) state
    have provides : operation.declaration.key ∈ package.operations.map (·.1) := by
      by_contra absent
      exact nomatch found.symm.trans (body?_of_not_provides absent)
    obtain ⟨other, here, entry⟩ := body?_of_provides provides
    cases Option.some.inj (here.symm.trans found)
    obtain ⟨declaration, declared, bodyChecked⟩ :=
      checkBody_of_checkOperation (checkOperation_of_check passes _ entry)
    have admitted := operation.admitted
    simp only [admits, Bool.and_eq_true, beq_iff_eq] at admitted
    have alike : declaration = operation.declaration := by
      have inWhole := Vocabulary.operationInScope?_of_holds holds declared
      rw [admitted.1.1.1] at inWhole
      exact (Option.some.inj inWhole).symm
    subst declaration
    exact evalBody_over held has
      (wide := { wide with families := wide.families ++ operation.statics.families })
      (narrow := { narrow with families := narrow.families ++ operation.statics.families })
      ⟨congrArg (· ++ _) same.families, same.slots, same.packages⟩
      (fits_operation _ (fits sizes counts.1) operation) body (indices := []) bodyChecked _
  · rfl

end Code

/-! ## Code in hand -/

section Hand

variable (held : v.holds small = true)

mutual

/-- **What code means depends on its own vocabulary alone.** Code in hand that passes the check in a
vocabulary is, at an interpretation that holds the vocabulary and gives its functions the same
meanings, the process that it is there. -/
theorem meaning_over (has : I.Has small.functions functions) {statement : Bool} :
    (code : Resolved) → code.checked small statement = true → ∀ sizes values,
      meaning I code sizes values =
        Process.widen held (meaning (I.over small checked functions) code sizes values)
  | .mk definition count families interfaces slots packages, passes, given, values => by
    simp only [Resolved.checked, Bool.and_eq_true] at passes
    obtain ⟨⟨⟨⟨holds, passed⟩, fitted⟩, slotsChecked⟩, packagesChecked⟩ := passes
    have passes := ok_of_passed passed
    obtain ⟨rules, -⟩ := rules_of_check passes
    rw [meaning_mk, meaning_mk]
    split
    · rename_i enough
      have own : (given.take count).length = count := List.length_take_of_le enough
      unfold eval
      simp only [holds, Vocabulary.holds_trans held holds, Bool.true_and]
      split
      · rename_i counts
        rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at counts
        obtain ⟨_, _, checks⟩ := ok_of_bind passes
        obtain ⟨_, _, checks⟩ := ok_of_bind checks
        obtain ⟨_, bodyChecked, _⟩ := ok_of_bind checks
        exact evalBody_over held has
          ⟨rfl, meanings_over has slots slotsChecked _,
            packageMeanings_over has packages packagesChecked _⟩
          (fits_instance _ definition.toHeader definition.signature.naturals statement rules holds
            families interfaces slots packages (given.take count) (by rw [own]; exact fitted)
            (meanings_safe _ statement slots slotsChecked)
            (packageMeanings_safe _ statement packages packagesChecked) _ counts.1)
          definition.body (indices := []) bodyChecked _
      · exact (Process.widen_exit held _).symm
    · exact (Process.widen_exit held _).symm
termination_by structural code => code

/-- A package in hand that passes the check answers alike at both, or ends in one way. -/
theorem packageMeaning_over (has : I.Has small.functions functions) {statement : Bool} :
    (code : ResolvedPackage) → code.checked small statement = true → ∀ sizes values,
      Installed held (packageMeaning I code sizes values)
        (packageMeaning (I.over small checked functions) code sizes values)
  | .mk package count families interfaces slots packages, passes, given, values => by
    simp only [ResolvedPackage.checked, Bool.and_eq_true] at passes
    obtain ⟨⟨⟨⟨holds, passed⟩, fitted⟩, slotsChecked⟩, packagesChecked⟩ := passes
    have passes := ok_of_passed passed
    obtain ⟨rules, -⟩ := rules_of_packageCheck passes
    rw [packageMeaning_mk, packageMeaning_mk]
    split
    · rename_i enough
      have own : (given.take count).length = count := List.length_take_of_le enough
      exact evalPackage_over held has passes
        ⟨rfl, meanings_over has slots slotsChecked _,
          packageMeanings_over has packages packagesChecked _⟩ holds
        (fun naturals counted => fits_instance _ package.toHeader package.naturals statement rules
          holds families interfaces slots packages (given.take count) (by rw [own]; exact fitted)
          (meanings_safe _ statement slots slotsChecked)
          (packageMeanings_safe _ statement packages packagesChecked) naturals counted) _ values
    · rfl
termination_by structural code => code

/-- What fills the slots of code in hand are the same processes at both. -/
theorem meanings_over (has : I.Has small.functions functions) {statement : Bool} :
    (slots : List (Resolved × List Size)) → checkedAll small statement slots = true → ∀ own,
      meanings I own slots = (meanings (I.over small checked functions) own slots).map
        fun callee sizes values => Process.widen held (callee sizes values)
  | [], _, _ => by rw [meanings_nil, meanings_nil]; rfl
  | (filler, leading) :: rest, passes, own => by
    simp only [checkedAll, Bool.and_eq_true] at passes
    rw [meanings_cons, meanings_cons, List.map_cons, meanings_over has rest passes.2 own]
    congr 1
    funext given values
    cases leading.mapM (sized own []) with
    | error which => exact (Process.widen_exit held which).symm
    | ok sizes => exact meaning_over has filler passes.1 _ values
termination_by structural slots => slots

/-- The packages of code in hand answer alike at both. -/
theorem packageMeanings_over (has : I.Has small.functions functions) {statement : Bool} :
    (packages : List (ResolvedPackage × List Size)) →
      checkedPackages small statement packages = true → ∀ own,
      List.Forall₂ (fun install inner => ∀ sizes values,
          Installed held (install sizes values) (inner sizes values))
        (packageMeanings I own packages)
        (packageMeanings (I.over small checked functions) own packages)
  | [], _, _ => by rw [packageMeanings_nil, packageMeanings_nil]; exact .nil
  | (filler, leading) :: rest, passes, own => by
    simp only [checkedPackages, Bool.and_eq_true] at passes
    rw [packageMeanings_cons, packageMeanings_cons]
    refine .cons (fun given values => ?_) (packageMeanings_over has rest passes.2 own)
    cases leading.mapM (sized own []) with
    | error which => rfl
    | ok sizes => exact packageMeaning_over has filler passes.1 _ values
termination_by structural packages => packages

end

end Hand

end

end Demonstrandum
