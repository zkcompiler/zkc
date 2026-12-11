module

import Demonstrandum.Semantics.Checked.Expression
import Demonstrandum.Semantics.Checked.Operation
import Demonstrandum.Semantics.Checked.Strict
import Demonstrandum.Semantics.Instantiate
import Demonstrandum.Semantics.Checked.SafeLaws
import Demonstrandum.Semantics.Checked.Reads
import Demonstrandum.Semantics.Steps
public import Demonstrandum.Semantics.Checked.Safe

/-!
# A checked body, and a checked definition

The check of a body goes through its statements as the interpreter does. So the law of a
body is one induction over the code, with the check's four functions as its four statements:
a statement, a body, statements in order and the arms of a branch. A statement is safe
within what the check allowed there, which grows under a package by what the package
provides, and gives a value that reads at the statement's type; the values in scope read at
the types in scope, and each statement adds one of each.

A statement that holds a body (a branch, a loop, a search, a body under a package) is proved
safe here from what its check says and from the law of the bodies that it holds, which the
induction gives. The law of a definition is the law of its body at its parameters.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

/-! ## What a check that passed says -/

/-- Two steps of a check, or of a computation that may end, that give a value: the first gave
one, at which the second gave the value. -/
theorem ok_of_bind {ε α β : Type} {first : Except ε α} {rest : α → Except ε β} {value : β}
    (passed : first >>= rest = .ok value) :
    ∃ middle, first = .ok middle ∧ rest middle = .ok value := by
  cases first with
  | error refusal => cases passed
  | ok middle => exact ⟨middle, rfl, passed⟩

/-! ## The keys that a body under a package may use -/

/-- A key that an interface with more keys leaves unbound is one that the interface leaves
unbound or one of those keys. -/
theorem mem_at_keys_append {allowed : Interface} {more : List OperationKey}
    {bindings : List (List OperationKey)} {key : OperationKey}
    (member : key ∈ (Interface.mk (allowed.keys ++ more) allowed.parameters |>.at bindings).keys) :
    key ∈ (allowed.at bindings).keys ∨ key ∈ more := by
  simp only [Interface.at, List.mem_eraseDups, List.mem_append] at member ⊢
  rcases member with (inKeys | inMore) | bound
  · exact Or.inl (Or.inl inKeys)
  · exact Or.inr inMore
  · exact Or.inl (Or.inr bound)

/-! ## The values in scope of a round

A loop and a search add the round as the innermost public natural, and the types of the
values around them are lifted one outward. Read at the round, each lifted type is the type
that it was read at outside. -/

/-- The values in scope read, in a round, at the state and at the lifted types in scope where
the carried state reads at the state at the round and the values read at the types outside. -/
theorem readsAll_round (naturals : List Nat) (families : List (List Nat → GroundTy))
    (indices : List Nat) (context : List Ty) (values : List (Val I.carrier)) (state : Ty)
    (round : Nat) (carried : Val I.carrier)
    (good : Reads I (state.eval naturals families (round :: indices)) carried)
    (typed : ReadsAll I (groundAll naturals families indices context) values) :
    ReadsAll I (groundAll naturals families (round :: indices)
      (state :: context.map (·.lift 1 0))) (carried :: values) := by
  have lifted : ∀ type : Ty,
      (type.lift 1 0).eval naturals families (round :: indices) =
        type.eval naturals families indices :=
    fun type => Ty.eval_lift naturals families 1 [round] indices rfl type 0 [] rfl
  refine (readsAll_cons I).mpr ⟨good, ?_⟩
  simpa only [groundAll, List.map_map, Function.comp_def, lifted] using typed

/-! ## A statement that holds a body -/

/-- A checked loop, where its body is safe in each round, is safe and gives the pair of the
last state and the items. -/
theorem loop_safe (place : Place) (bindings : List (List OperationKey))
    (environment : Environment I) (naturals : List Nat)
    (fits : Fits I place bindings environment naturals) (allowed : Interface)
    (indices : List Nat) (context : List Ty) (values : List (Val I.carrier))
    (type : Ty) (bound : NatExpr) (state : Ty) (initial : Nat) (item : Ty) (body : Body)
    (checked : place.checkStatement allowed indices.length context
      (.loop type bound state initial item body) = .ok ())
    (typed : ReadsAll I (groundAll naturals environment.families indices context) values)
    (round : ∀ (index : Nat) (carried : Val I.carrier) (found : Ty),
      place.checkBody allowed (index :: indices).length (state :: context.map (·.lift 1 0)) body =
        .ok found →
      ReadsAll I (groundAll naturals environment.families (index :: indices)
        (state :: context.map (·.lift 1 0))) (carried :: values) →
      Safe I (keyed I (allowed.at bindings).keys)
        (Reads I (found.eval naturals environment.families (index :: indices)))
        (evalBody I environment naturals body (index :: indices) (carried :: values))) :
    Safe I (keyed I (allowed.at bindings).keys)
      (Reads I (type.eval naturals environment.families indices))
      (evalStatement I environment naturals (.loop type bound state initial item body) indices
        values) := by
  simp only [Place.checkStatement] at checked
  obtain ⟨⟨⟩, rules, checked⟩ := ok_of_bind checked
  obtain ⟨found, bodyChecked, roundRule⟩ := ok_of_bind checked
  have rules := holds_of_firstRefused _ rules
  have roundRule := holds_of_firstRefused _ roundRule
  simp at rules roundRule
  obtain ⟨boundWritten, -, -, initialRule, typeRule⟩ := rules
  subst roundRule typeRule
  obtain ⟨start, startAt, startReads⟩ := typed.at I initial
    ((state.atIndex (.literal 0)).eval naturals environment.families indices)
    (by simp [groundAll, initialRule])
  rw [Ty.eval_atIndex] at startReads
  have boundWritten' : bound.wellScoped naturals.length indices.length = true := by
    rw [fits.naturals]; exact boundWritten
  obtain ⟨stops, gives⟩ := strict_of_wellScoped naturals indices bound boundWritten'
  rw [evalStatement_loop]
  simp only [loopMeaning]
  split
  next start' count block =>
    cases counted : strict naturals indices bound with
    | error which => simp [startAt, counted, inScope, bind, Except.bind] at block
    | ok size =>
      have sizeIs := gives size counted
      subst sizeIs
      simp only [startAt, counted, inScope, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at block
      obtain ⟨rfl, rfl⟩ := block
      refine safe_map I (mid := fun result =>
          Reads I (state.eval naturals environment.families
            (bound.eval naturals indices :: indices)) result.1 ∧
          ∀ position, Reads I (item.eval naturals environment.families (position.val :: indices))
            (result.2 position)) ?_ ?_
      · refine safe_rounds I (bound.eval naturals indices) _
          (fun round carried =>
            Reads I (state.eval naturals environment.families (round :: indices)) carried)
          (fun round produced =>
            Reads I (item.eval naturals environment.families (round.val :: indices)) produced)
          ?_ start startReads
        intro index carried good
        refine safe_bind I (round index.val carried _ bodyChecked
          (readsAll_round I naturals environment.families indices context values state index.val
            carried good typed)) ?_
        intro value reads
        simp only [Ty.eval, Ty.evalAll, Ty.eval_atNext] at reads
        obtain ⟨items, rfl, itemsRead⟩ := (reads_tuple I).mp reads
        have count := itemsRead.length_eq I
        rcases items with _ | ⟨next, _ | ⟨produced, _ | ⟨_, _⟩⟩⟩ <;> simp at count
        obtain ⟨nextReads, rest⟩ := (readsAll_cons I).mp itemsRead
        obtain ⟨producedReads, -⟩ := (readsAll_cons I).mp rest
        exact safe_pure I ⟨nextReads, producedReads⟩
      · rintro ⟨last, produced⟩ ⟨lastReads, producedRead⟩
        simp only [Ty.eval, Ty.evalAll, Ty.eval_atIndex]
        refine (reads_tuple I).mpr ⟨_, rfl, (readsAll_cons I).mpr ⟨lastReads,
          (readsAll_cons I).mpr ⟨(reads_sequence I).mpr ⟨_, rfl, Array.size_ofFn,
            fun position => ?_⟩, readsAll_nil I⟩⟩⟩
        simpa [Array.getElem_ofFn] using producedRead position
  next which block =>
    cases counted : strict naturals indices bound with
    | ok size => simp [startAt, counted, inScope, bind, Except.bind, pure, Except.pure] at block
    | error stopped =>
      simp only [startAt, counted, inScope, bind, Except.bind, Except.error.injEq] at block
      subst block
      exact safe_exit I (by rw [stops _ counted]; decide)

/-- A checked search, where its body is safe in each round, is safe and gives the last state
or the result. -/
theorem search_safe (place : Place) (bindings : List (List OperationKey))
    (environment : Environment I) (naturals : List Nat)
    (fits : Fits I place bindings environment naturals) (allowed : Interface)
    (indices : List Nat) (context : List Ty) (values : List (Val I.carrier))
    (type : Ty) (bound : NatExpr) (state : Ty) (initial : Nat) (result : Ty) (body : Body)
    (checked : place.checkStatement allowed indices.length context
      (.search type bound state initial result body) = .ok ())
    (typed : ReadsAll I (groundAll naturals environment.families indices context) values)
    (round : ∀ (index : Nat) (carried : Val I.carrier) (found : Ty),
      place.checkBody allowed (index :: indices).length (state :: context.map (·.lift 1 0)) body =
        .ok found →
      ReadsAll I (groundAll naturals environment.families (index :: indices)
        (state :: context.map (·.lift 1 0))) (carried :: values) →
      Safe I (keyed I (allowed.at bindings).keys)
        (Reads I (found.eval naturals environment.families (index :: indices)))
        (evalBody I environment naturals body (index :: indices) (carried :: values))) :
    Safe I (keyed I (allowed.at bindings).keys)
      (Reads I (type.eval naturals environment.families indices))
      (evalStatement I environment naturals (.search type bound state initial result body)
        indices values) := by
  simp only [Place.checkStatement] at checked
  obtain ⟨⟨⟩, rules, checked⟩ := ok_of_bind checked
  obtain ⟨found, bodyChecked, roundRule⟩ := ok_of_bind checked
  have rules := holds_of_firstRefused _ rules
  have roundRule := holds_of_firstRefused _ roundRule
  simp at rules roundRule
  obtain ⟨boundWritten, -, -, initialRule, typeRule⟩ := rules
  subst roundRule typeRule
  obtain ⟨start, startAt, startReads⟩ := typed.at I initial
    ((state.atIndex (.literal 0)).eval naturals environment.families indices)
    (by simp [groundAll, initialRule])
  rw [Ty.eval_atIndex] at startReads
  have boundWritten' : bound.wellScoped naturals.length indices.length = true := by
    rw [fits.naturals]; exact boundWritten
  obtain ⟨stops, gives⟩ := strict_of_wellScoped naturals indices bound boundWritten'
  rw [evalStatement_search]
  simp only [searchMeaning]
  split
  next start' count block =>
    cases counted : strict naturals indices bound with
    | error which => simp [startAt, counted, inScope, bind, Except.bind] at block
    | ok size =>
      have sizeIs := gives size counted
      subst sizeIs
      simp only [startAt, counted, inScope, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at block
      obtain ⟨rfl, rfl⟩ := block
      refine safe_map I (mid := Sum.elim
          (Reads I (state.eval naturals environment.families
            (bound.eval naturals indices :: indices)))
          (Reads I (result.eval naturals environment.families indices))) ?_ ?_
      · refine safe_search I (bound.eval naturals indices) _
          (fun round carried =>
            Reads I (state.eval naturals environment.families (round :: indices)) carried)
          (Reads I (result.eval naturals environment.families indices)) ?_ start startReads
        intro index carried _ good
        refine safe_bind I (round index carried _ bodyChecked
          (readsAll_round I naturals environment.families indices context values state index
            carried good typed)) ?_
        intro value reads
        have lifted : (result.lift 1 0).eval naturals environment.families (index :: indices) =
            result.eval naturals environment.families indices :=
          Ty.eval_lift naturals environment.families 1 [index] indices rfl result 0 [] rfl
        simp only [Ty.eval, Ty.evalAll, Ty.eval_atNext, lifted] at reads
        obtain ⟨position, payload, caseType, rfl, caseAt, payloadReads⟩ :=
          (reads_variant I).mp reads
        rcases position with _ | _ | position <;> simp at caseAt
        · subst caseAt
          exact safe_pure I payloadReads
        · subst caseAt
          exact safe_pure I payloadReads
      · rintro (last | given) good <;> simp only [Ty.eval, Ty.evalAll, Ty.eval_atIndex]
        · exact (reads_variant I).mpr ⟨0, last, _, rfl, rfl, good⟩
        · exact (reads_variant I).mpr ⟨1, given, _, rfl, rfl, good⟩
  next which block =>
    cases counted : strict naturals indices bound with
    | ok size => simp [startAt, counted, inScope, bind, Except.bind, pure, Except.pure] at block
    | error stopped =>
      simp only [startAt, counted, inScope, bind, Except.bind, Except.error.injEq] at block
      subst block
      exact safe_exit I (by rw [stops _ counted]; decide)

/-- A checked branch, where each arm is safe with the payload of its case in scope, is safe. -/
theorem branch_safe (place : Place) (bindings : List (List OperationKey))
    (environment : Environment I) (naturals : List Nat) (allowed : Interface)
    (indices : List Nat) (context : List Ty) (values : List (Val I.carrier))
    (type : Ty) (form : BranchForm) (subject : Nat) (arms : List Body)
    (checked : place.checkStatement allowed indices.length context
      (.branch type form subject arms) = .ok ())
    (typed : ReadsAll I (groundAll naturals environment.families indices context) values)
    (arm : ∀ (payloads : List (Option Ty)) (position : Nat) (payload : Option Ty),
      place.checkArms allowed indices.length context type arms payloads = .ok () →
      payloads[position]? = some payload →
      ∀ values : List (Val I.carrier),
        ReadsAll I (groundAll naturals environment.families indices (payload.toList ++ context))
          values →
        Safe I (keyed I (allowed.at bindings).keys)
          (Reads I (type.eval naturals environment.families indices))
          (evalArm I environment naturals arms position indices values)) :
    Safe I (keyed I (allowed.at bindings).keys)
      (Reads I (type.eval naturals environment.families indices))
      (evalStatement I environment naturals (.branch type form subject arms) indices values) := by
  simp only [Place.checkStatement] at checked
  split at checked
  · cases checked
  next payloads formed =>
    obtain ⟨subjectType, subjectAt, formed⟩ := Option.bind_eq_some_iff.mp formed
    obtain ⟨subjectValue, valueAt, valueReads⟩ := typed.at I subject
      (subjectType.eval naturals environment.families indices) (by simp [groundAll, subjectAt])
    rw [evalStatement_branch]
    simp only [branchMeaning, valueAt]
    cases form <;> cases subjectType <;> simp only [BranchForm.payloads, reduceCtorEq] at formed
      <;> split_ifs at formed with holds <;> cases formed <;> simp only [Ty.eval] at valueReads
    · obtain ⟨bit, rfl⟩ := (reads_bool I).mp valueReads
      cases bit
      · exact arm _ 0 none checked rfl values typed
      · exact arm _ 1 none checked rfl values typed
    · obtain ⟨number, rfl⟩ := (reads_nat I).mp valueReads
      exact arm _ (min number (arms.length - 1)) none checked
        (by simp only [List.getElem?_replicate]; split_ifs <;> first | rfl | omega) values typed
    · obtain ⟨number, rfl, -⟩ := (reads_bounded I).mp valueReads
      exact arm _ (min number (arms.length - 1)) none checked
        (by simp only [List.getElem?_replicate]; split_ifs <;> first | rfl | omega) values typed
    · obtain ⟨position, payload, caseType, rfl, caseAt, payloadReads⟩ :=
        (reads_variant I).mp valueReads
      rw [Ty.evalAll_eq_map, List.getElem?_map, Option.map_eq_some_iff] at caseAt
      obtain ⟨case, caseAt, rfl⟩ := caseAt
      exact arm _ position (some case) checked (by simp [caseAt]) (payload :: values)
        ((readsAll_cons I).mpr ⟨payloadReads, typed⟩)

/-- A checked body under a package, where the body is safe within what the check allowed and
what the package provides, is safe and gives the pair of the body's result and the package's
last state. -/
theorem run_safe (place : Place) (bindings : List (List OperationKey))
    (environment : Environment I) (naturals : List Nat)
    (fits : Fits I place bindings environment naturals) (allowed : Interface)
    (indices : List Nat) (context : List Ty) (values : List (Val I.carrier))
    (type : Ty) (body : Body) (package : Nat) (sizes : List NatExpr) (arguments : List Nat)
    (state : Nat)
    (checked : place.checkStatement allowed indices.length context
      (.run type body package sizes arguments state) = .ok ())
    (typed : ReadsAll I (groundAll naturals environment.families indices context) values)
    (inner : ∀ (provides : List OperationKey) (found : Ty),
      place.checkBody ⟨allowed.keys ++ provides, allowed.parameters⟩ indices.length context body =
        .ok found →
      Safe I (keyed I ((Interface.mk (allowed.keys ++ provides) allowed.parameters).at
          bindings).keys)
        (Reads I (found.eval naturals environment.families indices))
        (evalBody I environment naturals body indices values)) :
    Safe I (keyed I (allowed.at bindings).keys)
      (Reads I (type.eval naturals environment.families indices))
      (evalStatement I environment naturals (.run type body package sizes arguments state)
        indices values) := by
  simp only [Place.checkStatement] at checked
  split at checked
  · cases checked
  next signature signatureAt =>
    obtain ⟨⟨⟩, rules, checked⟩ := ok_of_bind checked
    obtain ⟨result, bodyChecked, typeRule⟩ := ok_of_bind checked
    have rules := holds_of_firstRefused _ rules
    have typeRule := holds_of_firstRefused _ typeRule
    simp [Place.naturalRules] at rules typeRule
    obtain ⟨count, sizesWritten, argumentsRule, stateRule, usesInside⟩ := rules
    subst typeRule
    obtain ⟨install, installAt, installSafe⟩ := forall₂_getElem? fits.packages signatureAt
    have written := fits.packagesScoped signature (List.mem_of_getElem? signatureAt)
    simp only [List.all_cons, Bool.and_eq_true] at written
    obtain ⟨found, foundAt, foundReads⟩ := typed.valuesAt I arguments _ argumentsRule
    obtain ⟨start, startAt, startReads⟩ := typed.at I state
      ((Ty.instantiate sizes [] signature.state).eval naturals environment.families indices)
      (by simp [groundAll, stateRule])
    rw [eval_instantiate_naturals _ sizes signature.naturals place.arities written.1] at startReads
    have parametersRead : ReadsAll I (groundAll (sizes.map (·.eval naturals indices))
        environment.families [] signature.parameters) found := by
      have each : ∀ parameter ∈ signature.parameters,
          (Ty.instantiate sizes [] parameter).eval naturals environment.families indices =
            parameter.eval (sizes.map (·.eval naturals indices)) environment.families [] :=
        fun parameter member => eval_instantiate_naturals parameter sizes signature.naturals
          place.arities (List.all_eq_true.mp written.2 parameter member) naturals
          environment.families indices
      simpa only [groundAll, List.map_map, Function.comp_def, List.map_congr_left each]
        using foundReads
    have sizesWritten' : sizes.all (·.wellScoped naturals.length indices.length) = true := by
      rw [fits.naturals]; exact List.all_eq_true.mpr sizesWritten
    obtain ⟨stops, gives⟩ := mapM_strict_of_wellScoped naturals indices sizes sizesWritten'
    cases counted : sizes.mapM (strict naturals indices) with
    | error which =>
      rw [evalStatement_run]
      simp only [runMeaning, installAt, counted, inScope, bind, Except.bind]
      exact safe_exit I (by rw [stops which counted]; decide)
    | ok given =>
      have givenAre := gives given counted
      subst givenAre
      obtain ⟨noFault, answers⟩ := installSafe _ found (by simp [count]) parametersRead
      rw [evalStatement_run]
      simp only [runMeaning, installAt, counted, foundAt, startAt, inScope, bind, Except.bind,
        pure, Except.pure]
      cases installed : install (sizes.map (·.eval naturals indices)) found with
      | error which =>
        exact safe_exit I (noFault which installed)
      | ok handler =>
        refine safe_map I (mid := fun outcome =>
            Reads I (result.eval naturals environment.families indices) outcome.1 ∧
            Reads I (signature.state.eval (sizes.map (·.eval naturals indices))
              environment.families []) outcome.2) ?_ ?_
        · refine safe_underPackage I ((answers handler installed).mono I (fun _ held => ?_)
            fun _ => Iff.rfl) _ ?_ start startReads
          · exact at_keys_of_inside usesInside held
          · exact safe_mono I (inner signature.provides result bodyChecked)
              (fun _ held => mem_at_keys_append held) fun _ reads => reads
        · rintro ⟨first, last⟩ ⟨firstReads, lastReads⟩
          simp only [Ty.eval, Ty.evalAll,
            eval_instantiate_naturals _ sizes signature.naturals place.arities written.1]
          exact (reads_tuple I).mpr ⟨_, rfl, (readsAll_cons I).mpr ⟨firstReads,
            (readsAll_cons I).mpr ⟨lastReads, readsAll_nil I⟩⟩⟩

/-! ## The induction over the code -/

mutual

/-- A checked statement, at values that read at the types in scope: it is safe within what the
check allowed, and gives a value that reads at its type. -/
theorem checkStatement_safe (place : Place) (bindings : List (List OperationKey))
    (environment : Environment I) (naturals : List Nat)
    (fits : Fits I place bindings environment naturals) :
    (statement : Statement) → (allowed : Interface) → (indices : List Nat) → (context : List Ty) →
    (values : List (Val I.carrier)) →
    place.checkStatement allowed indices.length context statement = .ok () →
    ReadsAll I (groundAll naturals environment.families indices context) values →
    Safe I (keyed I (allowed.at bindings).keys)
      (Reads I (statement.type.eval naturals environment.families indices))
      (evalStatement I environment naturals statement indices values)
  | .compute type value, _, indices, context, values, checked, typed => by
    rw [evalStatement_compute]
    have reads := checkExpression_safe I place bindings environment naturals fits indices context
      values type value checked typed
    exact safe_orEnd I reads.1 reads.2
  | .call type slot sizes arguments, allowed, indices, context, values, checked, typed =>
    call_safe I place bindings environment naturals fits allowed indices context values type slot
      sizes arguments checked typed
  | .op type key statics arguments, allowed, indices, context, values, checked, typed =>
    operation_safe I place bindings environment naturals fits allowed indices context values type
      key statics arguments checked typed
  | .exit which, _, _, _, _, _, _ => by
    rw [evalStatement_exit]
    exact safe_exit I (by cases which <;> simp [Ending.ofExit])
  | .branch type form subject arms, allowed, indices, context, values, checked, typed =>
    branch_safe I place bindings environment naturals allowed indices context values type form
      subject arms checked typed fun payloads position payload held =>
        checkArms_safe place bindings environment naturals fits arms allowed indices context type
          payloads position payload held
  | .loop type bound state initial item body, allowed, indices, context, values, checked,
      typed =>
    loop_safe I place bindings environment naturals fits allowed indices context values type bound
      state initial item body checked typed fun index carried found held readsAll =>
        checkBody_safe place bindings environment naturals fits body allowed (index :: indices)
          (state :: context.map (·.lift 1 0)) (carried :: values) found held readsAll
  | .search type bound state initial result body, allowed, indices, context, values, checked,
      typed =>
    search_safe I place bindings environment naturals fits allowed indices context values type
      bound state initial result body checked typed fun index carried found held readsAll =>
        checkBody_safe place bindings environment naturals fits body allowed (index :: indices)
          (state :: context.map (·.lift 1 0)) (carried :: values) found held readsAll
  | .run type body package sizes arguments state, allowed, indices, context, values, checked,
      typed =>
    run_safe I place bindings environment naturals fits allowed indices context values type body
      package sizes arguments state checked typed fun provides found held =>
        checkBody_safe place bindings environment naturals fits body
          ⟨allowed.keys ++ provides, allowed.parameters⟩ indices context values found held typed
termination_by structural statement => statement

/-- A checked body, at values that read at the types in scope: it is safe within what the
check allowed, and gives a value that reads at the type of its result. -/
theorem checkBody_safe (place : Place) (bindings : List (List OperationKey))
    (environment : Environment I) (naturals : List Nat)
    (fits : Fits I place bindings environment naturals) :
    (body : Body) → (allowed : Interface) → (indices : List Nat) → (context : List Ty) →
    (values : List (Val I.carrier)) → (found : Ty) →
    place.checkBody allowed indices.length context body = .ok found →
    ReadsAll I (groundAll naturals environment.families indices context) values →
    Safe I (keyed I (allowed.at bindings).keys)
      (Reads I (found.eval naturals environment.families indices))
      (evalBody I environment naturals body indices values)
  | .mk statements result, allowed, indices, context, values, found, checked, typed => by
    rw [evalBody_mk]
    exact checkStatements_safe place bindings environment naturals fits statements result allowed
      indices context values found (by simpa [Place.checkBody] using checked) typed
termination_by structural body => body

/-- Checked statements in order, at values that read at the types in scope: they are safe
within what the check allowed, and give a value that reads at the type of the result. -/
theorem checkStatements_safe (place : Place) (bindings : List (List OperationKey))
    (environment : Environment I) (naturals : List Nat)
    (fits : Fits I place bindings environment naturals) :
    (statements : List Statement) → (result : Nat) → (allowed : Interface) → (indices : List Nat) →
    (context : List Ty) → (values : List (Val I.carrier)) → (found : Ty) →
    place.checkStatements allowed indices.length context statements result = .ok found →
    ReadsAll I (groundAll naturals environment.families indices context) values →
    Safe I (keyed I (allowed.at bindings).keys)
      (Reads I (found.eval naturals environment.families indices))
      (evalStatements I environment naturals statements result indices values)
  | [], result, _, indices, context, values, found, checked, typed => by
    have typeAt : context[result]? = some found := by
      simp only [Place.checkStatements] at checked
      split at checked
      next type typeIs =>
        cases checked
        exact typeIs
      next => cases checked
    obtain ⟨value, valueAt, valueReads⟩ := typed.at I result
      (found.eval naturals environment.families indices) (by simp [groundAll, typeAt])
    rw [evalStatements_nil]
    simp only [valueAt, inScope]
    exact safe_pure I valueReads
  | statement :: rest, result, allowed, indices, context, values, found, checked, typed => by
    have first := fun held =>
      checkStatement_safe place bindings environment naturals fits statement allowed indices context
        values held typed
    have others := fun (value : Val I.carrier) held readsAll =>
      checkStatements_safe place bindings environment naturals fits rest result allowed indices
        (statement.type :: context) (value :: values) found held readsAll
    simp only [Place.checkStatements] at checked
    obtain ⟨⟨⟩, -, checked⟩ := ok_of_bind checked
    obtain ⟨⟨⟩, statementChecked, restChecked⟩ := ok_of_bind checked
    rw [evalStatements_cons]
    exact safe_bind I (first statementChecked) fun value reads =>
      others value restChecked ((readsAll_cons I).mpr ⟨reads, typed⟩)
termination_by structural statements => statements

/-- The checked arms of a branch, each at values that read at the types in scope with the
payload of its case: the arm at a position is safe within what the check allowed, and gives
a value that reads at the type of the branch. -/
theorem checkArms_safe (place : Place) (bindings : List (List OperationKey))
    (environment : Environment I) (naturals : List Nat)
    (fits : Fits I place bindings environment naturals) :
    (arms : List Body) → (allowed : Interface) → (indices : List Nat) → (context : List Ty) →
    (type : Ty) → (payloads : List (Option Ty)) → (position : Nat) → (payload : Option Ty) →
    place.checkArms allowed indices.length context type arms payloads = .ok () →
    payloads[position]? = some payload →
    ∀ values : List (Val I.carrier),
      ReadsAll I (groundAll naturals environment.families indices (payload.toList ++ context))
        values →
      Safe I (keyed I (allowed.at bindings).keys)
        (Reads I (type.eval naturals environment.families indices))
        (evalArm I environment naturals arms position indices values)
  | [], _, _, _, _, payloads, _, _, checked, present, _, _ => by
    cases payloads with
    | nil => simp at present
    | cons _ _ => simp [Place.checkArms] at checked
  | arm :: rest, allowed, indices, context, type, payloads, position, payload, checked, present,
      values, typed => by
    have here := fun found held =>
      checkBody_safe place bindings environment naturals fits arm allowed indices
        (payload.toList ++ context) values found held typed
    have later := fun tail position held present =>
      checkArms_safe place bindings environment naturals fits rest allowed indices context type tail
        position payload held present values typed
    cases payloads with
    | nil => simp [Place.checkArms] at checked
    | cons first others =>
      simp only [Place.checkArms] at checked
      obtain ⟨found, bodyChecked, checked⟩ := ok_of_bind checked
      obtain ⟨⟨⟩, armRule, restChecked⟩ := ok_of_bind checked
      have armRule := holds_of_firstRefused _ armRule
      simp at armRule
      cases position with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at present
        subst present armRule
        rw [evalArm_zero]
        exact here _ bodyChecked
      | succ position =>
        rw [evalArm_succ]
        exact later others position restChecked (by simpa using present)
termination_by structural arms => arms

end

/-- A checked definition, in an environment that fits its place, at values that read at its
parameters: its meaning is safe within its interface at the bindings, and gives a value that
reads at its result. -/
theorem eval_safe (definition : Def) (statement : Bool)
    (checked : definition.check statement = .ok ()) (bindings : List (List OperationKey))
    (environment : Environment I) (naturals : List Nat)
    (fits : Fits I (definition.place statement) bindings environment naturals) :
    ∀ values,
      ReadsAll I (groundAll naturals environment.families [] definition.signature.parameters)
        values →
      Safe I (keyed I (definition.signature.interface.at bindings).keys)
        (Reads I (definition.signature.result.eval naturals environment.families []))
        (eval I environment definition naturals values) := by
  intro values typed
  simp only [Def.check] at checked
  obtain ⟨⟨⟩, -, checked⟩ := ok_of_bind checked
  obtain ⟨⟨⟩, -, checked⟩ := ok_of_bind checked
  obtain ⟨result, bodyChecked, resultRule⟩ := ok_of_bind checked
  have resultRule := holds_of_firstRefused _ resultRule
  simp at resultRule
  subst resultRule
  have holds : vocabulary.holds definition.vocabulary = true := fits.holds
  have naturalsCount : naturals.length = definition.signature.naturals := fits.naturals
  have valuesCount : values.length = definition.signature.parameters.length := by
    simpa [groundAll] using typed.length_eq I
  simp only [eval, holds, naturalsCount, valuesCount, beq_self_eq_true, Bool.and_self,
    ↓reduceIte]
  exact checkBody_safe I (definition.place statement) bindings environment naturals fits
    definition.body definition.signature.interface [] definition.signature.parameters.reverse
    values.reverse _ bodyChecked (by simpa [groundAll, List.map_reverse] using typed.reverse I)

end

end Demonstrandum
