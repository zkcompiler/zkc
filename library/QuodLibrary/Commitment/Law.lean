module

public import QuodLibrary.Commitment.Datum
public import Demonstrandum.Bridge.Opening.CheckedStage
public import Demonstrandum.Semantics.Binders.Rules
public import Demonstrandum.Semantics.PackageStep
public import Demonstrandum.Semantics.Kind

/-!
# The verifier's package of the commitments is the handler that checks

**The checking package simulates the handler that checks** (`checkingPackage_simulates`). Installed
at the checks of the uses and at their setups, the verifier's package (`checkingPackage`) answers
every operation that a stage of the uses performs as the handler that checks
(`Demonstrandum.Opening.checking`) does, where each use's check tests an occurrence as its setup
says (`CheckShare`). The handler's table of commitments is written as the package's table
(`tableOf`).

The proof goes by the operation. A declared operation has no body and is passed on (`forward`).
An operation of a kind is of the first use with the kind's key (`Keeper.select`), whose place
the package's bodies and its held types name (`dispatch`). At it, the installed package answers
by the language's step of a table (`read_step`, over `tableStep`). The body of a `receive` hears
a commitment, which goes to the end of the table (`record`, from `receipt_body`). The body of a
`query` looks up the commitment of the handle, hears an occurrence, calls the use's check in its
slot and answers where the test passes (`checked_lookup`, from `question_body`). A lookup fails
in both tables at the same names (`table_read`). A program that performs only such operations
gives the same results under both handlers (`Keeper.project`).

SKELETON: real.
-/

@[expose] public section

/-! ## The first use of a key serves each of its admitted labels -/

namespace QuodLibrary.Commitment.Keeper

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open Quod.Datum.Binders

variable {v vocabulary : Vocabulary} {I : Interpretation v} {uses : List Use} {u : Use}
  {before after : List Use} {l : OracleLabel}

/-- A key of one of the uses is the key of a first use with it: no use before that one has
the key. -/
theorem select (k : Key) (present : k ∈ uses.map (·.kind.key)) :
    ∃ before u after, uses = before ++ u :: after ∧ k = u.kind.key ∧
      u.kind.key ∉ before.map (·.kind.key) := by
  induction uses with
  | nil => simp at present
  | cons x xs ih =>
    by_cases h : k = x.kind.key
    · exact ⟨[],x,xs,rfl,h,by simp⟩
    · obtain ⟨before,u,after,rfl,rfl,miss⟩ := ih (by simpa [h] using present)
      exact ⟨x :: before,u,after,rfl,rfl,by simp [h, miss]⟩

/-- The kind of a use whose code serves it has no type parameters. -/
theorem noTypes (serves : u.code.serves vocabulary u.kind = true) :
    u.kind.statics.types = [] := by
  simp only [CommitmentCode.serves, Bool.and_eq_true, List.isEmpty_iff] at serves
  exact serves.1.1.1.1.1.1.1.1.1.1.2

/-- An operation of the kind of a use, where the code serves the kind and the vocabulary
declares it, has as many naturals as the kind and no types. -/
theorem admitted (serves : u.code.serves vocabulary u.kind = true)
    (declared : v.kind? u.kind.key = some u.kind) (op : Operation I) {a : KindOperation}
    (key : op.declaration.key = .ofKind u.kind.key a) :
    op.naturals.length = u.kind.statics.naturals ∧ op.types = [] := by
  have ok := op.label_admitted key
  change (v.kind? u.kind.key).any _ = true at ok
  rw [declared] at ok
  change admits v (u.kind.operation .query) op.naturals op.types = true at ok
  simp only [admits, Bool.and_eq_true, beq_iff_eq] at ok
  have len : op.types.length = u.kind.statics.types.length := length_of_admitsTypes _ _ ok.1.2
  rw [noTypes serves] at len
  exact ⟨ok.1.1.2,List.length_eq_zero_iff.mp len⟩

/-- The use at a label of the kind of a first use with its key, with no types and the
kind's number of naturals, is that use. -/
theorem useAt (miss : u.kind.key ∉ before.map (·.kind.key))
    (key : l.kind = u.kind.key) (types : l.types = [])
    (counted : l.naturals.length = u.kind.statics.naturals) :
    useAt? (before ++ u :: after) l = some u := by
  induction before with
  | nil => simp [useAt?, key, types, counted]
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at miss
    unfold useAt? at *
    have other : x.kind.key ≠ l.kind := by rw [key]; exact Ne.symm miss.1
    simp only [List.cons_append, List.find?_cons, other, decide_false, Bool.false_and,
      ih miss.2]

/-- The setups of the uses, encoded, are as many as the uses. -/
theorem setupLength (setups : SetupsOf I uses) :
    (encodeAll I.carrier _ setups).length = uses.length := by
  induction uses with
  | nil => rfl
  | cons x xs ih =>
    change _ × _ at setups
    obtain ⟨s,ss⟩ := setups
    exact congrArg Nat.succ (ih ss)

end QuodLibrary.Commitment.Keeper

/-! ## Dispatch to a use, its setup and its operation bodies -/

namespace QuodLibrary.Commitment.Keeper

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open Quod.Datum.Binders

variable {v vocabulary : Vocabulary} {I : Interpretation v} {uses : List Use} {u : Use}
  {before after : List Use} {l : OracleLabel}

/-- The use after a list of uses is at the place that is the length of that list. -/
theorem picked :
    (before ++ u :: after)[before.length]? = some u := by
  simp

/-- The setup of the use after a list of uses is at the place that is the length of that
list, and it is paired with the use among the setups. -/
theorem setup (setups : SetupsOf I (before ++ u :: after)) :
    ∃ value, (encodeAll I.carrier _ setups)[before.length]? = some value ∧
      (u,value) ∈ withSetups I setups := by
  have lt : before.length < (encodeAll I.carrier _ setups).length := by
    rw [setupLength]
    simp
  have value := List.getElem?_eq_getElem lt
  exact ⟨_,value,List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨picked,value⟩)⟩

/-- The body of an operation of a use at its place. -/
abbrev Made := Use → Nat → Body

/-- The bodies of a package of uses from a place: for each use, the body of an action of its
kind and the body of its query. -/
def bodies (uses : List Use) (a : KindOperation) (f h : Made) (start : Nat) :
    List (OperationKey × Body) :=
  (uses.zipIdx start).flatMap fun (u,i) =>
    [(.ofKind u.kind.key a, f u i),(.ofKind u.kind.key .query, h u i)]

/-- The bodies of a package of uses hold none for a declared operation. -/
theorem declared (uses : List Use) (a : KindOperation) (f h : Made) (k : Key) (start : Nat) :
    ((bodies uses a f h start).find? (·.1 = .declared k)).map (·.2) = none := by
  induction uses generalizing start with
  | nil => rfl
  | cons x xs ih =>
    simp only [bodies, List.zipIdx_cons, List.flatMap_cons, List.cons_append, List.nil_append,
      List.find?_cons, reduceCtorEq, decide_false] at *
    exact ih _

/-- For the first use with its key, the bodies hold the action's body and the query's body
of that use at its place. -/
theorem found (miss : u.kind.key ∉ before.map (·.kind.key))
    (a : KindOperation) (diff : a ≠ .query) (f h : Made) (start : Nat) :
    let ops := bodies (before ++ u :: after) a f h start
    ((ops.find? (·.1 = .ofKind u.kind.key a)).map (·.2) = some (f u (start + before.length))) ∧
    ((ops.find? (·.1 = .ofKind u.kind.key .query)).map (·.2) =
      some (h u (start + before.length))) := by
  induction before generalizing start with
  | nil => simp [bodies, diff]
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at miss
    specialize ih miss.2 (start + 1)
    simp only [bodies, List.cons_append, List.zipIdx_cons, List.flatMap_cons,
      List.nil_append, List.find?_cons, OperationKey.ofKind.injEq, Ne.symm miss.1, false_and,
      decide_false, List.length_cons] at ih ⊢
    rw [show start + (xs.length + 1) = start + 1 + xs.length by omega]
    exact ih

/-- In a list of keys and types of the uses, the first entry at the key of a first use with
it is that use's type. -/
theorem held (miss : u.kind.key ∉ before.map (·.kind.key)) (what : Use → Ty) :
    (((before ++ u :: after).map fun x => (x.kind.key, what x)).find?
      (·.1 = u.kind.key)).map (·.2) = some (what u) := by
  induction before with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at miss
    simp only [List.cons_append, List.map_cons, List.find?_cons, Ne.symm miss.1, decide_false,
      ih miss.2]

end QuodLibrary.Commitment.Keeper

/-! ## Evaluation of an installed package, with access to its held table -/

namespace QuodLibrary.Commitment.Keeper

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open Quod.Datum.Binders

variable {v vocabulary : Vocabulary} {I : Interpretation v} {uses : List Use} {u : Use}
  {before after : List Use} {l : OracleLabel}

/-- A handler of the operations with the package's state and its table. -/
abbrev Handler (I : Interpretation v) :=
  QueryImpl.Stateful (signature I) (operations I) (Val I.carrier × HeldTable I)

variable {env : Environment I} {pkg : Package} {handler : Handler I}
  {params : Val I.carrier}

/-- An operation that an installed package has no body for is performed as it is, and the
state stays. -/
theorem forward {op : Operation I}
    (installed : evalPackage I env pkg [] [params] = .ok handler)
    (absent : pkg.body? op.declaration.key = none) (state : Val I.carrier × HeldTable I) :
    (handler op).run state = (·,state) <$> perform op := by
  rw [evalPackage_tableStep installed, packageTableStep_absent absent]

/-- The meaning of a body of the package, at its parameters and the values in scope. -/
def run (env : Environment I) (params : Val I.carrier) (body : Body) (op : Operation I)
    (scope : List (Val I.carrier)) :=
  evalBody I env op.naturals body [] (params :: scope).reverse

/-- At an operation with no types, the installed package answers by the step of the table
(`tableStep`) at the kinds that it holds, its body for the operation and the meaning of that
body (`run`). -/
theorem read_step {op : Operation I}
    (installed : evalPackage I env pkg [] [params] = .ok handler)
    (types : op.types = []) (state : Val I.carrier × HeldTable I) :
    (handler op).run state =
      tableStep I (fun k => (pkg.held? k).isSome) (pkg.body? op.declaration.key)
        (fun body => run env params body op) op state := by
  have same : op.statics.families = [] := by simp [Operation.statics, Statics.ofTypes, types]
  rw [evalPackage_tableStep installed]
  unfold packageTableStep operationBody
  simp only [same, List.append_nil, List.nil_append, List.singleton_append]
  rfl

/-- The `receive` of a kind takes no arguments. -/
theorem no_arguments (op : Operation I) {k : Key}
    (receive : op.declaration.key = .ofKind k .receive) :
    encodeAll I.carrier _ op.arguments = [] := by
  obtain ⟨kind, _, same⟩ := op.declared_kind receive
  suffices ∀ ts (values : ElAll I.carrier ts), ts = [] → encodeAll I.carrier ts values = [] from
    this _ _ (by rw [same]; rfl)
  rintro _ _ rfl
  rfl

end QuodLibrary.Commitment.Keeper

/-! ## The two checking bodies, at values -/

namespace QuodLibrary.Commitment.Keeper

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open Quod.Datum.Binders

variable {v vocabulary : Vocabulary} {I : Interpretation v} {uses : List Use} {u : Use}
  {before after : List Use} {l : OracleLabel}

/-- The environment of the checking package: the slots of the checks of the uses, in order. -/
def checkEnv (I : Interpretation v) (uses : List Use) : Environment I :=
  ⟨[], uses.map fun a => meaning I a.code.check, []⟩

/-- The body of the `receive` of a use. -/
def receipt : Made := fun a _ => (a.receiveCode (V := Nat) 1).body 2
/-- The body of the `query` of a use at its place. -/
def question : Made := fun a i => (a.queryCode i (V := Nat) 0 1 2 3).body 4

/-- The code of a `receive` is related to itself at the state and the parameters. -/
theorem receipt_related {A : Type} (u : Use) (params state : A) :
    Code.Related [state,params] (u.receiveCode 1) (u.receiveCode state) := by
  unfold Use.receiveCode
  repeat (first | intro _ | exact rfl | constructor)

/-- The code of a `query` is related to itself at the position, the commitment, the state
and the parameters. -/
theorem question_related {A : Type} (u : Use) (i : Nat) (params state com pos : A) :
    Code.Related [pos,com,state,params] (u.queryCode i 0 1 2 3)
      (u.queryCode i params state com pos) := by
  unfold Use.queryCode
  repeat (first | intro _ | exact rfl | exact rejected_related _ _ | constructor)

/-- The core's `receive` at a type is the line's `receive` at its ground type, encoded. -/
theorem receive_value (env : Environment I) (ns : List Nat)
    (t : Ty) (s : GroundTy) (ok : t.eval ns env.families [] = s) :
    performAt I env ns [] Core.receive.key ⟨[], [t]⟩ [] =
      encode I.carrier s <$> Demonstrandum.Opening.receiveAt I s := by
  rw [performAt_receive env ns [] t s ok, map_eq_bind_pure_comp, Checking.receive_then]
  rfl

/-- **The receipt**: the body of the `receive` of the use at a label hears a commitment
and gives the state and the commitment. -/
theorem receipt_body (found : useAt? uses l = some u) (params state : Val I.carrier)
    (place : Nat) :
    evalBody I (checkEnv I uses) l.naturals (receipt u place) [] [state,params] =
      (fun c => Val.tuple [state,encode I.carrier _ c]) <$>
        Demonstrandum.Opening.receiveAt I ((groundsOf uses).com l) := by
  have same : u.code.com.eval l.naturals (checkEnv I uses).families [] =
      (groundsOf uses).com l := by simp only [groundsOf, found]; rfl
  refine (Code.adequate_body I _ l.naturals (receipt_related u params state) []).trans ?_
  simp only [Use.receiveCode, Code.run_op, receive_value _ _ _ _ same, bind_assoc,
    Function.comp_apply, Code.run_compute, Expression.value, orEnd, pure_bind, Code.run_ret,
    map_eq_bind_pure_comp]
  rfl

/-- The type of an occurrence of the use at a label is the occurrence of the grounds there. -/
theorem type_of_occurrence (found : useAt? uses l = some u) (types : l.types = [])
    (kind : v.kind? l.kind = some u.kind) :
    u.occurrence.eval l.naturals [] [] = (groundsOf uses).occurrence (v := v) l := by
  simp only [Grounds.occurrence, groundsOf, found, OracleLabel.answer, kind,
    typeAt, OracleLabel.statics, Statics.ofTypes, types]
  rfl

/-- The sizes of a kind at naturals as many as its own are those naturals. -/
theorem size_args {ns : List Nat} (counted : ns.length = u.kind.statics.naturals) :
    (KindDecl.sizes u.kind).mapM (sized ns []) = .ok ns := by
  rw [KindDecl.sizes, ← counted, sized_parameters]

/-- A call of the slot of the check of a use is the meaning of that check. -/
theorem call_check {i : Nat} (atUse : uses[i]? = some u) {ns : List Nat}
    (counted : ns.length = u.kind.statics.naturals) (args : List (Val I.carrier)) :
    callAt I (checkEnv I uses) ns [] i (KindDecl.sizes u.kind) args =
      meaning I u.code.check ns args :=
  callAt_known _ _ _ _ _ _ _ _ (by simp [checkEnv, atUse]) (size_args counted)

end QuodLibrary.Commitment.Keeper

/-! ## One test in the selected slot, with the setup from the same position -/

namespace QuodLibrary.Commitment.Keeper

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open Quod.Datum.Binders

variable {v vocabulary : Vocabulary} {I : Interpretation v} {uses : List Use} {u : Use}
  {before after : List Use} {l : OracleLabel}

/-- An occurrence, encoded, is the pair of its answer and its evidence. -/
theorem written_pair {g : Grounds} (r : El I.carrier (g.occurrence (v := v) l)) :
    encode I.carrier (g.occurrence (v := v) l) r =
      .tuple [encode I.carrier (l.answer v) r.1,encode I.carrier (g.evidence l) r.2.1] := rfl

/-- **The question**: the body of the `query` of the use at a label hears an
occurrence, tests it, and gives the state and the answer where the test passes; otherwise it
rejects. -/
theorem question_body {i : Nat} (atUse : uses[i]? = some u)
    (key : l.kind = u.kind.key) (found : useAt? uses l = some u) (types : l.types = [])
    (counted : l.naturals.length = u.kind.statics.naturals)
    (kind : v.kind? l.kind = some u.kind)
    (params : List (Val I.carrier)) {value : Val I.carrier} (got : params[i]? = some value)
    (test : Occurrence I (groundsOf uses) → Process I Bool)
    (share : CheckShare I (groundsOf uses) test u value)
    (state : Val I.carrier) (c : ComOf I (groundsOf uses) l) (p : QueryPosition I l) :
    evalBody I (checkEnv I uses) l.naturals (question u i) []
      [encode I.carrier _ p.val,encode I.carrier _ c,state,.tuple params] =
    (do
      let r ← Demonstrandum.Opening.receiveAt I ((groundsOf uses).occurrence (v := v) l)
      if ← test ⟨l,c,p,r.1,r.2.1⟩ then
        pure (.tuple [state,encode I.carrier (l.answer v) r.1])
      else exit .reject) := by
  refine (Code.adequate_body I _ l.naturals (question_related u i _ _ _ _) []).trans ?_
  have shape : u.occurrence.eval l.naturals (checkEnv I uses).families [] = _ :=
    type_of_occurrence found types kind
  rw [Use.queryCode, Code.run_op, receive_value _ _ _ _ shape, bind_map_left]
  refine bind_congr fun r => ?_
  rw [written_pair]
  simp only [Code.run_compute, Expression.value, projectAt, List.getElem?_cons_zero,
    List.getElem?_cons_succ, got, inScope, orEnd, pure_bind, Code.run_call,
    call_check atUse counted]
  erw [share ⟨l,c,p,r.1,r.2.1⟩ key, bind_map_left]
  apply bind_congr
  intro yes
  cases yes <;> simp [Code.run_branch, rejected_run, Code.run_compute,
    Expression.value, orEnd, Code.run_ret]

end QuodLibrary.Commitment.Keeper

/-! ## The installed checker dispatches at the first matching key -/

namespace QuodLibrary.Commitment.Keeper

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open Quod.Datum.Binders

variable {v vocabulary : Vocabulary} {I : Interpretation v} {uses : List Use} {u : Use}
  {before after : List Use} {l : OracleLabel}

/-- The checking package has no body for a declared operation. -/
theorem no_check (vocabulary : Vocabulary) (uses : List Use) (k : Key) :
    (checkingPackage vocabulary uses).body? (.declared k) = none :=
  declared uses .receive receipt question k 0

/-- For the first use with its key, the checking package holds the kind, and its bodies of
the `receive` and the `query` are those of the use at its place. -/
theorem dispatch (vocabulary : Vocabulary) (after : List Use)
    (miss : u.kind.key ∉ before.map (·.kind.key)) :
    let pkg := checkingPackage vocabulary (before ++ u :: after)
    (pkg.held? u.kind.key).isSome = true ∧
    pkg.body? (.ofKind u.kind.key .receive) = some (receipt u before.length) ∧
    pkg.body? (.ofKind u.kind.key .query) = some (question u before.length) := by
  have bodies := found (after := after) miss .receive (by decide) receipt question 0
  rw [Nat.zero_add] at bodies
  exact ⟨congrArg Option.isSome (held (after := after) miss (·.code.com)), bodies⟩

/-- The step of the checking package at an operation, from the empty state and the table
of a table of commitments. -/
def checker (I : Interpretation v) (vocabulary : Vocabulary) (uses : List Use)
    (params : Val I.carrier) (op : Operation I) (table : Checking.Table I (groundsOf uses)) :=
  let pkg := checkingPackage vocabulary uses
  tableStep I (fun k => (pkg.held? k).isSome) (pkg.body? op.declaration.key)
    (fun body => run (checkEnv I uses) params body op) op (.tuple [],tableOf I table)

variable (test : Occurrence I (groundsOf uses) → Process I Bool)

/-- **A `receive` of a use** under the checking handler is the step of the checking
package, the table written as the package's. -/
theorem record (op : Operation I) (table : Checking.Table I (groundsOf uses))
    (params : Val I.carrier)
    (place : Nat) (get : op.declaration.key = .ofKind u.kind.key .receive)
    (holds : ((checkingPackage vocabulary uses).held? u.kind.key).isSome = true)
    (body : (checkingPackage vocabulary uses).body? (.ofKind u.kind.key .receive) =
      some (receipt u place))
    (here : useAt? uses (op.label u.kind.key) = some u) :
    Prod.map id (fun next => (Val.tuple [], tableOf I next)) <$>
        (checking I (groundsOf uses) test (.inl op)).run table =
      checker I vocabulary uses params op table := by
  have read := receipt_body here params (.tuple [] : Val I.carrier) place
  change evalBody I _ op.naturals _ _ _ = _ at read
  simp only [checking, StateT.run_mk, checker, tableStep, heldStep, get, body, holds, ↓reduceIte,
    run, no_arguments op get, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, read, bind_map_left, map_bind]
  refine bind_congr fun com => ?_
  simp only [tableOf, List.length_map, map_eq_bind_pure_comp, Function.comp_apply,
    pure_bind, Prod.map, List.map_append, List.map_cons, List.map_nil]
  rfl

end QuodLibrary.Commitment.Keeper

/-! ## A lookup succeeds in both tables at the same label and index -/

namespace QuodLibrary.Commitment.Keeper

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open Quod.Datum.Binders

variable {v vocabulary : Vocabulary} {I : Interpretation v} {uses : List Use} {u : Use}
  {before after : List Use} {l : OracleLabel}

/-- A map of an end is the end. -/
theorem map_end {α β : Type} (f : α → β) (e : Ending) :
    f <$> (exit e : Process I α) = exit e := by
  rw [map_eq_bind_pure_comp, exit_bind]

/-- The value that the table of commitments holds at a name for a label. -/
theorem table_read (table : Checking.Table I (groundsOf uses)) (name : Nat) :
    HeldTable.at? (I := I) (tableOf I table) l name =
    match table[name]? with
    | none => none
    | some ⟨k,x⟩ => if k = l then some (encode I.carrier ((groundsOf uses).com k) x) else none :=
  by
    unfold tableOf
    rw [HeldTable.at?, List.getElem?_map]
    cases table[name]? <;> rfl

/-- **A `query` of a use** under the checking handler is the step of the checking
package, the table written as the package's. -/
theorem checked_lookup (test : Occurrence I (groundsOf uses) → Process I Bool)
    (op : Operation I) (table : Checking.Table I (groundsOf uses))
    (params : List (Val I.carrier)) {i : Nat}
    (get : op.declaration.key = .ofKind u.kind.key .query)
    (holds : ((checkingPackage vocabulary uses).held? u.kind.key).isSome = true)
    (body : (checkingPackage vocabulary uses).body? (.ofKind u.kind.key .query) =
      some (question u i))
    (here : useAt? uses (op.label u.kind.key) = some u)
    (atUse : uses[i]? = some u) (types : op.types = [])
    (counted : op.naturals.length = u.kind.statics.naturals)
    (kind : v.kind? u.kind.key = some u.kind)
    {value : Val I.carrier} (got : params[i]? = some value)
    (share : CheckShare I (groundsOf uses) test u value) :
    Prod.map id (fun next => (Val.tuple [], tableOf I next)) <$>
        (checking I (groundsOf uses) test (.inl op)).run table =
      checker I vocabulary uses (.tuple params) op table := by
  obtain ⟨_, name, pos, args⟩ := op.query_shape get
  let p : QueryPosition I (op.label u.kind.key) := ⟨pos, op.admitted_query get⟩
  have ask := op.query_of_arguments get name pos args
  simp only [checking, StateT.run_mk, checker, tableStep, heldStep, get, ask, body, holds,
    ↓reduceIte, args, table_read]
  cases table[name]? with
  | none => exact map_end _ _
  | some entry =>
    obtain ⟨label,c⟩ := entry
    by_cases eq : label = op.label u.kind.key
    · subst label
      have correct := question_body atUse rfl here types counted kind params got test share
        (.tuple []) c p
      change evalBody I _ op.naturals _ _ _ = _ at correct
      simp only [↓reduceDIte, ↓reduceIte, run, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, map_bind]
      erw [correct, bind_assoc]
      refine bind_congr fun r => ?_
      erw [bind_assoc]
      refine bind_congr fun ok => ?_
      cases ok
      · simp only [Bool.false_eq_true, ↓reduceIte, map_end, exit_bind]
        rfl
      · simp only [↓reduceIte, pure_bind, map_bind, map_pure]
        rw [map_eq_bind_pure_comp]
        rfl
    · simp only [eq, ↓reduceIte, ↓reduceDIte, map_end]
      rfl

end QuodLibrary.Commitment.Keeper

/-! ## One operation of the checking package -/

namespace QuodLibrary.Commitment

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open Keeper

variable {v : Vocabulary} (I : Interpretation v)

/-- **The checking package simulates the handler that checks.** Installed at the checks of the
uses and at their setups, the package answers an operation as the handler that checks does at the
same table of commitments, written as the package's table. The operation is any but a `send` of a
kind, and its kind, where it has one, is among the uses'. Each use's check tests an occurrence as
its setup says (`shares`). -/
theorem checkingPackage_simulates (vocabulary : Vocabulary) (uses : List Use)
    (test : Occurrence I (groundsOf uses) → Process I Bool)
    (serves : ∀ use ∈ uses, use.code.serves vocabulary use.kind = true)
    (setups : SetupsOf I uses)
    (shares : ∀ entry ∈ withSetups I setups, CheckShare I (groundsOf uses) test entry.1 entry.2)
    {handler : QueryImpl.Stateful (signature I) (operations I) (Val I.carrier × HeldTable I)}
    (installed : evalPackage I
      ⟨[], uses.map fun use => meaning I use.code.check, []⟩ (checkingPackage vocabulary uses)
      [] [setupsValue I setups] = .ok handler)
    (served : List Key) (all : uses.map (·.kind.key) = served) :
    ∀ (operation : Operation I) (table : Handles OracleLabel (ComOf I (groundsOf uses))),
      (∀ kind action, operation.declaration.key = .ofKind kind action → kind ∈ served ∧
        action ≠ .send) →
      Prod.map id (fun next => (Val.tuple [], tableOf I next)) <$>
          (checking I (groundsOf uses) test (.inl operation)).run table =
        (handler operation).run (.tuple [], tableOf I table) := by
  have declared : ∀ use ∈ uses, v.kind? use.kind.key = some use.kind := fun use member =>
    CommitmentCode.serves_declared (serves use member) (evalPackage_holds installed)
  subst served
  intro op table permitted
  cases key : op.declaration.key with
  | declared k =>
    have no : (checkingPackage vocabulary uses).body? op.declaration.key = none := by
      rw [key]
      exact no_check _ _ _
    rw [forward installed no]
    simp only [checking, StateT.run_mk, key]
    rfl
  | ofKind k a =>
    obtain ⟨present,allowed⟩ := permitted k a key
    obtain ⟨before,u,after,rfl,rfl,miss⟩ := Keeper.select k present
    have mem : u ∈ before ++ u :: after := by simp
    have known := declared u mem
    obtain ⟨counted,types⟩ := Keeper.admitted (serves u mem) known op key
    have here := useAt (after := after) (l := op.label u.kind.key) miss rfl types counted
    obtain ⟨holds,body,ask⟩ := dispatch vocabulary after miss
    rw [read_step installed types]
    cases a with
    | send => exact (allowed rfl).elim
    | receive => exact Keeper.record test op table _ _ key holds body here
    | query =>
      obtain ⟨x,atPlace,inList⟩ := setup setups
      exact checked_lookup test op table _ key holds ask here picked types counted known
        atPlace (shares _ inList)

end QuodLibrary.Commitment

/-! ## A program under the package, from the state and an empty table -/

namespace QuodLibrary.Commitment.Keeper

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open Quod.Datum.Binders

variable {v : Vocabulary} {I : Interpretation v}

/-- A process that performs only operations at which the package's handler and a handler
of the theory agree, through a map of the theory's states, gives the same results under both. -/
theorem project {τ α : Type} (h : Handler I) (theory : QueryImpl (signature I)
    (StateT τ (Process I))) (rep : τ → Val I.carrier × HeldTable I)
    (keys : List OperationKey)
    (step : ∀ (op : Operation I) t, op.declaration.key ∈ keys →
      Prod.map id rep <$> (theory (.inl op)).run t = (h op).run (rep t))
    (stop : ∀ e, theory (.inr e) = liftM (liftM ((signature I).query (.inr e)) :
      Process I (control.Range e)))
    (p : Process I α) (only : Effects.Only keys p)
    (t : τ) (s : Val I.carrier × HeldTable I) (agree : s = rep t) :
    Prod.fst <$> (simulateQ (underPackage I h) p).run s =
      Prod.fst <$> (simulateQ theory p).run t := by
  induction p using OracleComp.inductionOn generalizing s t with
  | pure => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    cases q with
    | inl op =>
      have eq : (underPackage I h (.inl op)).run s = (h op).run s := rfl
      rw [eq, agree, ← step op t only.1, bind_map_left]
      exact bind_congr fun r => ih r.1 (only.2 _) _ _ rfl
    | inr e =>
      have eq : underPackage I h (.inr e) =
          liftM (liftM ((signature I).query (.inr e)) : Process I (control.Range e)) := rfl
      simp only [eq, stop, StateT.run_monadLift, bind_assoc, pure_bind]
      exact bind_congr fun r => nomatch r


end QuodLibrary.Commitment.Keeper

end
