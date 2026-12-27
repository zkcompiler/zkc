module

public import QuodLibrary.Commitment.Law
public import Demonstrandum.Semantics.Kind
public import Demonstrandum.Semantics.Checked.Strict

/-!
# The prover's package of the commitments is the handler that commits

**The committing package simulates the handler that commits** (`committingPackage_simulates`).
What a prover runs of each use is a function of the use here (`Quod.Datum.committingUses`).
Installed at the commitments and presentations of the uses and at their setups, the prover's package
(`committingPackage`) answers every operation that a stage of the uses performs as the handler that
commits (`Demonstrandum.Opening.committing`) does, where the commitment and the presentation that
the prover runs of each use are the programs of the grounds as its setup says (`CommitShare`). The
handler's saved table is written as the package's table (`heldTable`).

The proof follows the verifier's (`QuodLibrary.Commitment.Law`). The slots of use `i` are at
`2 i` and `2 i + 1` (`paired_slots`). The body of a `send` commits to the payload, says the
commitment and keeps the payload with what the commitment keeps (`commit_slot`, from
`creation_body`). The body of a `query` reads the answer from the payload kept, presents its
evidence and says the occurrence (`commit_lookup`, from `opening_body`).

SKELETON: real.
-/

@[expose] public section

/-! ## Calling the kind reader and sending a written value -/

namespace QuodLibrary.Commitment.Keeper

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open Quod.Datum.Binders

variable {v vocabulary : Vocabulary} {I : Interpretation v} {uses : List Use} {u : Use}
  {before after : List Use} {l : OracleLabel}

/-- The sizes of the read of a declared kind at naturals as many as its own are their
values. -/
theorem reader_sizes (I : Interpretation v) (k : KindDecl)
    (here : v.kind? k.key = some k) (ns : List Nat)
    (counted : ns.length = k.statics.naturals) :
    k.readArgs.naturals.mapM (sized ns []) =
      .ok (k.readArgs.naturals.map (·.eval ns [])) := by
  obtain ⟨declaration,meaning,typed,_⟩ := I.typed_reader here
  have seen : v.functionInScope? k.read = some declaration := by
    rw [← I.typed?_declaration,typed]
    rfl
  have reads := Vocabulary.reads_of_check I.checked here
  simp only [Vocabulary.reads, seen, FunctionDecl.readsAs, Bool.and_eq_true, Place.staticRules,
    List.all_cons, beq_iff_eq] at reads
  apply mapM_sized_of_wellScoped
  rw [counted]
  exact Demonstrandum.Place.wellScoped_of_sizesAll reads.1.1.2.2.1

/-- The call of the read of a kind at a payload and a position is the interpretation's
read. -/
theorem read_call (env : Environment I) (empty : env.families = []) (k : KindDecl)
    (here : v.kind? k.key = some k) (same : l.kind = k.key)
    (types : l.types = []) (counted : l.naturals.length = k.statics.naturals)
    (x : PayloadOf I l) (p : QueryPosition I l) :
    Expression.value I env l.naturals [] (.function k.read k.readArgs
      [encode I.carrier _ x,encode I.carrier _ p.val]) =
        .ok (encode I.carrier _ (I.read l x p)) := by
  have label : v.kind? l.kind = some k := same.symm ▸ here
  simp only [Expression.value, reader_sizes I k here _ counted, Except.bind, empty]
  have actual := I.apply_label l k label x p
  simp only [OracleLabel.statics,Statics.reader, Statics.ofTypes, types, List.map_nil] at actual
  exact actual

/-- The core's `send` at a type of a value is the line's `send` at its ground type. -/
theorem send_value (env : Environment I) (ns : List Nat) (type : Ty) (ground : GroundTy)
    (same : type.eval ns env.families [] = ground) (x : El I.carrier ground)
    {α : Type} (after : Process I α) :
    (performAt I env ns [] Core.send.key ⟨[],[type]⟩ [encode I.carrier ground x] >>= fun _ =>
      after) = (sendAt I ground x >>= fun _ => after) := by
  simp only [performAt,sendAt,List.mapM_nil,except_pure_ok,Except.bind,List.map,same]
  cases Operation.ofValues I Core.send.key [] [ground] [encode I.carrier ground x] <;>
    simp only [bind_map_left,exit_bind]


end QuodLibrary.Commitment.Keeper

/-! ## Paired commitment and presentation slots -/

namespace QuodLibrary.Commitment.Keeper

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open Quod.Datum.Binders

variable {v vocabulary : Vocabulary} {I : Interpretation v} {uses : List Use} {u : Use}
  {runs : Use → CommittingCode} {before after : List Use} {l : OracleLabel}

/-- The environment of the committing package: for each use, the slot of its commitment
and then of its presentation. -/
def commitEnv (I : Interpretation v) (runs : Use → CommittingCode) (uses : List Use) :
    Environment I :=
  ⟨[], uses.flatMap fun a => [meaning I (runs a).commit, meaning I (runs a).present], []⟩

/-- The body of the `send` of a use at its place. -/
def creation (runs : Use → CommittingCode) : Made := fun a i =>
  ((⟨a, runs a⟩ : CommittingUse).sendCode i (V := Nat) 0 1 2).body 3
/-- The body of the `query` of a use at its place, on the prover's side. -/
def opening (runs : Use → CommittingCode) : Made := fun a i =>
  ((⟨a, runs a⟩ : CommittingUse).answerCode i (V := Nat) 0 1 2 3).body 4

/-- The code of a `send` is related to itself at the payload, the state and the parameters. -/
theorem creation_related {A : Type} (u : CommittingUse) (i : Nat) (params state payload : A) :
    Code.Related [payload,state,params] (u.sendCode i 0 1 2)
      (u.sendCode i params state payload) := by
  unfold CommittingUse.sendCode
  repeat (first | intro _ | exact rfl | constructor)

/-- The code of an answer is related to itself at the position, what is kept, the state and
the parameters. -/
theorem opening_related {A : Type} (u : CommittingUse) (i : Nat) (params state saved pos : A) :
    Code.Related [pos,saved,state,params] (u.answerCode i 0 1 2 3)
      (u.answerCode i params state saved pos) := by
  unfold CommittingUse.answerCode
  repeat (first | intro _ | exact rfl | constructor)

/-- The slots of the use at a place are at twice the place, the commitment, and after it, the
presentation. -/
theorem paired_slots (I : Interpretation v) {i : Nat} (atUse : uses[i]? = some u) :
    (commitEnv I runs uses).slots[2*i]? = some (meaning I (runs u).commit) ∧
    (commitEnv I runs uses).slots[2*i+1]? = some (meaning I (runs u).present) := by
  induction uses generalizing i with
  | nil => simp at atUse
  | cons a rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at atUse
      subst a
      exact ⟨rfl,rfl⟩
    | succ i =>
      rw [List.getElem?_cons_succ] at atUse
      simp only [commitEnv, List.flatMap_cons, List.cons_append, List.nil_append, Nat.mul_succ,
        List.getElem?_cons_succ]
      exact ih atUse

/-- A call of the slot of the commitment of a use is the meaning of that commitment. -/
theorem call_commit {i : Nat} (atUse : uses[i]? = some u) {ns : List Nat}
    (counted : ns.length = u.kind.statics.naturals) (args : List (Val I.carrier)) :
    callAt I (commitEnv I runs uses) ns [] (2*i) (KindDecl.sizes u.kind) args =
      meaning I (runs u).commit ns args :=
  callAt_known _ _ _ _ _ _ _ _ (paired_slots I atUse).1 (size_args counted)

/-- A call of the slot of the presentation of a use is the meaning of that presentation. -/
theorem call_present {i : Nat} (atUse : uses[i]? = some u) {ns : List Nat}
    (counted : ns.length = u.kind.statics.naturals) (args : List (Val I.carrier)) :
    callAt I (commitEnv I runs uses) ns [] (2*i+1) (KindDecl.sizes u.kind) args =
      meaning I (runs u).present ns args :=
  callAt_known _ _ _ _ _ _ _ _ (paired_slots I atUse).2 (size_args counted)


end QuodLibrary.Commitment.Keeper

/-! ## Storing a payload and presenting one opening at the selected slots -/

namespace QuodLibrary.Commitment.Keeper

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open Quod.Datum.Binders

variable {v vocabulary : Vocabulary} {I : Interpretation v} {uses : List Use} {u : Use}
  {runs : Use → CommittingCode} {before after : List Use} {l : OracleLabel}

/-- **The creation**: the body of the `send` of the use at a label commits to the
payload, says the commitment, and gives the state, the payload and what is kept. -/
theorem creation_body {i : Nat} (atUse : uses[i]? = some u)
    (key : l.kind = u.kind.key) (found : useAt? uses l = some u)
    (counted : l.naturals.length = u.kind.statics.naturals)
    (params : List (Val I.carrier)) {value : Val I.carrier} (got : params[i]? = some value)
    (programs : Programs I (groundsOf uses) (keptOf uses runs))
    (share : CommitShare I (groundsOf uses) programs ⟨u, runs u⟩ value)
    (state : Val I.carrier) (x : SentOf I (groundsOf uses) l) :
    evalBody I (commitEnv I runs uses) l.naturals (creation runs u i) []
      [encode I.carrier _ x.val,state,.tuple params] =
    (do
      let made ← programs.commit l x
      sendAt I ((groundsOf uses).com l) made.1
      pure (.tuple [state,.tuple [encode I.carrier _ x.val,encode I.carrier _ made.2]])) := by
  refine (Code.adequate_body I _ l.naturals (creation_related ⟨u, runs u⟩ i _ _ _) []).trans ?_
  have shape : u.code.com.eval l.naturals (commitEnv I runs uses).families [] =
      (groundsOf uses).com l := by simp [groundsOf,found,commitEnv]
  simp only [CommittingUse.sendCode,Code.run_compute,Expression.value,projectAt,got,inScope,orEnd,
    pure_bind,Code.run_call,call_commit atUse counted]
  erw [share.commit l x key, bind_map_left]
  apply bind_congr
  intro made
  simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,orEnd,pure_bind,
    Code.run_op,Code.run_compute,Expression.value,Code.run_ret]
  erw [send_value _ _ _ _ shape]

/-- **The opening**: the body of the `query` of the use at a label reads the answer,
presents the evidence, says the occurrence, and gives the state and the answer. -/
theorem opening_body {i : Nat} (atUse : uses[i]? = some u)
    (key : l.kind = u.kind.key) (found : useAt? uses l = some u) (types : l.types = [])
    (counted : l.naturals.length = u.kind.statics.naturals)
    (kind : v.kind? u.kind.key = some u.kind)
    (params : List (Val I.carrier)) {value : Val I.carrier} (got : params[i]? = some value)
    (programs : Programs I (groundsOf uses) (keptOf uses runs))
    (share : CommitShare I (groundsOf uses) programs ⟨u, runs u⟩ value)
    (state : Val I.carrier) (x : SentOf I (groundsOf uses) l) (y : KeptOf I (keptOf uses runs) l)
    (p : QueryPosition I l) :
    evalBody I (commitEnv I runs uses) l.naturals (opening runs u i) []
      [encode I.carrier _ p.val,.tuple [encode I.carrier _ x.val,encode I.carrier _ y],
        state,.tuple params] =
    (do
      let answer := I.read l x.val p
      let evidence ← programs.present l x y p
      sendAt I ((groundsOf uses).occurrence (v := v) l) (answer,evidence,())
      pure (.tuple [state,encode I.carrier _ answer])) := by
  refine (Code.adequate_body I _ l.naturals (opening_related ⟨u, runs u⟩ i _ _ _ _) []).trans ?_
  have shape : u.occurrence.eval l.naturals (commitEnv I runs uses).families [] = _ :=
    type_of_occurrence found types (by rw [key]; exact kind)
  have reads := read_call (commitEnv I runs uses) rfl _ kind key types counted x.val p
  simp only [CommittingUse.answerCode,Code.run_compute,Expression.value,projectAt,
    List.getElem?_cons_zero,List.getElem?_cons_succ,got,inScope,orEnd,pure_bind]
  simp only [Expression.value] at reads
  erw [reads]
  simp only [pure_bind,Code.run_call,call_present atUse counted]
  erw [share.present l x y p key, bind_map_left]
  apply bind_congr
  intro ev
  simp only [Code.run_compute, Expression.value, orEnd, pure_bind, Code.run_op, Code.run_ret]
  exact send_value _ _ _ _ shape (I.read l x.val p,ev,()) _


end QuodLibrary.Commitment.Keeper

/-! ## Placement of each use and the creation of a new handle -/

namespace QuodLibrary.Commitment.Keeper

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open Quod.Datum.Binders

variable {v vocabulary : Vocabulary} {I : Interpretation v} {uses : List Use} {u : Use}
  {runs : Use → CommittingCode} {before after : List Use} {l : OracleLabel}

/-- The prover's table: for each handle, the payload said and what is kept of it. -/
abbrev SavedTable (I : Interpretation v) (uses : List Use) (runs : Use → CommittingCode) :=
  Handles OracleLabel (SavedOf I (groundsOf uses) (keptOf uses runs))

/-- The committing package at uses, given what the prover runs of each. -/
abbrev committingAt (vocabulary : Vocabulary) (runs : Use → CommittingCode) (uses : List Use) :
    Package :=
  committingPackage vocabulary (committingUses runs uses)

/-- The bodies of the committing package are those of the uses with what the prover runs of
each. -/
theorem operations_of_runs (vocabulary : Vocabulary) (uses : List Use) :
    (committingAt vocabulary runs uses).operations =
      bodies uses .send (creation runs) (opening runs) 0 := by
  simp only [committingPackage, committingUses, List.zipIdx_map, List.flatMap_map, bodies]
  rfl

/-- The committing package has no body for a declared operation. -/
theorem no_commit (vocabulary : Vocabulary) (uses : List Use) (k : Key) :
    (committingAt vocabulary runs uses).body? (.declared k) = none := by
  rw [Package.body?, operations_of_runs]
  exact declared uses .send (creation runs) (opening runs) k 0

/-- For the first use with its key, the committing package holds the kind, and its bodies
of the `send` and the `query` are those of the use at its place. -/
theorem commit_dispatch (vocabulary : Vocabulary) (after : List Use)
    (miss : u.kind.key ∉ before.map (·.kind.key)) :
    let pkg := committingAt vocabulary runs (before ++ u :: after)
    (pkg.held? u.kind.key).isSome = true ∧
    pkg.body? (.ofKind u.kind.key .send) = some (creation runs u before.length) ∧
    pkg.body? (.ofKind u.kind.key .query) = some (opening runs u before.length) := by
  have bodies := found (after := after) miss .send (by decide) (creation runs) (opening runs) 0
  rw [Nat.zero_add, ← operations_of_runs vocabulary] at bodies
  refine ⟨?_, bodies⟩
  have holds := held (after := after) miss fun use => (⟨use, runs use⟩ : CommittingUse).kept
  change (Option.map _ (List.find? _ (List.map _ (List.map _ _)))).isSome = true
  rw [List.map_map]
  exact congrArg Option.isSome holds

/-- The step of the committing package at an operation, from the empty state and the table
of a saved table. -/
def committer (I : Interpretation v) (vocabulary : Vocabulary) (uses : List Use)
    (runs : Use → CommittingCode) (params : Val I.carrier) (op : Operation I)
    (table : SavedTable I uses runs) :=
  let pkg := committingAt vocabulary runs uses
  tableStep I (fun k => (pkg.held? k).isSome) (pkg.body? op.declaration.key)
    (fun body => run (commitEnv I runs uses) params body op) op (.tuple [],heldTable I table)

/-- A payload said, encoded, is read back as itself. -/
theorem sent_value {g : Grounds} (x : SentOf I g l) :
    sent? I g l (encode I.carrier _ x.val) = some x := by
  simp [sent?, x.property, decode_encode]

/-- **A `send` of a use** under the committing handler is the step of the committing
package, the table written as the package's. -/
theorem commit_slot (programs : Programs I (groundsOf uses) (keptOf uses runs))
    (op : Operation I) (table : SavedTable I uses runs)
    (params : List (Val I.carrier)) {i : Nat}
    (get : op.declaration.key = .ofKind u.kind.key .send)
    (holds : ((committingAt vocabulary runs uses).held? u.kind.key).isSome = true)
    (body : (committingAt vocabulary runs uses).body? (.ofKind u.kind.key .send) =
      some (creation runs u i))
    (here : useAt? uses (op.label u.kind.key) = some u)
    (atUse : uses[i]? = some u)
    (counted : op.naturals.length = u.kind.statics.naturals)
    {value : Val I.carrier} (got : params[i]? = some value)
    (share : CommitShare I (groundsOf uses) programs ⟨u, runs u⟩ value) :
    Prod.map id (fun next => (Val.tuple [], heldTable I next)) <$>
        (committing I (groundsOf uses) programs (.inl op)).run table =
      committer I vocabulary uses runs (.tuple params) op table := by
  obtain ⟨_, payload,args⟩ := op.send_shape get
  have served : (groundsOf uses).serves (op.label u.kind.key) = true := by
    simp [groundsOf,here]
  let x : SentOf I (groundsOf uses) (op.label u.kind.key) := ⟨payload,served⟩
  have sent : sent? I (groundsOf uses) (op.label u.kind.key) (encode I.carrier _ payload) =
      some x := sent_value x
  have read := creation_body atUse rfl here counted params got programs share (.tuple []) x
  change evalBody I _ op.naturals _ _ _ = _ at read
  simp only [committing,StateT.run_mk,committer,tableStep,heldStep,get,body,holds,↓reduceIte,args,
    sent,inScope,orEnd,pure_bind,run,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.cons_append,map_bind]
  erw [read,bind_assoc]
  apply bind_congr
  intro made
  erw [bind_assoc]
  apply bind_congr
  intro _
  simp only [heldTable,List.length_map,map_eq_bind_pure_comp,Function.comp_apply,pure_bind,
    Prod.map,List.map_append,List.map_cons,List.map_nil]
  rfl


end QuodLibrary.Commitment.Keeper

/-! ## Presenting a stored payload through the installed package -/

namespace QuodLibrary.Commitment.Keeper

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open Quod.Datum.Binders

variable {v vocabulary : Vocabulary} {I : Interpretation v} {uses : List Use} {u : Use}
  {runs : Use → CommittingCode} {before after : List Use} {l : OracleLabel}

/-- The value that the saved table holds at a name for a label. -/
theorem held_read (table : SavedTable I uses runs) (name : Nat) :
    HeldTable.at? (I := I) (heldTable I table) l name =
    match table[name]? with
    | none => none
    | some ⟨k,x⟩ => if k = l then some (.tuple [encode I.carrier _ x.1.val,
      encode I.carrier _ x.2]) else none :=
  by
    unfold heldTable
    rw [HeldTable.at?, List.getElem?_map]
    cases table[name]? <;> rfl

/-- **A `query` of a use** under the committing handler is the step of the committing
package, the table written as the package's. -/
theorem commit_lookup (programs : Programs I (groundsOf uses) (keptOf uses runs))
    (op : Operation I) (table : SavedTable I uses runs)
    (params : List (Val I.carrier)) {i : Nat}
    (get : op.declaration.key = .ofKind u.kind.key .query)
    (holds : ((committingAt vocabulary runs uses).held? u.kind.key).isSome = true)
    (body : (committingAt vocabulary runs uses).body? (.ofKind u.kind.key .query) =
      some (opening runs u i))
    (here : useAt? uses (op.label u.kind.key) = some u)
    (atUse : uses[i]? = some u) (types : op.types = [])
    (counted : op.naturals.length = u.kind.statics.naturals)
    (kind : v.kind? u.kind.key = some u.kind)
    {value : Val I.carrier} (got : params[i]? = some value)
    (share : CommitShare I (groundsOf uses) programs ⟨u, runs u⟩ value) :
    Prod.map id (fun next => (Val.tuple [], heldTable I next)) <$>
        (committing I (groundsOf uses) programs (.inl op)).run table =
      committer I vocabulary uses runs (.tuple params) op table := by
  obtain ⟨_, name, pos, args⟩ := op.query_shape get
  let p : QueryPosition I (op.label u.kind.key) := ⟨pos, op.admitted_query get⟩
  have ask := op.query_of_arguments get name pos args
  simp only [committing, StateT.run_mk, committer, tableStep, heldStep, get, ask, body, holds,
    ↓reduceIte, args, held_read]
  cases table[name]? with
  | none => exact map_end _ _
  | some entry =>
    obtain ⟨label,x,y⟩ := entry
    by_cases eq : label = op.label u.kind.key
    · subst label
      have correct := opening_body atUse rfl here types counted kind params got programs share
        (.tuple []) x y p
      change evalBody I _ op.naturals _ _ _ = _ at correct
      simp only [↓reduceDIte, ↓reduceIte, run, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, map_bind]
      erw [correct, bind_assoc]
      refine bind_congr fun ev => ?_
      erw [bind_assoc]
      refine bind_congr fun _ => ?_
      simp only [pure_bind, map_pure]
      rw [map_eq_bind_pure_comp]
      rfl
    · simp only [eq, ↓reduceIte, ↓reduceDIte, map_end]
      rfl

end QuodLibrary.Commitment.Keeper

/-! ## One operation of the committing package -/

namespace QuodLibrary.Commitment

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open Keeper

variable {v : Vocabulary} (I : Interpretation v)

/-- **The committing package simulates the handler that commits.** Installed at the programs of
the uses that commit and present and at their setups, the package answers an operation as the
handler that commits does at the same table of what is saved, written as the package's table. The
operation is any but a `receive` of a kind, and its kind, where it has one, is among the uses'.
Each use's two programs commit and present as its setup says (`shares`). -/
theorem committingPackage_simulates (vocabulary : Vocabulary) (uses : List Use)
    (runs : Use → CommittingCode) (programs : Programs I (groundsOf uses) (keptOf uses runs))
    (serves : ∀ use ∈ uses, use.code.serves vocabulary use.kind = true)
    (setups : SetupsOf I uses)
    (shares : ∀ entry ∈ withSetups I setups,
      CommitShare I (groundsOf uses) programs ⟨entry.1, runs entry.1⟩ entry.2)
    {handler : QueryImpl.Stateful (signature I) (operations I) (Val I.carrier × HeldTable I)}
    (installed : evalPackage I
      ⟨[], uses.flatMap fun use => [meaning I (runs use).commit, meaning I (runs use).present], []⟩
      (committingAt vocabulary runs uses) [] [setupsValue I setups] = .ok handler)
    (served : List Key) (all : uses.map (·.kind.key) = served) :
    ∀ (operation : Operation I) (table : Keeper.SavedTable I uses runs),
      (∀ kind action, operation.declaration.key = .ofKind kind action → kind ∈ served ∧
        action ≠ .receive) →
      Prod.map id (fun next => (Val.tuple [], heldTable I next)) <$>
          (committing I (groundsOf uses) programs (.inl operation)).run table =
        (handler operation).run (.tuple [], heldTable I table) := by
  have declared : ∀ use ∈ uses, v.kind? use.kind.key = some use.kind := fun use member =>
    CommitmentCode.serves_declared (serves use member) (evalPackage_holds installed)
  subst served
  intro op table permitted
  cases key : op.declaration.key with
  | declared k =>
    have no : (committingAt vocabulary runs uses).body? op.declaration.key = none := by
      rw [key]
      exact no_commit _ _ _
    rw [forward installed no]
    simp only [committing, StateT.run_mk, key]
    rfl
  | ofKind k a =>
    obtain ⟨present,allowed⟩ := permitted k a key
    obtain ⟨before,u,after,rfl,rfl,miss⟩ := Keeper.select k present
    have mem : u ∈ before ++ u :: after := by simp
    have known := declared u mem
    obtain ⟨counted,types⟩ := Keeper.admitted (serves u mem) known op key
    have here := useAt (after := after) (l := op.label u.kind.key) miss rfl types counted
    obtain ⟨holds,body,ask⟩ := commit_dispatch vocabulary after miss
    rw [read_step installed types]
    obtain ⟨x,atPlace,inList⟩ := setup setups
    cases a with
    | receive => exact (allowed rfl).elim
    | send =>
      exact commit_slot programs op table _ key holds body here picked counted
        atPlace (shares _ inList)
    | query =>
      exact commit_lookup programs op table _ key holds ask here picked types counted known
        atPlace (shares _ inList)

end QuodLibrary.Commitment

end
