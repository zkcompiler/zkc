module

public import Demonstrandum.Source.Supported
import Demonstrandum.Bridge.Restrict

/-!
# The steps of a run, read as a hearing and as deciding

Reading a process as a hearing is a map of monads (`hearingOfBy_bind`), so the hearing of a run
follows the run step by step: an operation of no argument is a heard or a drawn value at its
node, a branch the arm that the subject selects, a loop the rounds of the body read one by one,
at a symbolic number of rounds (`rounds_map`), a call the hearing of what fills the slot. These
are proved here against the interpreter.

Reading a process as deciding is a map of monads too (`decidingOf_bind`), and the
decision's code is the decision fold step by step: a read of the transcript is its entry, a
computation of every role is the action's meaning, a told check holds or the decision fails.

The hearer that the compiler gives is the hearing of the description (`hearing_code`): it is
a call of the live program of the public verifiers (`eval_hearerCode`), whose meaning is their
run (`Quod.Datum.ResolvedDescription.program_run`), at the claim. What is owed of the
decision is the induction that glues the steps, at the naturals of the description
(`decision_code_counted`): the code binds values that the fold does not (the transcript of an
arm, the state of a loop), so the two environments are related by the code's scope
(`Quod.Datum.CodeScope`), and the loop's rounds are packed into tuples. At another count of
naturals the code and the fold both end with a fault (`decision_code_miscounted`), so the
decision's code and the fold are one decision at every list of naturals (`decision_code`).
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} (I : Interpretation v)

/-! ## Maps of monads through the interpreter's loop -/

/-- A map of monads commutes with `collectFrom`: one induction on the rounds left. -/
theorem collectFrom_map {m n : Type → Type} [Monad m] [Monad n]
    (φ : ∀ {α : Type}, m α → n α)
    (φ_pure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
    (φ_bind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a => φ (f a))
    {length : Nat} {β : Fin length → Type} (each : (position : Fin length) → m (β position)) :
    (remaining : Nat) → (collected : Array ((position : Fin length) × β position)) →
    (within : remaining ≤ length) → (size : collected.size = length - remaining) →
    (inOrder : ∀ (index : Nat) (below : index < collected.size),
      (collected[index]'below).1.val = index) →
    φ (collectFrom each collected remaining within size inOrder) =
      collectFrom (fun position => φ (each position)) collected remaining within size inOrder
  | 0, collected, within, size, inOrder => by
    simp only [collectFrom]
    exact φ_pure _
  | remaining + 1, collected, within, size, inOrder => by
    simp only [collectFrom]
    rw [φ_bind]
    congr 1
    funext value
    exact collectFrom_map φ φ_pure φ_bind each remaining _ _ _ _

/-- A map of monads lifted to a state monad. -/
def liftState {m n : Type → Type} {σ : Type} (φ : ∀ {α : Type}, m α → n α) {α : Type}
    (x : StateT σ m α) : StateT σ n α :=
  fun state => φ (x state)

/-- A map of monads commutes with the interpreter's loop (`rounds`), at any number of rounds. -/
theorem rounds_map {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
    (φ : ∀ {α : Type}, m α → n α)
    (φ_pure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
    (φ_bind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a => φ (f a))
    {σ : Type} (bound : Nat) {ι : Fin bound → Type}
    (body : (round : Fin bound) → σ → m (σ × ι round)) (initial : σ) :
    φ (rounds bound body initial) =
      rounds bound (fun round state => φ (body round state)) initial := by
  have φ_map : ∀ {α β : Type} (f : α → β) (x : m α), φ (f <$> x) = f <$> φ x := by
    intro α β f x
    rw [map_eq_bind_pure_comp, φ_bind, map_eq_bind_pure_comp]
    simp only [Function.comp, φ_pure]
    rfl
  have lifted := collectFrom_map (m := StateT σ m) (n := StateT σ n) (liftState φ)
    (fun a => by funext state; exact φ_pure _)
    (fun x f => by funext state; exact φ_bind _ _)
    (fun round => StateT.mk fun state => Prod.swap <$> body round state) bound
    (Array.mkEmpty bound) (Nat.le_refl _) (by simp) (fun index below => by simp at below)
  unfold rounds collect
  rw [φ_map]
  congr 1
  have := congrFun lifted initial
  simp only [liftState, StateT.run] at this ⊢
  rw [this]
  have key : (fun position => liftState (σ := σ) (fun {α} => φ)
      (StateT.mk fun state => Prod.swap <$> body position state) :
        (position : Fin bound) → StateT σ n (ι position)) =
      fun round => StateT.mk fun state => Prod.swap <$> φ (body round state) := by
    funext round
    funext state
    simp only [liftState, StateT.mk, φ_map]
  rw [key]

variable {I} {Message : Type}

/-- The hearing of a performed node, then the rest. -/
theorem hearingOfBy_perform {α : Type} (read : Reader I Message) (operation : Operation I)
    (rest : Val I.carrier → Process I α) :
    hearingOfBy I read ((encode I.carrier _ <$> perform operation) >>= rest) =
      hearingAtBy I read operation fun reply =>
        hearingOfBy I read (rest (encode I.carrier _ reply)) := by
  rw [map_eq_bind_pure_comp, bind_assoc]
  rfl

/-! ## The steps of the tie -/

/-- The node of an operation of no argument at a key and statics, where a step of a run
stands: the operation that the interpreter performs there (`Demonstrandum.evalOperation`), or
none where it ends there instead (a size out of scope, an operation that the vocabulary does not
admit). -/
def nodeAt (families : List (List Nat → GroundTy)) (naturals indices : List Nat)
    (key : OperationKey) (statics : StaticArgs) : Option (Operation I) :=
  match (do
      let sizes ← statics.naturals.mapM (sized naturals indices)
      Operation.ofValues I key sizes
        (statics.families.map (·.eval naturals families indices)) [] :
      Except Ending (Operation I)) with
  | .ok operation => some operation
  | .error _ => none

/-- **A heard or drawn value**: the hearing of an operation of no argument, and then the rest,
is the reading of its node (`Demonstrandum.hearingAtBy`), and then the hearing of the rest with
the value; a rejection where the node does not stand. It holds at every key: the reading of a
node that neither hears nor draws is a rejection. -/
theorem hearing_node {α : Type} (read : Reader I Message) (environment : Environment I)
    (naturals indices : List Nat) (values : List (Val I.carrier)) (key : OperationKey)
    (statics : StaticArgs) (rest : Val I.carrier → Process I α) :
    hearingOfBy I read
        (evalOperation I environment naturals indices values key statics [] >>= rest) =
      match nodeAt (I := I) environment.families naturals indices key statics with
      | some operation => hearingAtBy I read operation fun reply =>
        hearingOfBy I read (rest (encode I.carrier _ reply))
      | none => .reject := by
  unfold evalOperation nodeAt
  have same : ∀ (sizes : Except Ending (List Nat))
      (built : List Nat → List (Val I.carrier) → Except Ending (Operation I)),
      (do let given ← sizes; let found ← inScope (valuesAt values []); built given found) =
        (do let given ← sizes; built given []) := by
    intro sizes built
    cases sizes <;> rfl
  simp only [same]
  generalize (do
      let sizes ← statics.naturals.mapM (sized naturals indices)
      Operation.ofValues I key sizes
        (statics.families.map (·.eval naturals environment.families indices)) [] :
      Except Ending (Operation I)) = outcome
  cases outcome with
  | error which =>
    rw [exit_bind]
    cases which <;> rfl
  | ok operation =>
    rw [hearingOfBy_perform]

/-- **Statements in order**: the hearing of a statement and then the rest. -/
theorem hearing_sequence (read : Reader I Message) (environment : Environment I)
    (naturals indices : List Nat) (values : List (Val I.carrier)) (statement : Statement)
    (rest : List Statement) (result : Nat) :
    hearingOfBy I read
        (evalStatements I environment naturals (statement :: rest) result indices values) =
      (hearingOfBy I read
          (evalStatement I environment naturals statement indices values)).bind fun value =>
        hearingOfBy I read
          (evalStatements I environment naturals rest result indices (value :: values)) := by
  rw [evalStatements_cons, hearingOfBy_bind]

/-- The interpreter's branch selects as the fold selects. -/
theorem branchMeaning_selected (form : BranchForm) (subject : Option (Val I.carrier))
    (count : Nat) (values : List (Val I.carrier))
    (arm : Nat → List (Val I.carrier) → Process I (Val I.carrier)) :
    branchMeaning form subject count values arm =
      match selected form subject count values with
      | some (index, bound) => arm index bound
      | none => exit .fault := by
  cases form <;> cases subject <;>
    first | rfl | (rename_i value; cases value <;> first | rfl | (rename_i b; cases b <;> rfl))

/-- **A branch**: the hearing of the code's branch is the hearing of the arm that the fold
selects, and a rejection where the subject selects none. -/
theorem hearing_branch (read : Reader I Message) (form : BranchForm)
    (subject : Option (Val I.carrier)) (count : Nat) (values : List (Val I.carrier))
    (arm : Nat → List (Val I.carrier) → Process I (Val I.carrier)) :
    hearingOfBy I read (branchMeaning form subject count values arm) =
      match selected form subject count values with
      | some (index, bound) => hearingOfBy I read (arm index bound)
      | none => .reject := by
  rw [branchMeaning_selected]
  split <;> simp

/-- **A loop**: the hearing of the interpreter's rounds is the rounds of the hearings, at any
number of rounds. -/
theorem hearing_rounds (read : Reader I Message) {σ : Type} (count : Nat) {ι : Fin count → Type}
    (body : (round : Fin count) → σ → Process I (σ × ι round)) (initial : σ) :
    hearingOfBy I read (rounds count body initial) =
      rounds count (fun round state => hearingOfBy I read (body round state)) initial :=
  rounds_map (fun {_} => hearingOfBy I read) (fun _ => rfl)
    (fun x f => hearingOfBy_bind read x f) count body initial

/-- **A call**: the hearing of a call of the code is the hearing of what fills the slot, at the
call's naturals and values. -/
theorem hearing_call (read : Reader I Message) (environment : Environment I)
    (naturals indices : List Nat) (values : List (Val I.carrier)) (slot : Nat)
    (static : List Size) (arguments : List Nat) (callee : Meaning I) (sizes : List Nat)
    (found : List (Val I.carrier))
    (filled : environment.slots[slot]? = some callee)
    (sized : static.mapM (Demonstrandum.sized naturals indices) = .ok sizes)
    (given : valuesAt values arguments = some found) :
    hearingOfBy I read
        (callMeaning environment naturals indices values slot static arguments) =
      hearingOfBy I read (callee sizes found) := by
  unfold callMeaning
  simp only [filled, sized, given, inScope, bind, Except.bind, pure, Except.pure]


/-! ## The decision's steps -/

/-- **A read of the transcript**: the decision's code reads an entry of the transcript that it
holds as the fold reads it. -/
theorem decides_entry (environment : Environment I) (naturals indices : List Nat)
    (values : List (Val I.carrier)) (source entry : Nat) (transcript : Val I.carrier)
    (held : values[source]? = some transcript) :
    decidingOf I (orEnd (evalExpression I environment naturals indices values
        (.project source entry))) =
      decidingOf I (entryAt transcript entry) := by
  unfold entryAt
  change decidingOf I (orEnd (match values[source]? with
      | some (Val.tuple items) => inScope items[entry]?
      | _ => .error .fault)) = _
  rw [held]
  cases transcript <;> rfl

/-- **A told check**: the decision's call of a check and its branch on the outcome is the fold's
check: it goes on where the check holds, and fails otherwise. -/
theorem decides_check {α : Type} (outcome : Val I.carrier) (rest : Process I α)
    (environment : Environment I) (naturals indices : List Nat)
    (values : List (Val I.carrier)) :
    decidingOf I
        (branchMeaning .boolean (some outcome) 2 values (fun arm values =>
          evalArm I environment naturals
            [ending .reject Core.unit, .mk [.compute Core.unit (.tuple [])] 0] arm indices
            values) >>= fun _ => rest) =
      decidingOf I (checked outcome >>= fun _ => rest) := by
  rw [decidingOf_bind, decidingOf_bind]
  cases outcome with
  | bool holds =>
    cases holds
    · change decidingOf I (evalArm I environment naturals
          [ending .reject Core.unit, .mk [.compute Core.unit (.tuple [])] 0] 0 indices values) >>=
            _ = decidingOf I (exit .reject : Process I Unit) >>= _
      rw [evalArm_zero, ending, evalBody_mk, evalStatements_cons, evalStatement_exit,
        exit_bind, decidingOf_exit, decidingOf_exit]
      rfl
    · change decidingOf I (evalArm I environment naturals
          [ending .reject Core.unit, .mk [.compute Core.unit (.tuple [])] 0] 1 indices values) >>=
            _ = decidingOf I (pure () : Process I Unit) >>= _
      rw [evalArm_succ, evalArm_zero, evalBody_mk, evalStatements_cons, evalStatement_compute,
        decidingOf_bind]
      rfl
  | _ => simp [branchMeaning, checked]

/-- **Statements in order**, read as deciding. -/
theorem deciding_sequence (environment : Environment I) (naturals indices : List Nat)
    (values : List (Val I.carrier)) (statement : Statement) (rest : List Statement)
    (result : Nat) :
    decidingOf I
        (evalStatements I environment naturals (statement :: rest) result indices values) =
      decidingOf I (evalStatement I environment naturals statement indices values) >>=
        fun value => decidingOf I
          (evalStatements I environment naturals rest result indices (value :: values)) := by
  rw [evalStatements_cons, decidingOf_bind]

/-- **A loop**, read as deciding: the rounds of the decidings, at any number of rounds. -/
theorem deciding_rounds {σ : Type} (count : Nat) {ι : Fin count → Type}
    (body : (round : Fin count) → σ → Process I (σ × ι round)) (initial : σ) :
    decidingOf I (rounds count body initial) =
      rounds count (fun round state => decidingOf I (body round state)) initial :=
  rounds_map (fun {_} => decidingOf I) (fun _ => rfl)
    (fun x f => decidingOf_bind x f) count body initial

/-! ## The hearer -/

/-- Computations of the empty tuple in turn bind as many empty tuples. -/
theorem evalStatements_units (environment : Environment I) (naturals indices : List Nat)
    (rest : List Statement) (result : Nat) :
    (count : Nat) → (values : List (Val I.carrier)) →
    evalStatements I environment naturals
        (List.replicate count (.compute Core.unit (.tuple [])) ++ rest) result indices values =
      evalStatements I environment naturals rest result indices
        (List.replicate count (.tuple []) ++ values)
  | 0, _ => rfl
  | count + 1, values => by
    rw [List.replicate_succ, List.cons_append, evalStatements_cons, evalStatement_compute]
    change (pure (Val.tuple []) : Process I _) >>= _ = _
    rw [pure_bind, evalStatements_units environment naturals indices rest result count,
      List.replicate_succ', List.append_assoc]
    rfl

/-- The values at positions: the value at the first and the values at the others. -/
theorem valuesAt_cons {α : Type} (values : List α) (position : Nat) (rest : List Nat) :
    valuesAt values (position :: rest) =
      match values[position]?, valuesAt values rest with
      | some value, some others => some (value :: others)
      | _, _ => none := by
  rfl

/-- The values at positions that all hold one value are as many of that value. -/
theorem valuesAt_constant {α : Type} (values : List α) (item : α) :
    (positions : List Nat) → (∀ position ∈ positions, values[position]? = some item) →
    valuesAt values positions = some (List.replicate positions.length item)
  | [], _ => rfl
  | position :: rest, found => by
    have others := valuesAt_constant values item rest fun position within =>
      found position (List.mem_cons_of_mem _ within)
    rw [valuesAt_cons, found position List.mem_cons_self, others]
    rfl

/-- The sizes that are written as literals are their values. -/
theorem sized_literals (naturals indices : List Nat) : (values : List Nat) →
    (values.map Size.literal).mapM (sized naturals indices) = .ok values
  | [] => rfl
  | value :: rest => by
    rw [List.map_cons, List.mapM_cons, sized_literal, sized_literals naturals indices rest]
    rfl

/-- **The code of a hearer is a call of what fills its slot**, at the naturals and then the
positions of the roles, the claim and a unit for each witness; of what the call gives, the
first part. -/
theorem eval_hearerCode (environment : Environment I) (callee : Meaning I)
    (others : List (Meaning I)) (filled : environment.slots = callee :: others)
    (vocabulary : Vocabulary) (held : v.holds vocabulary = true) (roles count : Nat)
    (called : Signature) (claimType transcript : Ty) (sizes : List Nat)
    (fits : sizes.length = called.naturals - roles) (claim : Val I.carrier) :
    eval I environment (hearerCode vocabulary roles called count claimType transcript) sizes
        [claim] =
      callee (sizes ++ List.range roles) (claim :: List.replicate count (.tuple [])) >>=
        fun value => orEnd (match value with
          | .tuple items => inScope items[0]?
          | _ => .error .fault) := by
  have statics : ((List.range (called.naturals - roles)).map Size.parameter ++
      (List.range roles).map Size.literal).mapM (sized sizes []) =
        .ok (sizes ++ List.range roles) := by
    rw [List.mapM_append, ← fits, sized_parameters, sized_literals]
    rfl
  have arguments : valuesAt (List.replicate count (Val.tuple []) ++ [claim])
      (count :: List.range count) = some (claim :: List.replicate count (.tuple [])) := by
    have units := valuesAt_constant (List.replicate count (Val.tuple []) ++ [claim])
      (.tuple []) (List.range count) fun position within => by
        have below := List.mem_range.mp within
        rw [List.getElem?_append_left (by simpa using below)]
        simp [below]
    have last : (List.replicate count (Val.tuple []) ++ [claim])[count]? = some claim := by
      simp
    rw [valuesAt_cons, units, last, List.length_range]
  have unfolded : eval I environment
      (hearerCode vocabulary roles called count claimType transcript) sizes [claim] =
        evalStatements I environment sizes
          (List.replicate count (.compute Core.unit (.tuple [])) ++
            [.call called.result 0
              ((List.range (called.naturals - roles)).map Size.parameter ++
                (List.range roles).map Size.literal) (count :: List.range count),
              .compute transcript (.project 0 0)]) 0 [] [claim] := by
    have checks : (v.holds vocabulary && sizes.length == called.naturals - roles &&
        [claim].length == [claimType].length) = true := by
      simp [held, fits]
    change (if (v.holds vocabulary && sizes.length == called.naturals - roles &&
        [claim].length == [claimType].length) = true then _ else _) = _
    simp only [checks, ↓reduceIte]
    change evalBody I environment sizes
      (.mk ((List.range count).map (fun _ => .compute Core.unit (.tuple [])) ++ _) 0) [] _ = _
    rw [evalBody_mk, List.map_const', List.length_range]
    rfl
  rw [unfolded, evalStatements_units, evalStatements_cons, evalStatement_call]
  unfold callMeaning
  rw [filled, statics, arguments]
  change callee _ _ >>= _ = _
  refine congrArg _ (funext fun value => ?_)
  have projected : ∀ below : List (Val I.carrier),
      evalExpression I environment sizes [] (value :: below) (.project 0 0) =
        match value with
        | .tuple items => inScope items[0]?
        | _ => .error .fault := by
    intro below
    cases value <;> rfl
  rw [evalStatements_cons, evalStatement_compute, projected]
  have ends : ∀ (outcome : Except Ending (Val I.carrier)) (below : List (Val I.carrier)),
      (orEnd outcome >>= fun first =>
        evalStatements I environment sizes [] 0 [] (first :: below)) = orEnd outcome := by
    intro outcome below
    cases outcome with
    | error which => exact exit_bind which _
    | ok first => exact pure_bind _ _
  exact ends _ _

/-- **The hearer that the compiler gives is the hearing of the description.** At all the
naturals of the description and a claim, the hearer of a linked description, read as a hearing
at any reader of messages, is the hearing of the description: the hearer calls the live
program of the public verifiers at the positions of the roles, the claim and no witness, the
program means the run of their group (`Quod.Datum.ResolvedDescription.program_run`), and the
run ends with its transcript first. -/
theorem hearing_code {Message : Type} (read : Reader I Message) {root : ResolvedDescription}
    {hearer : Resolved} (found : root.hearer? v = some hearer) {sizes : List Nat}
    (sized : sizes.length = naturalsOf root) (claim : Val I.carrier) :
    hearingOfBy I read (meaning I hearer sizes [claim]) =
      publicHearing I read root sizes claim := by
  obtain ⟨_, live, program, built, checked⟩ := ResolvedDescription.hearer_spec found
  obtain ⟨full, projected, rfl⟩ := ResolvedDescription.roleProgram_spec.mp program
  have linked := Resolved.linked_of_checked full
    (ResolvedDescription.program_spec.mp projected).2
  have run := fun given values =>
    (congrFun (congrFun (meaning_restrict_of_linked (I := I) full linked) given) values).trans
      (ResolvedDescription.program_run (I := I) projected given values)
  obtain ⟨source, own, families, bindings, slots, packages, protocols⟩ := root
  have signature := (Resolved.restrict_signature full).trans
    (ResolvedDescription.program_signature projected)
  unfold hearerOver at built
  split at built
  · rename_i claimType witnesses transcript _ _ parameters _
    cases built
    have count : witnesses.length = source.signature.verifiers.length := by
      have lengths := congrArg List.length parameters
      rw [signature] at lengths
      simp only [Signature.atInstance, Request.signature, DescriptionSignature.program,
        ResolvedDescription.source, List.length_map, List.length_cons,
        RoleSet.inside_verifiers] at lengths
      omega
    have fits : sizes.length =
        full.restrict.signature.naturals - source.signature.roles.length := by
      rw [signature]
      simp only [Signature.atInstance, Request.signature, DescriptionSignature.program]
      simp only [naturalsOf] at sized
      omega
    have held : v.holds full.restrict.source.vocabulary = true := by
      simp only [Resolved.checked, Bool.and_eq_true] at checked
      exact checked.1.1.1.1
    rw [meaning_mk, publicHearing_eq]
    simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero,
      ResolvedDescription.source]
    simp only [ResolvedDescription.source] at run
    rw [eval_hearerCode _ (fun given values => meaning I full.restrict given values) []
      rfl _ held _ _ _ _ _ sizes fits claim]
    rw [run, count, List.map_const',
      ResolvedDescription.run_bind_congr _ _ _ _ _ (fun value => pure (wireOf value))
        fun _ _ _ => rfl]
    rw [hearingOfBy_bind, Hearing.map_eq_bind]
    rfl
  · cases built

/-! ## Owed -/

set_option warn.sorry false in
/-- At all the naturals of a description, the decision that projection gives and the decision
fold are one decision: read as deciding, on every claim and every transcript, each asks what the
other asks, fails where the other fails, and gives the output that the other gives.

HOLE(source.decision): an induction over the view of no role relating the scope of the
decision's code (`Quod.Datum.CodeScope`) to the values of the fold, with the steps above: a
read at `decides_entry`, a told check at `decides_check`, statements at `deciding_sequence`, a
loop at `deciding_rounds` with the round's transcript as the last item, and a call through
the slot of the linked child's decision. -/
theorem decision_code_counted {root : ResolvedDescription} {decision : Resolved}
    (projected : root.program? v .decide = some decision) {sizes : List Nat}
    (sized : sizes.length = naturalsOf root) (claim transcript : Val I.carrier) :
    decidingOf I (meaning I decision sizes [claim, transcript]) =
      decidingOf I (linkedDecision I root sizes claim transcript) := by
  sorry

/-- **At other than the naturals of a description, neither the decision's code nor the fold
decides**: each ends with a fault. -/
theorem decision_code_miscounted {root : ResolvedDescription} {decision : Resolved}
    (projected : root.program? v .decide = some decision) {sizes : List Nat}
    (wrong : sizes.length ≠ naturalsOf root) (claim transcript : Val I.carrier) :
    meaning I decision sizes [claim, transcript] = exit .fault ∧
      linkedDecision I root sizes claim transcript = exit .fault := by
  refine ⟨meaning_miscounted I _ decision ?_,
    linkedDecision_miscounted root claim transcript wrong⟩
  obtain ⟨source, own, families, bindings, slots, packages, protocols⟩ := root
  rw [ResolvedDescription.program_signature projected]
  exact wrong

/-- **The decision that projection gives and the decision fold are one decision**, at every
list of naturals: at the naturals of the description by the induction that is owed, and at
another count because both end with a fault. -/
theorem decision_code {root : ResolvedDescription} {decision : Resolved}
    (projected : root.program? v .decide = some decision) {sizes : List Nat}
    (claim transcript : Val I.carrier) :
    decidingOf I (meaning I decision sizes [claim, transcript]) =
      decidingOf I (linkedDecision I root sizes claim transcript) := by
  by_cases sized : sizes.length = naturalsOf root
  · exact decision_code_counted projected sized claim transcript
  · obtain ⟨code, fold⟩ := decision_code_miscounted (I := I) projected sized claim transcript
    rw [code, fold]

end

end Demonstrandum.Source
