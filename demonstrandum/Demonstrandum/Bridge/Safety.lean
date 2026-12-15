module

public import Demonstrandum.Bridge.Positions
public import Demonstrandum.Statement.Games
import Demonstrandum.Semantics.Checked.Law
import Demonstrandum.Semantics.Checked.SafeLaws

/-!
# Checked execution cannot fault in a covering world

Quantify over every predicate containing the current entries. Membership in
the actual table justifies a read. On a send, each predicate containing the
enlarged table covers both the old entries and the new handle. Ordinary
operations cannot introduce handles, regardless of their implementation. Code
in hand may hold a package that makes handles of its kind from names, so the
laws below take, beside the check, that no body in its reach makes one.

In the support of execution from any state, every returned value still
reads at its declared type. Rejection and intentional termination remain
possible. This lets another entry take the first one's result as input.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp Provenance

@[expose] public section

namespace Execution

variable {v : Vocabulary} {I : Interpretation v} {keys : List OperationKey}
  {s : List (Sent I)} {op : Operation I} {α : Type} {p : Process I α}

abbrev CoversTable (s : List (Sent I)) (P : OracleLabel → Nat → Prop) :=
  ∀ l n, Located s l n → P l n

def Origin (s : List (Sent I)) (p : Process I α) : Prop :=
  ∀ P, CoversTable s P → Complies P (fun _ => True) p

theorem earlier {later : List (Sent I)} {P : OracleLabel → Nat → Prop}
    (cover : CoversTable (s ++ later) P) : CoversTable s P := by
  rintro l n ⟨payload, held⟩
  exact cover _ _ ⟨payload, by
    rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp held).choose]⟩

/-- Checked code in hand that makes no handle, run at values that hold no handle, holds only
the handles that the table issued. -/
theorem origin_of_checked (I : Interpretation v) (s : List (Sent I)) (stmt : Bool) (r : Resolved)
    (ok : r.checked v stmt = true) (makesNone : r.makesNoHandle = true) (sizes : List Nat)
    (args : List (Val I.carrier)) (plainArgs : Val.anyHoldsHandle args = false) :
    Origin s (meaning I r sizes args) := by
  intro P _
  exact (Provenance.of_checked I stmt r ok makesNone sizes args
    (plainList P args plainArgs)).mono (fun _ _ => trivial)

theorem access (allowed : ∀ k ∈ keys, InterfaceBound.queries.admits k = true)
    (only : Effects.Only keys p) (origin : Origin s p) : ReadsFrom s p :=
  (permits allowed only (origin (Located s) fun _ _ h => h)).reads (fun _ _ h => h)

private theorem advance {rest : El I.carrier op.reply → Process I α}
    (can : within (storeKeys v) op = true)
    (origin : Origin s (perform op >>= rest)) :
    ∃ answer after, step op s = some (answer, after) ∧ Origin after (rest answer) := by
  obtain ⟨kind, _, key⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp can)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at key
  rcases key with send | query
  · obtain ⟨payload, encoded⟩ := (op.send_shape send).2
    obtain ⟨ans, written, result⟩ := step_send send s payload encoded
    refine ⟨ans, _, result, ?_⟩
    intro P cover
    apply (origin P (earlier cover)).2 ans
    rw [written]
    exact cover (op.label kind.key) s.length ⟨payload, by simp⟩
  · obtain ⟨request, asked, payload, held⟩ :=
      uses (op := op) (origin (Located s) (fun _ _ h => h)).1 query
    refine ⟨_, _, step_read asked held, ?_⟩
    exact fun P cover => (origin P cover).2 _ (data P (queryData op query) _)

private theorem extend {rest : El I.carrier op.reply → Process I α}
    (origin : Origin s (perform op >>= rest)) (plain : op.reply.isData = true)
    (answer : El I.carrier op.reply) : Origin s (rest answer) :=
  fun P cover => (origin P cover).2 answer (data P plain answer)

def Routed (keys : List OperationKey) (op : Operation I) : Prop :=
  within (storeKeys v) op = true ∨ within keys op = true ∧ op.reply.isData = true

variable (base : World I keys) {ok : α → Prop}

/-- A successful return satisfies the postcondition. A rejection or
intentional stop is allowed. The fault case is excluded. -/
def ValidResult (good : α → Prop) : Except Ending α → Prop
  | .ok value => good value
  | .error e => e ≠ .fault

theorem validResult_of_run (st : State base) (safe : Safe I (Routed keys) ok p)
    (origin : Origin st.sent p) {result : Except Ending α} {out : State base}
    (hit : (result, out) ∈ support ((run base p).run st)) : ValidResult ok result := by
  induction p using OracleComp.inductionOn generalizing st with
  | pure x =>
    change _ ∈ support (pure (.ok x, st) : ProbComp (Except Ending α × State base)) at hit
    simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hit
    rw [hit.1]
    exact safe
  | query_bind q k ih =>
    cases q with
    | inr e =>
      change e ≠ .fault at safe
      have done := run_exit_bind base e k st
      simp only [OracleSpec.query_def] at done hit
      simp only [done, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hit
      rw [hit.1]
      exact safe
    | inl op =>
      change Origin st.sent (perform op >>= k) at origin
      change _ ∈ support ((run base (perform op >>= k)).run st) at hit
      by_cases stored : within (storeKeys v) op = true
      · obtain ⟨ans, after, answered, holds⟩ := advance stored origin
        erw [run_table_bind base stored k st, answered] at hit
        exact ih ans ⟨after, st.services⟩ (safe.2 ans) holds hit
      · obtain ⟨inside, data⟩ := safe.1.resolve_left stored
        erw [run_service_bind base op (Bool.eq_false_iff.mpr stored) inside, StateT.run_bind] at hit
        cases st with
        | mk sent state =>
          erw [withTable_handler, bind_map_left] at hit
          rw [mem_support_bind_iff] at hit
          obtain ⟨⟨ans, next⟩, _, rest⟩ := hit
          exact ih ans ⟨sent, next⟩ (safe.2 ans) (extend origin data ans) rest

def onlyData (d : OperationDecl) : Bool :=
  d.reply.isData fun position => (d.statics.types[position]?.map (·.isData)).getD false

theorem listed (op : Operation I) (h : ordinary op.declaration.key = true) :
    onlyData op.declaration = true := by
  have admission := op.admitted
  simp only [admits, Bool.and_eq_true, beq_iff_eq] at admission
  have found := admission.1.1.1
  cases key : op.declaration.key with
  | ofKind => rw [key] at h; contradiction
  | declared k =>
    rw [key, Vocabulary.operationInScope?] at found
    cases first : Core.vocabulary.operation? (.declared k) with
    | some d =>
      rw [first, Option.some_or, Option.some.injEq] at found
      subst d
      rw [Vocabulary.operation?] at first
      exact List.all_eq_true.mp (show Core.vocabulary.operations.all onlyData = true from rfl)
        _ (List.mem_of_find?_eq_some first)
    | none =>
      rw [first, Option.none_or] at found
      rw [Vocabulary.operation?] at found
      have valid := holds_of_firstRefused _ I.checked
        (v.operations.all onlyData, .type "operation") (by simp [Vocabulary.formRules]; exact Or.inl rfl)
      exact List.all_eq_true.mp valid _ (List.mem_of_find?_eq_some found)

theorem ordinaryReply (op : Operation I) (h : ordinary op.declaration.key = true) :
    op.reply.isData = true :=
  replyData op (listed op h)

theorem validResult_of_check (st : State base) (stmt : Bool) (r : Resolved)
    (accepted : r.checked v stmt = true) (makesNone : r.makesNoHandle = true)
    (sizes : List Nat) (args : List (Val I.carrier))
    (arity : sizes.length = r.signature.naturals)
    (types : ReadsAll I (groundAll sizes [] [] r.signature.parameters) args)
    (plainArgs : Val.anyHoldsHandle args = false)
    (domain : covers v keys r = true) {out : State base} {result : Except Ending (Val I.carrier)}
    (hit : (result, out) ∈ support ((run base (meaning I r sizes args)).run st)) :
    ValidResult (Reads I (r.signature.result.eval sizes [] [])) result := by
  have valid := meaning_safe I stmt r accepted sizes args arity types
  refine validResult_of_run (ok := Reads I (r.signature.result.eval sizes [] [])) base st
    (safe_mono I valid ?_ (fun _ h => h))
    (origin_of_checked I st.sent stmt r accepted makesNone sizes args plainArgs) hit
  intro op inside
  obtain ⟨all, full⟩ := Bool.and_eq_true_iff.mp domain
  have route := List.all_eq_true.mp full _ inside
  rw [List.contains_append, Bool.or_eq_true] at route
  exact route.imp_right fun ok => ⟨ok, ordinaryReply op
    (List.all_eq_true.mp all _ (List.contains_iff_mem.mp ok))⟩

end Execution

/-- Apply the support theorem to the runner shared by the games: checked code in hand that
makes no handle, run at values that read at its parameters and hold no handle, does not fault. -/
theorem Model.runs_no_fault {v : Vocabulary} (model : Model v) (st : model.world.State)
    (stmt : Bool) (r : Resolved) (accepted : r.checked v stmt = true)
    (makesNone : r.makesNoHandle = true) (sizes : List Nat)
    (args : List (Val model.interpretation.carrier))
    (arity : sizes.length = r.signature.naturals)
    (types : ReadsAll model.interpretation (parametersAt r sizes) args)
    (plainArgs : Val.anyHoldsHandle args = false)
    (domain : Execution.covers v model.serviceKeys r = true) (out : model.world.State) :
    (.error .fault, out) ∉ support ((model.runs r sizes args).run st) :=
  fun hit => Execution.validResult_of_check model.services st stmt r accepted makesNone sizes
    args arity types plainArgs domain hit rfl

end

end Demonstrandum
