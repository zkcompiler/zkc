module

public import Demonstrandum.Bridge.World.Worlds
public import Demonstrandum.Semantics.Kind

/-!
# One send and one query in the message store

Every admitted send records a payload of the label of its handle. A query whose name
belongs to a stored payload of the same label returns exactly the read of the kind. The
store need not choose an arbitrary value in either case. The premise about the name is
essential for a hand-written process. Establishing it throughout a run requires a separate
invariant about where its handles came from.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-- A name of the right label reads through the actual stored message. -/
theorem Sent.answer_at (sent : List (Sent I)) {name : Nat} {label : OracleLabel}
    {payload : PayloadOf I label} (held : sent[name]? = some ⟨label, payload⟩)
    (index : QueryPosition I label) :
    Sent.answer I sent ⟨label, name, index⟩ =
      some (encode I.carrier _ (I.read label payload index)) := by
  simp [Sent.answer, held]

/-- The answer of the reader at the reply type expected by the continuation. -/
def Operation.storedReply (op : Operation I) {request : OracleQuery I}
    (asked : op.query? = some request) (payload : PayloadOf I request.1) :
    El I.carrier op.reply :=
  cast (congrArg (El I.carrier) (op.reply_of_query asked).symm)
    (I.read request.1 payload request.2.2)

theorem Operation.encode_storedReply (op : Operation I) {request : OracleQuery I}
    (asked : op.query? = some request) (payload : PayloadOf I request.1) :
    encode I.carrier _ (op.storedReply asked payload) =
      encode I.carrier _ (I.read request.1 payload request.2.2) := by
  suffices ∀ type (same : type = request.1.answer vocabulary),
      encode I.carrier type (cast (congrArg (El I.carrier) same.symm)
        (I.read request.1 payload request.2.2)) =
        encode I.carrier _ (I.read request.1 payload request.2.2) from
    this _ (op.reply_of_query asked)
  rintro _ rfl
  rfl

/-- A send appends exactly one message and replies with its original label
and its position at the end of the prefix. -/
theorem Execution.step_send {op : Operation I} {key : Key}
    (sends : op.declaration.key = .ofKind key .send) (sent : List (Sent I))
    (payload : PayloadOf I (op.label key))
    (args : encodeAll I.carrier _ op.arguments = [encode I.carrier _ payload]) :
    ∃ value : El I.carrier op.reply,
      encode I.carrier _ value = .handle key op.naturals op.types sent.length ∧
      Execution.step op sent = some (value, sent ++ [⟨op.label key, payload⟩]) := by
  have eqTy := (op.send_shape sends).1
  have stepEq : Sent.step I sent op = some (.handle key op.naturals op.types sent.length,
      sent ++ [⟨op.label key, payload⟩]) := by
    rw [Sent.step, sends, args]
    simp only [Sent.add, decode_encode]
    rfl
  let val : Handle key op.naturals op.types := ⟨sent.length⟩
  have equation {ty : GroundTy} (x : El I.carrier ty) (eq : op.reply = ty) :
      ∃ y : El I.carrier op.reply, encode I.carrier _ y = encode I.carrier _ x := by
    subst ty
    exact ⟨x, rfl⟩
  obtain ⟨y, h⟩ := equation (ty := .handle key op.naturals op.types) val eqTy
  refine ⟨y, h, ?_⟩
  change encode I.carrier _ y = .handle key op.naturals op.types sent.length at h
  simp [Execution.step, stepEq, ← h]

namespace Execution

variable {op : Operation I} {request : OracleQuery I} {sent : List (Sent I)}
  {keys : List OperationKey} {α : Type}

/-- Looking up a typed position leaves the table unchanged. -/
theorem step_read (asked : op.query? = some request) {payload : PayloadOf I request.1}
    (held : sent[request.2.1]? = some ⟨request.1, payload⟩) :
    step op sent = some (op.storedReply asked payload, sent) := by
  obtain ⟨_, key⟩ := op.key_of_query asked
  simp only [step, Sent.step, key, asked, Option.bind_some, Sent.answer_at sent held]
  rw [← op.encode_storedReply asked payload]
  simp

variable (services : World I keys)

/-- Only a successful transition gives control to the continuation. -/
theorem run_table_bind (inside : within (storeKeys vocabulary) op = true)
    (rest : El I.carrier op.reply → Process I α) (state : State services) :
    (run services (perform op >>= rest)).run state =
      match step op state.sent with
      | none => pure (.error .fault, state)
      | some (answer, after) => (run services (rest answer)).run ⟨after, state.services⟩ := by
  rw [run_perform_bind]
  simp only [handle, inside, ite_true, ExceptT.run_mk, StateT.run_mk, pure_bind]
  cases step op state.sent <;> rfl

end Execution

end

end Demonstrandum
