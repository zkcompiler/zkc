module

public import Demonstrandum.Statement.World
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

/-- The value and next state returned by the handler, observed at the universal encoding.
An equality of computations here also rules out any extra random draw. -/
def World.StoreReturns (operation : { op : Operation I // within (storeKeys vocabulary) op = true })
    (sent : List (Sent I)) (reply : Val I.carrier) (after : List (Sent I)) : Prop :=
  ∃ value : El I.carrier operation.val.reply, encode I.carrier _ value = reply ∧
    ((World.store I).handler operation).run sent = pure (value, after)

variable (operation : { op : Operation I // within (storeKeys vocabulary) op = true })

private theorem returns_of_step (sent after : List (Sent I)) {type : GroundTy}
    (value : El I.carrier type) (same : operation.val.reply = type)
    (step : Sent.step I sent operation.val = some (encode I.carrier _ value, after)) :
    World.StoreReturns operation sent (encode I.carrier _ value) after := by
  subst type
  refine ⟨value, rfl, ?_⟩
  simp [World.store, step]
  rfl

/-- Every send appends the payload it actually carries and returns the new position as
a handle. No premise about the earlier messages is needed. -/
theorem World.store_send (sent : List (Sent I)) {key : Key}
    (send : operation.val.declaration.key = .ofKind key .send) :
    ∀ payload : PayloadOf I (operation.val.label key),
      encodeAll I.carrier _ operation.val.arguments = [encode I.carrier _ payload] →
      World.StoreReturns operation sent
        (.handle key operation.val.naturals operation.val.types sent.length)
        (sent ++ [⟨operation.val.label key, payload⟩]) := by
  intro payload encoded
  have reply := (operation.val.send_shape send).1
  let handle : Handle key operation.val.naturals operation.val.types := ⟨sent.length⟩
  apply returns_of_step operation sent _ (type := .handle key operation.val.naturals
    operation.val.types) handle reply
  rw [Sent.step, send, encoded]
  simp only [Sent.add, decode_encode]
  rfl

/-- A query can be routed to the store. -/
theorem Operation.within_store {op : Operation I} {request : OracleQuery I}
    (asked : op.query? = some request) : within (storeKeys vocabulary) op = true := by
  obtain ⟨key, query⟩ := op.key_of_query asked
  obtain ⟨kind, found, _⟩ := op.declared_kind query
  have same : kind.key = key := by simpa using List.find?_some found
  rw [within, query, List.contains_iff_mem]
  exact List.mem_flatMap.mpr ⟨kind, List.mem_of_find?_eq_some found, by simp [same]⟩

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

/-- At a request for a stored message, the actual handler gives the typed answer and
leaves the message list unchanged. -/
theorem World.store_read {op : Operation I} {request : OracleQuery I}
    (asked : op.query? = some request) {sent : List (Sent I)}
    {payload : PayloadOf I request.1}
    (held : sent[request.2.1]? = some ⟨request.1, payload⟩) :
    ((World.store I).handler ⟨op, Operation.within_store asked⟩).run sent =
      pure (op.storedReply asked payload, sent) := by
  obtain ⟨_, query⟩ := op.key_of_query asked
  have step : Sent.step I sent op =
      some (encode I.carrier _ (op.storedReply asked payload), sent) := by
    rw [op.encode_storedReply asked, Sent.step, query]
    dsimp only
    rw [asked, Option.bind_some, Sent.answer_at sent held]
    rfl
  simp [World.store, step]
  rfl

/-- The handler answers an admitted query by the label's reader whenever the name
designates a message of that label. No other message is consumed or changed. -/
theorem World.store_query {key : Key}
    (query : operation.val.declaration.key = .ofKind key .query) :
    ∀ (name : Nat) (index : PositionOf I (operation.val.label key)),
      encodeAll I.carrier _ operation.val.arguments =
        [.handle key operation.val.naturals operation.val.types name, encode I.carrier _ index] →
      ∀ (sent : List (Sent I)) (payload : PayloadOf I (operation.val.label key)),
        sent[name]? = some ⟨operation.val.label key, payload⟩ →
        World.StoreReturns operation sent
          (encode I.carrier _ (I.read (operation.val.label key) payload
            ⟨index, operation.val.admitted_query query⟩)) sent := by
  intro name index encoded sent payload held
  have asked := operation.val.query_of_arguments query name index encoded
  exact ⟨_, operation.val.encode_storedReply asked payload, World.store_read asked held⟩

end

end Demonstrandum
