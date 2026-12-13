module

public import Demonstrandum.Statement.World
import Demonstrandum.Semantics.Kind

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
  have reply := (operation.val.query_shape query).1
  apply returns_of_step operation sent sent (I.read (operation.val.label key) payload
    ⟨index, operation.val.admitted_query query⟩) reply
  rw [Sent.step, query]
  dsimp only
  rw [operation.val.query_of_arguments query name index encoded, Option.bind_some,
    Sent.answer_at sent held]
  rfl

end

end Demonstrandum
