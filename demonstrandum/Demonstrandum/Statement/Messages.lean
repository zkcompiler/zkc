module

public import Demonstrandum.Semantics.Spec.Kind

/-!
# The ordered table of oracle messages

A handle records a position and the complete label. Only a matching pair identifies
the typed payload to which the declared reader may be applied. A failed lookup
has no reply. The code runner gives it an exit.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {vocabulary : Vocabulary}

/-- The operations that the store answers: the send and the query of each kind. The receipt
of a kind is no node of a run of all the roles: the side that hears gets the reply of the
send. -/
def storeKeys (vocabulary : Vocabulary) : List OperationKey :=
  vocabulary.kinds.flatMap fun kind => [.ofKind kind.key .send, .ofKind kind.key .query]

/-- A message that was sent: its label and its payload. -/
abbrev Sent (I : Interpretation vocabulary) : Type := (label : OracleLabel) × PayloadOf I label

/-- What a send adds to the messages sent, and the handle value that it replies: the name is
the place of the message. None where the payload does not read at the label. -/
def Sent.add (I : Interpretation vocabulary) (sent : List (Sent I)) (label : OracleLabel)
    (payload : Val I.carrier) : Option (Val I.carrier × List (Sent I)) :=
  (decode I.carrier (label.payload vocabulary) payload).map fun typed =>
    (.handle label.kind label.naturals label.types sent.length, sent ++ [⟨label, typed⟩])

/-- The answer at a name of this label, leaving the messages intact. -/
def Sent.answer (I : Interpretation vocabulary) (sent : List (Sent I)) (query : OracleQuery I) :
    Option (Val I.carrier) :=
  let ⟨label, name, index⟩ := query
  match sent[name]? with
  | some ⟨held, payload⟩ =>
    if same : held = label then
      some (encode I.carrier _ (I.read label (same ▸ payload) index))
    else none
  | none => none

/-- A send records a message. The store and a verifier's decision extract the same
typed query from every query node. An absent name or a name of another label has no
answer in the store. -/
def Sent.step (I : Interpretation vocabulary) (sent : List (Sent I)) (operation : Operation I) :
    Option (Val I.carrier × List (Sent I)) :=
  match operation.declaration.key with
  | .ofKind kind .send =>
    match encodeAll I.carrier _ operation.arguments with
    | [payload] => Sent.add I sent (operation.label kind) payload
    | _ => none
  | _ => (operation.query?.bind (Sent.answer I sent)).map (·, sent)

end

end Demonstrandum
