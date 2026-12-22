module

public import Demonstrandum.Source.Follows.Steps
import Demonstrandum.Bridge.Line.HeardValues
import Demonstrandum.Bridge.Line.LineReader

/-!
# What a step that hears keeps, at the payloads heard

Where the table of payloads is what is kept (`payloadsHeard`), a step that hears a handle ends
with the handle whose name is the position of the message in the table, and with the message
after the others there (`handle_heard`), at a reader that hears handles (`HearsHandles`). A step
that hears a plain value, at a reader that hears plain values (`HearsPlain`), and a step that
draws a coin leave the table as it was (`plain_heard`, `coin_drawn`). So a query of the handle
there, and at every later frame, has the answer of that message (`Handles.Holds.answers`,
`Handles.Holds.append`).
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v} {Plain : Type}
  {Salt Payload : OracleLabel → Type}

/-- The type of a handle of a label. -/
abbrev handleOf (label : OracleLabel) : GroundTy :=
  .handle label.kind label.naturals label.types

/-- **A reader hears handles** where what it reads as a handle of a label is an oracle message
of that label, by its name. -/
def HearsHandles (read : Reader I (Heard Plain OracleLabel (Name OracleLabel))) : Prop :=
  ∀ (label : OracleLabel) heard (value : El I.carrier (handleOf label)),
    read (handleOf label) heard = some value →
      heard = .oracle label (show Handle _ _ _ from value).name

/-- **A reader hears plain values** where what it reads at a type that is no handle's is a plain
message. -/
def HearsPlain (read : Reader I (Heard Plain OracleLabel (Name OracleLabel))) : Prop :=
  ∀ (type : GroundTy) heard (value : El I.carrier type), (∀ label, type ≠ handleOf label) →
    read type heard = some value → ∃ chunk, heard = .plain chunk

/-- A table holds a payload of a label at a name. -/
def Handles.Holds (table : Handles OracleLabel (Salted Salt Payload)) (label : OracleLabel)
    (name : Nat) (payload : Payload label) : Prop :=
  ∃ salt, table[name]? = some ⟨label, salt, payload⟩

/-- What a table holds it holds with more after it. -/
theorem Handles.Holds.append {table : Handles OracleLabel (Salted Salt Payload)}
    {label : OracleLabel} {name : Nat} {payload : Payload label}
    (holds : Handles.Holds table label name payload)
    (more : Handles OracleLabel (Salted Salt Payload)) :
    Handles.Holds (table ++ more) label name payload := by
  obtain ⟨salt, found⟩ := holds
  exact ⟨salt, (List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1).trans found⟩

/-- A table holds one payload of a label at a name. -/
theorem Handles.Holds.unique {table : Handles OracleLabel (Salted Salt Payload)}
    {label : OracleLabel} {name : Nat} {payload other : Payload label}
    (first : Handles.Holds table label name payload)
    (second : Handles.Holds table label name other) : payload = other := by
  obtain ⟨salt, found⟩ := first
  obtain ⟨salt', found'⟩ := second
  rw [found] at found'
  cases found'
  rfl

/-- A message heard is held at its position. -/
theorem Handles.holds_last (table : Handles OracleLabel (Salted Salt Payload))
    (label : OracleLabel) (salt : Salt label) (payload : Payload label) :
    Handles.Holds (table ++ [⟨label, salt, payload⟩]) label table.length payload :=
  ⟨salt, by simp⟩

/-- **A query of a payload held has its answer.** -/
theorem Handles.Holds.answers {table : Handles OracleLabel (Salted Salt Payload)}
    {label : OracleLabel} {name : Nat} {payload : Payload label}
    (holds : Handles.Holds table label name payload)
    (read : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)
    (position : QueryPosition I label) :
    (payloadsHeard Plain Salt read).answers table ⟨label, name, position⟩ =
      some (read label payload position) := by
  obtain ⟨salt, found⟩ := holds
  simp only [payloadsHeard, tableAnswers, found, dite_true]

/-- **What a handle heard keeps**: at every end the value is the handle named by the position of
its message in the table, and the table is the one before with the message after it. -/
theorem handle_heard {read : Reader I (Heard Plain OracleLabel (Name OracleLabel))}
    (handles : HearsHandles read)
    (payloads : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)
    (label : OracleLabel) (operation : Operation I) (replies : operation.reply = handleOf label)
    (hears : Core.hearsValue operation.declaration.key = true)
    (table : Handles OracleLabel (Salted Salt Payload)) :
    Hearing.InStep (fun heard other => heard = other ∧ ∃ salt payload,
        heard = (.handle label.kind label.naturals label.types table.length,
          table ++ [⟨label, salt, payload⟩]))
      ((payloadsHeard Plain Salt payloads).hearing table (nodeHearing read operation))
      ((payloadsHeard Plain Salt payloads).hearing table (nodeHearing read operation)) := by
  unfold nodeHearing
  rw [hearingAtBy_hears read operation _ hears]
  refine .hear fun message => ?_
  have named : ∀ type, type = handleOf label → ∀ value : El I.carrier type,
      read type (message.named table.length) = some value →
      message.named table.length = (.oracle label (show Nat from
        match encode I.carrier type value with
        | .handle _ _ _ name => name
        | _ => 0)) ∧ ∃ name, encode I.carrier type value =
          .handle label.kind label.naturals label.types name := by
    rintro _ rfl value found
    exact ⟨handles label _ value found, _, rfl⟩
  cases found : read operation.reply (message.named table.length) with
  | none =>
    simp only [payloadsHeard, found]
    exact .reject
  | some value =>
    obtain ⟨heard, name, encoded⟩ := named _ replies value found
    rw [encoded] at heard
    simp only [payloadsHeard, found, encoded]
    cases message with
    | plain chunk => cases heard
    | oracle other handle =>
      simp only [Heard.named, Heard.oracle.injEq] at heard
      obtain ⟨rfl, position⟩ := heard
      refine .done ⟨rfl, handle.1, handle.2, ?_⟩
      rw [← eq_of_heq position]
      rfl

/-- **What a plain value heard keeps**: at every end the value is one of the node's type, and the
table is what it was. -/
theorem plain_heard {read : Reader I (Heard Plain OracleLabel (Name OracleLabel))}
    (plain : HearsPlain read)
    (payloads : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)
    (operation : Operation I) (other : ∀ label, operation.reply ≠ handleOf label)
    (hears : Core.hearsValue operation.declaration.key = true)
    (table : Handles OracleLabel (Salted Salt Payload)) :
    Hearing.InStep (fun heard other => heard = other ∧ ∃ value,
        heard = (encode I.carrier operation.reply value, table))
      ((payloadsHeard Plain Salt payloads).hearing table (nodeHearing read operation))
      ((payloadsHeard Plain Salt payloads).hearing table (nodeHearing read operation)) := by
  unfold nodeHearing
  rw [hearingAtBy_hears read operation _ hears]
  refine .hear fun message => ?_
  cases found : read operation.reply (message.named table.length) with
  | none =>
    simp only [payloadsHeard, found]
    exact .reject
  | some value =>
    obtain ⟨chunk, said⟩ := plain _ _ value other found
    simp only [payloadsHeard, found]
    cases message with
    | plain chunk => exact .done ⟨rfl, value, by simp [Heard.handles]⟩
    | oracle label handle => cases said

/-- **What a coin drawn keeps**: at every end the value is one of the coin's type, and what is
kept is what was. -/
theorem coin_drawn {Inner Message Kept : Type} (read : Reader I Inner)
    (keeping : Keeping I Inner Message Kept) (operation : Operation I)
    (draws : operation.declaration.key = Core.coin.key) (kept : Kept) :
    Hearing.InStep (fun heard other => heard = other ∧ ∃ value,
        heard = (encode I.carrier operation.reply value, kept))
      (keeping.hearing kept (nodeHearing read operation))
      (keeping.hearing kept (nodeHearing read operation)) := by
  unfold nodeHearing
  obtain ⟨coin, drawn⟩ := hearingAtBy_coin read operation
    (fun reply => .done (encode I.carrier _ reply)) draws
  rw [drawn]
  exact .coin _ fun value => .done ⟨rfl, value, rfl⟩

/-- What every end satisfies, a reached end does. -/
theorem _root_.Demonstrandum.Hearing.InStep.ended {Message CoinType Transcript : Type}
    {Coin : CoinType → Type}
    [DecidableEq CoinType] {holds : Transcript → Prop}
    {hearing : Hearing Message CoinType Coin Transcript}
    (ends : Hearing.InStep (fun heard other => heard = other ∧ holds heard) hearing hearing)
    {path : Path Message CoinType Coin} {transcript : Transcript}
    (reached : hearing.advance path = some (.done transcript)) : holds transcript := by
  obtain ⟨_, _, rfl, found⟩ := ends.endAt path reached
  exact found

/-- What the ends of a hearing satisfy in step with another, a reached end satisfies. -/
theorem _root_.Demonstrandum.Hearing.InStep.endsWith {Message CoinType Transcript Later : Type}
    {Coin : CoinType → Type} [DecidableEq CoinType] {holds : Transcript → Prop}
    {hearing : Hearing Message CoinType Coin Transcript}
    {other : Hearing Message CoinType Coin Later}
    (ends : Hearing.InStep (fun heard _ => holds heard) hearing other)
    {path : Path Message CoinType Coin} {transcript : Transcript}
    (reached : hearing.advance path = some (.done transcript)) : holds transcript := by
  obtain ⟨_, _, found⟩ := ends.swap.endAt path reached
  exact found

/-- A Boolean checked judges that it is true. -/
theorem checked_judges (known : Known I) (outcome : Bool) :
    Judges (judgedBy I known (checked (.bool outcome))) (outcome = true) () := by
  cases outcome with
  | true => exact ⟨fun _ => judgedBy_pure _, fun fails => absurd rfl fails⟩
  | false => exact ⟨fun holds => (by cases holds), fun _ => judgedBy_exit _⟩

end

end Demonstrandum.Source
