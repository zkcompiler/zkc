module

public import Quod.Description.Description
public import Demonstrandum.Theory.Oracle
public import Demonstrandum.Theory.Oracle.Served
public import Demonstrandum.Statement.Messages
public import Demonstrandum.Statement.Sampling
public import Demonstrandum.Semantics.Spec.Eval
public import Demonstrandum.Semantics.Signature
public import Demonstrandum.Semantics.Steps
import Demonstrandum.Semantics.Kind

/-!
# The hearing process of a verifier's program

The theory speaks of a hearing process and reads no value. A protocol enters it by one
function: the hearer of a description, a process, is read as a hearing process. Where the
program hears what a role outside says, a message is heard and read at the type of the
program's own node, and a message that does not read there is a rejection, as in a run. How a
node reads is a parameter (`Reader`): over universal values a node reads by `decode`, and over
chunks of bytes by the exact read of a format, so the program that an author reasons about and
the program that deployed code runs have one hearing at two readers. Where it draws a coin and
says it, a coin of the node's type is said.

The reading is strict. The hearing ends with the program's result, and every end of the
program with no result is a rejection: the program's rejection, a stop, a fault, and an
operation other than hearing or drawing. The transcript is the program's own value, not wrapped
in an option, so no statement reads an end with no result in a way of its own. A decision is
read the same way (`decidingOf`): it asks through handles and gives the program's value, and
every end with no value is a failure. Both readings are maps of monads: through a bind they are
the bind of the hearing and of the decision (`hearingOfBy_bind`, `decidingOf_bind`), so a
statement about code follows the code statement by statement.

So a step of a path of a program is a universal value that was heard, or a coin with its
ground type, and a path compares no node with another: following a program along a path
reads each heard value at the program's node. The types of coins are compared, as ground
types, which is computed.

The interaction at names is what the theory starts from, and it is made here from a hearer and
a decision. What is heard at names is a plain value or the handle of an oracle message with its
label: the kind, and the naturals and types that the message is at. The program hears the plain
value, or the handle value of that label and name. A plain value that holds a handle is a
rejection, so a handle is heard as an oracle message and in no other way, and the handles that
the theory counts are the ones that the program has heard. The decision is a process that asks:
a query of a kind through a handle is a query at the handle's label and name, at an admitted
position. The decision and the store share the typed request (`Operation.query?`). Every query
reaches its continuation with the answer to that request (`decidingAt_query`). At a given view,
the comparison of a whole decision with a run against stored messages is
`ReadsFrom.idealInteraction` in `Demonstrandum.Bridge.Program.Decision`. Read from universal values, a
node rejects a handle at a label that the vocabulary does not admit (`hearingAtBy_refuses`): a
value heard in public is of data, which holds no handle, and a receipt of a kind hears a handle
of its own label, which the kind admits.

The claim of the interaction of code is a typed value: a value of the type of the description's
claim at the naturals, which is of data (`Start`), so what the hearer is given holds no handle.
A name is a place among the oracle messages heard, so a handle that came with the claim would be
answered by a message that was heard: a claim that holds oracle messages is the claim of an
interaction that starts among messages already sent, which is not stated here. A value that is
no claim of the description is no claim of its interaction, so no statement holds or fails at
one.

SKELETON: real. Owed: that the draw of a model's sampling is the uniform sampler of every coin
type (`Demonstrandum.Sampling.uniform`), the handles of a claim with the messages behind them as
part of what a game is played at, the interaction of a description of the store, whose start,
hearer, decision and naturals are here given apart, with nothing that says they are of one
description; and the check of a description that its claim is of data. What is said in plain is
data by the node's admission, so no plain receive of a program is at a type that holds a handle.
The refusal here of a plain value that holds a handle is what keeps the receive of a kind from
reading, as its oracle message, a handle that was said in plain.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {vocabulary : Vocabulary}

/-- A coin type of a vocabulary. -/
abbrev CoinTypeOf (vocabulary : Vocabulary) :=
  { type : GroundTy // GroundTy.isCoin vocabulary.coinType type = true }

/-- The values of a coin type. -/
abbrev CoinOf (I : Interpretation vocabulary) (type : CoinTypeOf vocabulary) : Type :=
  El I.carrier type.val

/-- How a node that hears reads the message it is given: at the type of the node, a value
of that type, or nothing. A hearing has one type of message, and the type that a message is
read at is the node's own, so the same program is heard over universal values (read by
`decode`) and over chunks of bytes (read by the exact read of a format). -/
abbrev Reader (I : Interpretation vocabulary) (Message : Type) :=
  (type : GroundTy) → Message → Option (El I.carrier type)

/-- A decision can only ask an admitted query. Messages heard at names still range over
all labels, including labels a verifier would reject. -/
abbrev Asks (I : Interpretation vocabulary) :=
  Queries OracleLabel (Name OracleLabel) (QueryPosition I) (AnswerOf I)

end

@[expose] public section

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

/-- The hearing at one node of a process over messages that a reader reads, given the hearing
after each reply: a value heard at the node's type, a coin of the node's type said, and a
rejection at any other operation. -/
def hearingAtBy {Message α : Type} (read : Reader I Message) (operation : Operation I)
    (after : El I.carrier operation.reply →
      Hearing Message (CoinTypeOf vocabulary) (CoinOf I) α) :
    Hearing Message (CoinTypeOf vocabulary) (CoinOf I) α :=
  if Core.hearsValue operation.declaration.key then
    .hear fun message =>
      match read operation.reply message with
      | some value => after value
      | none => .reject
  else if coin : [Core.coin.key].contains operation.declaration.key = true then by
    obtain ⟨declaration, naturals, types, admitted, _⟩ := operation
    have same := declaration_of_key Core.coin declaration naturals types admitted rfl coin
    subst same
    exact .coin ⟨coinOf types, isCoin_coinOf Core.coin naturals types rfl admitted⟩ after
  else .reject

/-- The hearing of a process over messages that a reader reads: it ends with the process's
value, and every end with no value is a rejection. -/
def hearingOfBy {Message α : Type} (read : Reader I Message) :
    Process I α → Hearing Message (CoinTypeOf vocabulary) (CoinOf I) α :=
  OracleComp.construct (C := fun _ => Hearing Message (CoinTypeOf vocabulary) (CoinOf I) α)
    (fun result => .done result)
    fun asked _ after =>
      match asked, after with
      | .inl operation, after => hearingAtBy I read operation after
      | .inr _, _ => .reject

/-- The hearing at one node of a process over universal values, each read at the type of the
node. -/
abbrev hearingAt {α : Type} (operation : Operation I)
    (after : El I.carrier operation.reply →
      Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) α) :
    Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) α :=
  hearingAtBy I (decode I.carrier) operation after

/-- The hearing of a process over universal values, each read at the type of its node. -/
abbrev hearingOf {α : Type} :
    Process I α → Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) α :=
  hearingOfBy I (decode I.carrier)

variable {I} in
theorem hearingAtBy_bind {Message α β : Type} (read : Reader I Message)
    (operation : Operation I)
    (after : El I.carrier operation.reply →
      Hearing Message (CoinTypeOf vocabulary) (CoinOf I) α)
    (next : α → Hearing Message (CoinTypeOf vocabulary) (CoinOf I) β) :
    (hearingAtBy I read operation after).bind next =
      hearingAtBy I read operation fun reply => (after reply).bind next := by
  obtain ⟨declaration, naturals, types, admitted, arguments⟩ := operation
  unfold hearingAtBy
  split
  · simp only [Hearing.bind]
    congr 1
    funext message
    split <;> rfl
  · split
    · rename_i coin
      have same := declaration_of_key Core.coin declaration naturals types admitted rfl coin
      subst same
      rfl
    · rfl

variable {I} in
/-- The hearing at one node hears at most one value more than the hearing after it, and none
more at a node that hears no value. -/
theorem hearingAtBy_heardAtMost {Message α : Type} (read : Reader I Message)
    (operation : Operation I)
    (after : El I.carrier operation.reply →
      Hearing Message (CoinTypeOf vocabulary) (CoinOf I) α)
    (count : Nat) (bounded : ∀ reply, (after reply).heardAtMost count) :
    (hearingAtBy I read operation after).heardAtMost
      (count + if Core.hearsValue operation.declaration.key then 1 else 0) := by
  obtain ⟨declaration, naturals, types, admitted, arguments⟩ := operation
  unfold hearingAtBy
  split
  · intro message
    dsimp only
    split
    · exact bounded _
    · trivial
  · split
    · rename_i hears coin
      have same := declaration_of_key Core.coin declaration naturals types admitted rfl coin
      subst same
      intro value
      exact Hearing.heardAtMost_mono _ _ _ (bounded value) (Nat.le_add_right _ _)
    · trivial

variable {I} in
/-- The hearing of a process through a bind is the bind of the hearings. -/
theorem hearingOfBy_bind {Message α β : Type} (read : Reader I Message) (process : Process I α)
    (next : α → Process I β) :
    hearingOfBy I read (process >>= next) =
      (hearingOfBy I read process).bind fun value => hearingOfBy I read (next value) := by
  induction process using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind asked rest ih =>
    rw [bind_assoc]
    match asked with
    | .inl operation =>
      change hearingAtBy I read operation (fun reply => hearingOfBy I read (rest reply >>= next)) =
        (hearingAtBy I read operation fun reply => hearingOfBy I read (rest reply)).bind _
      rw [hearingAtBy_bind]
      congr 1
      funext reply
      exact ih reply
    | .inr _ => rfl

variable {I} in
@[simp] theorem hearingOfBy_pure {Message α : Type} (read : Reader I Message) (value : α) :
    hearingOfBy I read (pure value : Process I α) = .done value := rfl

variable {I} in
@[simp] theorem hearingOfBy_exit {Message α : Type} (read : Reader I Message) (which : Ending) :
    hearingOfBy I read (exit which : Process I α) = .reject := by
  unfold exit
  rw [hearingOfBy_bind]
  rfl

variable {I} in
/-- The hearing of a process with its value through a function is the hearing of the process,
its value through the function. -/
theorem hearingOfBy_map {Message α β : Type} (read : Reader I Message) (change : α → β)
    (process : Process I α) :
    hearingOfBy I read (change <$> process) = (hearingOfBy I read process).map change := by
  rw [map_eq_bind_pure_comp, hearingOfBy_bind, Hearing.map_eq_bind]
  rfl

/-- The decision at one node, given the decision after each reply: a query of a kind asks the
position at the label and the name of its handle; any other operation, or an answer that does
not read, is a failure. -/
def decidingAt {α : Type} (operation : Operation I)
    (after : El I.carrier operation.reply → OptionT (OracleComp (Asks I)) α) :
    OptionT (OracleComp (Asks I)) α :=
  match operation.query? with
  | none => failure
  | some query =>
    (OptionT.lift (liftM ((Asks I).query query))) >>= fun answer =>
      match decode I.carrier operation.reply (encode I.carrier _ answer) with
      | some value => after value
      | none => failure

/-- The decision of a process: it asks through handles and gives the process's value; every
end with no value is a failure. -/
def decidingOf {α : Type} : Process I α → OptionT (OracleComp (Asks I)) α :=
  OracleComp.construct (C := fun _ => OptionT (OracleComp (Asks I)) α)
    (fun result => pure result)
    fun asked _ after =>
      match asked, after with
      | .inl operation, after => decidingAt I operation after
      | .inr _, _ => failure

variable {I} in
theorem decidingAt_bind {α β : Type} (operation : Operation I)
    (after : El I.carrier operation.reply → OptionT (OracleComp (Asks I)) α)
    (next : α → OptionT (OracleComp (Asks I)) β) :
    decidingAt I operation after >>= next =
      decidingAt I operation fun reply => after reply >>= next := by
  unfold decidingAt
  split
  · simp
  · rw [bind_assoc]
    congr 1
    funext answer
    split <;> simp

variable {I} in
/-- The decision of a process through a bind is the bind of the decisions. -/
theorem decidingOf_bind {α β : Type} (process : Process I α) (next : α → Process I β) :
    decidingOf I (process >>= next) = decidingOf I process >>= fun value =>
      decidingOf I (next value) := by
  induction process using OracleComp.inductionOn with
  | pure value =>
    change decidingOf I (next value) = (pure value : OptionT _ _) >>= _
    simp
  | query_bind asked rest ih =>
    rw [bind_assoc]
    match asked with
    | .inl operation =>
      change decidingAt I operation (fun reply => decidingOf I (rest reply >>= next)) =
        decidingAt I operation (fun reply => decidingOf I (rest reply)) >>= _
      rw [decidingAt_bind]
      congr 1
      funext reply
      exact ih reply
    | .inr _ =>
      change (failure : OptionT _ _) = failure >>= _
      simp

variable {I} in
@[simp] theorem decidingOf_pure {α : Type} (value : α) :
    decidingOf I (pure value : Process I α) = pure value := rfl

variable {I} in
@[simp] theorem decidingOf_exit {α : Type} (which : Ending) :
    decidingOf I (exit which : Process I α) = failure := by
  unfold exit
  rw [decidingOf_bind]
  change (failure : OptionT _ _) >>= _ = failure
  simp


/-- At an operation that neither hears a role outside nor draws a coin, the hearing rejects. So
the operations that the reading reads are the ones that the datum's predicate of a public-coin
description allows the verifier's program (`Core.heardOrDrawn`). -/
theorem hearingAtBy_of_not_heardOrDrawn {Message α : Type} (read : Reader I Message)
    (operation : Operation I)
    (after : El I.carrier operation.reply →
      Hearing Message (CoinTypeOf vocabulary) (CoinOf I) α)
    (other : Core.heardOrDrawn operation.declaration.key = false) :
    hearingAtBy I read operation after = .reject := by
  simp only [Core.heardOrDrawn, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at other
  unfold hearingAtBy
  rw [ite_eq_right_of_eq_false _ _ (by simp [other.1]), dite_eq_right_of_eq_false (by simp [other.2])]

/-- What is heard at names, as the value that a program hears: a plain value that holds no
handle, or the handle value of a label and a name. -/
def heardValue :
    Heard (Val I.carrier) OracleLabel (Name OracleLabel) → Option (Val I.carrier)
  | .plain value => if value.holdsHandle then none else some value
  | .oracle label name => some (.handle label.kind label.naturals label.types name)

/-- A handle at a label that the vocabulary does not admit, in the universal form. -/
def UnadmittedHandle (value : Val I.carrier) : Prop :=
  ∃ (label : OracleLabel) (name : Nat),
    value = .handle label.kind label.naturals label.types name ∧
      label.admitted vocabulary = false

/-- A handle value reads only at the type of handles of its own label. -/
theorem decode_handle {carrier : Carriers} {kind : Key} {naturals : List Nat}
    {types : List GroundTy} {name : Nat} : (type : GroundTy) →
    (decode carrier type (.handle kind naturals types name)).isSome = true →
    type = .handle kind naturals types
  | .handle kind' naturals' types', found => by
    change (if kind = kind' ∧ naturals = naturals' ∧ GroundTy.sameAll types types' = true then
      some (⟨name⟩ : El carrier (.handle kind' naturals' types')) else none).isSome = true at found
    split at found
    · rename_i same
      obtain ⟨rfl, rfl, held⟩ := same
      rw [GroundTy.eq_of_sameAll _ _ held]
    · cases found
  | .bool, found | .nat, found | .bounded _, found | .bytes, found | .primitive _, found
  | .sequence _ _, found | .tuple _, found | .variant _, found => by cases found

variable {I} in
/-- A node that hears a value whose type is a handle's is a receipt of a kind, and the label of
the handle is admitted: a value heard in public is of data, which holds no handle. -/
theorem Operation.handle_admitted {operation : Operation I}
    (hears : Core.hearsValue operation.declaration.key = true) {kind : Key} {naturals : List Nat}
    {types : List GroundTy} (handle : operation.reply = .handle kind naturals types) :
    (⟨kind, naturals, types⟩ : OracleLabel).admitted vocabulary = true := by
  cases key : operation.declaration.key with
  | ofKind key' action =>
    cases action with
    | receive =>
      rw [operation.receive_shape key] at handle
      cases handle
      exact operation.label_admitted key
    | send => rw [key] at hears; cases hears
    | query => rw [key] at hears; cases hears
  | declared name =>
    obtain ⟨declaration, naturals', types', admitted, _⟩ := operation
    have receives : declaration = Core.receive := by
      refine declaration_of_key Core.receive declaration naturals' types' admitted rfl ?_
      simp only at key hears
      rw [key] at hears ⊢
      simpa [Core.hearsValue] using hears
    subst receives
    have data := admitted
    simp only [admits, Bool.and_eq_true] at data
    have typed := data.1.2
    change admitsTypes vocabulary.coinType [.data] types' = true at typed
    change (Statics.ofTypes naturals' types').ground (.parameter 0 []) = _ at handle
    cases types' with
    | nil => simp [admitsTypes] at typed
    | cons type rest =>
      cases rest with
      | nil =>
        simp only [admitsTypes, Bool.and_true] at typed
        change type = _ at handle
        subst handle
        cases typed
      | cons _ _ => simp [admitsTypes] at typed

variable {I} in
/-- **A node of a program rejects a handle at a label that the vocabulary does not admit**,
read from universal values, where what follows it does. -/
theorem hearingAtBy_refuses {α : Type} (operation : Operation I)
    {after : El I.carrier operation.reply →
      Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) α}
    (later : ∀ reply, (after reply).Refuses (UnadmittedHandle I)) :
    (hearingAtBy I (decode I.carrier) operation after).Refuses (UnadmittedHandle I) := by
  unfold hearingAtBy
  split
  · rename_i hears
    intro message
    refine ⟨fun ⟨label, name, heard, unadmitted⟩ => ?_, ?_⟩
    · subst heard
      cases found : decode I.carrier operation.reply
          (.handle label.kind label.naturals label.types name) with
      | none => simp only [found]
      | some value =>
        have admitted := operation.handle_admitted hears
          (decode_handle _ (by rw [found]; rfl))
        rw [unadmitted] at admitted
        cases admitted
    · dsimp only
      split
      · exact later _
      · trivial
  · split
    · rename_i coin
      obtain ⟨declaration, naturals, types, admitted, arguments⟩ := operation
      have same := declaration_of_key Core.coin declaration naturals types admitted rfl coin
      subst same
      exact fun value => later value
    · trivial

variable {I} in
/-- The handle at a label that the vocabulary does not admit, heard at names, is read as the
handle value of that label. -/
theorem heardValue_unadmitted (heard : Heard (Val I.carrier) OracleLabel (Name OracleLabel))
    (unadmitted : ∃ label name, heard = .oracle label name ∧
      ¬ label.admitted vocabulary = true)
    (value : Val I.carrier) (read : heardValue I heard = some value) :
    UnadmittedHandle I value := by
  obtain ⟨label, name, rfl, unadmitted⟩ := unadmitted
  cases read
  exact ⟨label, name, rfl, by simpa using unadmitted⟩

/-- At an operation that is no query of a kind, the decision fails. So the operations that the
decision reads are the ones that the datum's predicate of a public-coin description allows a
decision (`InterfaceBound.queries`). -/
theorem decidingAt_of_not_query {α : Type} (operation : Operation I)
    (after : El I.carrier operation.reply → OptionT (OracleComp (Asks I)) α)
    (other : InterfaceBound.queries.admits operation.declaration.key = false) :
    decidingAt I operation after = failure := by
  have absent : operation.query? = none := by
    unfold Operation.query?
    split
    · rename_i isQuery
      simp [InterfaceBound.admits, isQuery] at other
    · rfl
  rw [decidingAt, absent]

/-- At a query, decoding the position and the answer succeeds. The decision forwards
the same request as the store and resumes with its actual answer. -/
theorem decidingAt_query {α : Type} (operation : Operation I)
    (after : El I.carrier operation.reply → OptionT (OracleComp (Asks I)) α)
    {key : Key} (query : operation.declaration.key = .ofKind key .query) :
    ∃ (request : OracleQuery I) (same : operation.reply = request.1.answer vocabulary),
      operation.query? = some request ∧
      decidingAt I operation after =
        ((OptionT.lift (liftM ((Asks I).query request))) >>= fun answer =>
          after (cast (congrArg (El I.carrier) same.symm) answer)) := by
  obtain ⟨request, found, same⟩ := operation.query_exists query
  refine ⟨request, same, found, ?_⟩
  rw [decidingAt, found]
  apply congrArg (fun continuation => (OptionT.lift (liftM ((Asks I).query request))) >>= continuation)
  funext answer
  have reads : decode I.carrier operation.reply (encode I.carrier _ answer) =
      some (cast (congrArg (El I.carrier) same.symm) answer) := by
    generalize operation.reply = type at same ⊢
    subst type
    exact decode_encode _ _ _
  rw [reads]

/-- The interaction at names of a hearer and its decision of the hearer's result. -/
def namedInteraction {Claim α β : Type}
    (program : Claim → Process I α) (decision : Claim → α → Process I β) :
    NamedInteraction (Val I.carrier) OracleLabel (CoinTypeOf vocabulary) (CoinOf I)
      (QueryPosition I) (AnswerOf I) Claim α β where
  hearing := fun claim => (hearingOf I (program claim)).reading (heardValue I)
  decision := fun claim view => decidingOf I (decision claim view)

/-- The ideal interaction of a hearer and its decision: a handle is the payload of its label
with a salt, and a query of the decision is answered by the read of the kind
(`Interpretation.read`). It is the read by which the store of the oracle messages answers in a
run, so the ideal of the theory and the ideal of a run have one holder of what a query
answers. -/
def idealInteraction {Claim α β : Type}
    (Salt : OracleLabel → Type) (program : Claim → Process I α)
    (decision : Claim → α → Process I β) :=
  (namedInteraction I program decision).ideal Salt I.read

/-- What the public verifier of a description starts from at naturals: the type of the claim,
of data. -/
structure Start where
  claim : GroundTy
  data : GroundTy.isData claim = true

/-- The start of the public verifier of a description, at naturals and at the families of
what holds the description; none where the claim is not of data. -/
def startOf (signature : DescriptionSignature) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) : Option Start :=
  let claim := signature.claim.eval naturals families []
  if data : GroundTy.isData claim = true then some ⟨claim, data⟩ else none

/-- What the hearer is given: the claim, in the universal form. -/
def Start.given (start : Start) (claim : El I.carrier start.claim) : List (Val I.carrier) :=
  [encode I.carrier start.claim claim]

/-- What the hearer is given holds no handle. -/
theorem Start.given_holdsNoHandle (start : Start) (claim : El I.carrier start.claim) :
    Val.anyHoldsHandle (start.given I claim) = false := by
  rw [Start.given, Val.anyHoldsHandle, holdsHandle_encode I.carrier start.claim start.data claim]
  rfl

/-- The interaction at names of the code of a description: its hearer, at the description's
naturals, of a claim, whose result is the transcript; and its decision, at the description's
naturals, of the claim and the transcript. -/
def interactionOf (start : Start) (hearer decision : Meaning I) (naturals : List Nat) :
    NamedInteraction (Val I.carrier) OracleLabel (CoinTypeOf vocabulary) (CoinOf I)
      (QueryPosition I) (AnswerOf I) (El I.carrier start.claim) (Val I.carrier)
      (Val I.carrier) :=
  namedInteraction I (fun claim => hearer naturals (start.given I claim))
    fun claim transcript => decision naturals [encode I.carrier start.claim claim, transcript]

end

end Demonstrandum
