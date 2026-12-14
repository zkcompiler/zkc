module

public import Quod.Description.Description
public import Demonstrandum.Theory.Oracle
public import Demonstrandum.Statement.Messages
public import Demonstrandum.Statement.Sampling
public import Demonstrandum.Semantics.Spec.Eval
public import Demonstrandum.Semantics.Signature
import Demonstrandum.Semantics.Kind

/-!
# The hearing process of a verifier's program

The theory speaks of a hearing process and reads no value. A protocol enters it by one
function: the program of the public verifier roles, a process, is read as a hearing process.
Where the program hears what a role outside says, a message is heard and read at the type of
the program's own node, and a message that does not read there is a rejection, as in a run.
How a node reads is a parameter (`Reader`): over universal values a node reads by `decode`,
and over chunks of bytes by the exact read of a format, so the program that an author
reasons about and the program that deployed code runs have one hearing at two readers. Where it draws a coin and says it, a coin of the node's type is said. The program's
rejection is a rejection.

The process ends with the program's result, or with none. It has none where the program
ends with a stop or a fault, or performs an operation other than hearing or drawing
before its decision. A statement reads an end with no result by one of two named readings
of its output relation: for the adversary where the adversary wins by an acceptance
(`noneForAdversary`), and as a failure where the honest code must accept (`noneAsFailure`).
So no statement about a program holds by a rejection that the program did not make.

So a step of a path of a program is a universal value that was heard, or a coin with its
ground type, and a path compares no node with another: following a program along a path
reads each heard value at the program's node. The types of coins are compared, as ground
types, which is computed.

The interaction at names is what the theory starts from, and it is made here from a
verifier's program and its decision. What is heard at names is a plain value or the handle
of an oracle message with its label: the kind, and the naturals and types that the message is
at. The program hears the plain value, or the handle value of that label and name. A plain
value that holds a handle is a rejection, so a handle is heard as an oracle message and in
no other way, and the handles that the theory counts are the ones that the program has
heard. The decision is a process that asks: a query of a kind through a handle is a query at
the handle's label and name, at an admitted position. The decision and the store share
the typed request (`Operation.query?`). Every query reaches its continuation with the
answer to that request (`decidingAt_query`). At a given view, the comparison of a whole
decision with a run against stored messages is `ReadsFrom.idealInteraction` in
`Demonstrandum.Bridge.Decision`.

The claim of the interaction of code is a typed value: a value of the type of the
description's claim at the naturals, and the witnesses of the public verifier's roles are
values of their types. Both are types of data (`Start`), so what the program is given holds
no handle. A name is a place among the oracle messages heard, so a handle that came with the
claim would be answered by a message that was heard: a claim that holds oracle messages is
the claim of an interaction that starts among messages already sent, which is not stated
here. A value that is no claim of the description is no claim of its interaction, so no
statement holds or fails at one.

A program or a decision that ends with no result gives none as the view or as the output,
and a decision of no view gives no output. Nothing here turns that into a rejection.

SKELETON: real. Owed: that the draw of a model's sampling is the uniform sampler of every
coin type (`Demonstrandum.Sampling.uniform`), the handles of a claim with the messages behind them as part of what a game
is played at, the interaction of a
description of the store, whose start, program, decision and addresses are here given apart,
with nothing that says they are of one description; the check
of a description that its claim and the witnesses of its public verifier are of data; and,
of the games of the properties, that each reads an end with no result by the reading that
is named for it. What is said in
plain is data by the node's admission, so no plain receive of a program is at a type that
holds a handle. The refusal here of a plain value that holds a handle is what keeps the
receive of a kind from reading, as its oracle message, a handle that was said in plain.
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

/-- The hearing process at one node of a verifier's program, over messages that a reader
reads, given the hearing process after each reply. -/
def hearingAtBy (I : Interpretation vocabulary) {Message α : Type} (read : Reader I Message)
    (operation : Operation I)
    (after : El I.carrier operation.reply →
      Hearing Message (CoinTypeOf vocabulary) (CoinOf I) (Option α)) :
    Hearing Message (CoinTypeOf vocabulary) (CoinOf I) (Option α) :=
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
  else .done none

/-- The hearing process at one node of a verifier's program over universal values, each read
at the type of the node. -/
abbrev hearingAt (I : Interpretation vocabulary) {α : Type} (operation : Operation I)
    (after : El I.carrier operation.reply →
      Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Option α)) :
    Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Option α) :=
  hearingAtBy I (decode I.carrier) operation after

/-- At an operation that neither hears a role outside nor draws a coin, the hearing process
ends with no result. So the operations that the reading reads are the ones that the datum's
predicate of a public-coin description allows the verifier's program
(`Core.heardOrDrawn`). -/
theorem hearingAt_of_not_heardOrDrawn (I : Interpretation vocabulary) {α : Type}
    (operation : Operation I)
    (after : El I.carrier operation.reply →
      Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Option α))
    (other : Core.heardOrDrawn operation.declaration.key = false) :
    hearingAt I operation after = .done none := by
  simp only [Core.heardOrDrawn, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at other
  unfold hearingAt hearingAtBy
  rw [ite_eq_right_of_eq_false _ _ (by simp [other.1]), dite_eq_right_of_eq_false (by simp [other.2])]

/-- The hearing process of a verifier's program over messages that a reader reads: it ends
with the program's result, or with none where the program ends with a stop or a fault, or is
no public-coin verifier. -/
def hearingOfBy (I : Interpretation vocabulary) {Message α : Type} (read : Reader I Message) :
    Process I α → Hearing Message (CoinTypeOf vocabulary) (CoinOf I) (Option α) :=
  OracleComp.construct
    (C := fun _ => Hearing Message (CoinTypeOf vocabulary) (CoinOf I) (Option α))
    (fun result => .done (some result))
    fun asked _ after =>
      match asked, after with
      | .inl operation, after => hearingAtBy I read operation after
      | .inr .reject, _ => .reject
      | .inr .stop, _ | .inr .fault, _ => .done none

/-- The hearing process of a verifier's program over universal values. -/
abbrev hearingOf (I : Interpretation vocabulary) {α : Type} :
    Process I α → Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Option α) :=
  hearingOfBy I (decode I.carrier)

/-! ## At names -/

/-- A decision can only ask an admitted query. Messages heard at names still range over
all labels, including labels a verifier would reject. -/
abbrev Asks (I : Interpretation vocabulary) :=
  Queries OracleLabel (Name OracleLabel) (QueryPosition I) (AnswerOf I)

/-- What is heard at names, as the value that a program hears: a plain value that holds no
handle, or the handle value of a label and a name. -/
def heardValue (I : Interpretation vocabulary) :
    Heard (Val I.carrier) OracleLabel (Name OracleLabel) → Option (Val I.carrier)
  | .plain value => if value.holdsHandle then none else some value
  | .oracle label name => some (.handle label.kind label.naturals label.types name)

/-- The decision at one node, given the decision after each reply. A query of a kind asks
the position at the label and the name of its handle; any other operation ends the decision
with no output. -/
def decidingAt (I : Interpretation vocabulary) {α : Type} (operation : Operation I)
    (after : El I.carrier operation.reply → OptionT (OracleComp (Asks I)) (Option α)) :
    OptionT (OracleComp (Asks I)) (Option α) :=
  match operation.query? with
  | none => pure none
  | some query =>
    (OptionT.lift (liftM ((Asks I).query query))) >>= fun answer =>
      match decode I.carrier operation.reply (encode I.carrier _ answer) with
      | some value => after value
      | none => pure none

/-- At an operation that is no query of a kind, the decision ends with no output. So the
operations that the decision reads are the ones that the datum's predicate of a public-coin
description allows a decision (`InterfaceBound.queries`). -/
theorem decidingAt_of_not_query (I : Interpretation vocabulary) {α : Type}
    (operation : Operation I)
    (after : El I.carrier operation.reply → OptionT (OracleComp (Asks I)) (Option α))
    (other : InterfaceBound.queries.admits operation.declaration.key = false) :
    decidingAt I operation after = pure none := by
  have absent : operation.query? = none := by
    unfold Operation.query?
    split
    · rename_i isQuery
      simp [InterfaceBound.admits, isQuery] at other
    · rfl
  rw [decidingAt, absent]

/-- At a query, decoding the position and the answer succeeds. The decision forwards
the same request as the store and resumes with its actual answer. -/
theorem decidingAt_query (I : Interpretation vocabulary) {α : Type} (operation : Operation I)
    (after : El I.carrier operation.reply → OptionT (OracleComp (Asks I)) (Option α))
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

/-- The decision of a process: it asks through handles, rejects where the process rejects,
and gives the result of the process, or none where the process stops or does anything
else. -/
def decidingOf (I : Interpretation vocabulary) {α : Type} :
    Process I α → OptionT (OracleComp (Asks I)) (Option α) :=
  OracleComp.construct
    (C := fun _ => OptionT (OracleComp (Asks I)) (Option α))
    (fun result => pure (some result))
    fun asked _ after =>
      match asked, after with
      | .inl operation, after => decidingAt I operation after
      | .inr .reject, _ => failure
      | .inr .stop, _ | .inr .fault, _ => pure none

/-- The interaction at names of a verifier's program and its decision of the program's
result. -/
def namedInteraction (I : Interpretation vocabulary) {Claim α β : Type}
    (program : Claim → Process I α) (decision : Claim → α → Process I β) :
    NamedInteraction (Val I.carrier) OracleLabel (CoinTypeOf vocabulary) (CoinOf I)
      (QueryPosition I) (AnswerOf I) Claim (Option α) (Option β) where
  hearing := fun claim => (hearingOf I (program claim)).reading (heardValue I)
  decision := fun claim view =>
    match view with
    | some result => decidingOf I (decision claim result)
    | none => pure none

/-- The ideal interaction of a verifier's program and its decision: a handle is the payload
of its label with a salt, and a query of the decision is answered by the read of the kind
(`Interpretation.read`). It is the read by which the store of the oracle messages answers
in a run, so the ideal of the theory and the ideal of a run have one holder of what a query
answers. -/
def idealInteraction (I : Interpretation vocabulary) {Claim α β : Type}
    (Salt : OracleLabel → Type) (program : Claim → Process I α)
    (decision : Claim → α → Process I β) :=
  (namedInteraction I program decision).ideal Salt I.read

/-- What the public verifier of a description starts from at naturals: the type of the claim
and the type of the witness of each of its roles, all of data. -/
structure Start where
  claim : GroundTy
  witnesses : List GroundTy
  data : (GroundTy.isData claim && GroundTy.isDataAll witnesses) = true

/-- The start of the public verifier of a description, at naturals and at the families of
what holds the description; none where the claim or a witness is not of data. -/
def startOf (signature : DescriptionSignature) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) : Option Start :=
  let claim := signature.claim.eval naturals families []
  let witnesses := signature.verifiers.filterMap fun role =>
    signature.roles[role]?.map fun played => played.witness.eval naturals families []
  if data : (GroundTy.isData claim && GroundTy.isDataAll witnesses) = true then
    some ⟨claim, witnesses, data⟩
  else none

/-- What the program of the public verifier is given: the claim and then the witnesses of its
roles, in the universal form. -/
def Start.given (I : Interpretation vocabulary) (start : Start)
    (claim : El I.carrier start.claim) (own : ElAll I.carrier start.witnesses) :
    List (Val I.carrier) :=
  encode I.carrier start.claim claim :: encodeAll I.carrier start.witnesses own

/-- What the program of the public verifier is given holds no handle. -/
theorem Start.given_holdsNoHandle (I : Interpretation vocabulary) (start : Start)
    (claim : El I.carrier start.claim) (own : ElAll I.carrier start.witnesses) :
    Val.anyHoldsHandle (start.given I claim own) = false := by
  have data := Bool.and_eq_true_iff.mp start.data
  rw [Start.given, Val.anyHoldsHandle, holdsHandle_encode I.carrier start.claim data.1 claim,
    anyHoldsHandle_encodeAll I.carrier start.witnesses data.2 own]
  rfl

/-- The interaction at names of the code of a description: the program of its public
verifier, at the description's naturals and then the addresses of the roles, of a claim and
the witnesses of the verifier's roles; and its decision, at the description's naturals, of
the claim and the transcript, which is the first part of what the program gives. -/
def interactionOf (I : Interpretation vocabulary) (start : Start) (verifier decision : Meaning I)
    (naturals addresses : List Nat) (own : ElAll I.carrier start.witnesses) :
    NamedInteraction (Val I.carrier) OracleLabel (CoinTypeOf vocabulary) (CoinOf I)
      (QueryPosition I) (AnswerOf I) (El I.carrier start.claim) (Option (Val I.carrier))
      (Option (Val I.carrier)) :=
  namedInteraction I
    (fun claim => verifier (naturals ++ addresses) (start.given I claim own))
    fun claim result =>
      match result with
      | .tuple (transcript :: _) =>
        decision naturals [encode I.carrier start.claim claim, transcript]
      | _ => exit .fault

end

end Demonstrandum
