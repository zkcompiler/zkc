module

public import Quod.Datum.Vocabulary

/-!
# The core declarations

The operations and primitives whose meaning the formal side fixes once and the runtime
implements once: the two exits, the operations of an interaction, the operations that a kind
of oracle message gives, and the formats.

SKELETON: the keys and the operations of an interaction are real. Owed:
the data primitives (arithmetic, sequences, bytes).
-/

namespace Quod.Datum.Core

@[expose] public section

/-- The family parameter of an operation that has one. -/
def T : Ty := .parameter 0 []

/-- The empty tuple. -/
def unit : Ty := .tuple []

/-- One type parameter, of data: what is said holds no handle. -/
def one : OperationStatics := ⟨0, [.data]⟩

/-- One type parameter that must be a coin type. -/
def oneCoin : OperationStatics := ⟨0, [.coin]⟩

/-- One type parameter and two naturals: the role that sends and the role that receives. -/
def channel : OperationStatics := ⟨2, [.data]⟩

/-- A role says a value in public: every other role hears it, and it is on the public
transcript. It is an operation of every program that holds the role, the program of all roles
too: what is said in public is the trace of these operations. -/
def send : OperationDecl := ⟨.declared key% "send", one, [T], unit⟩

/-- A role hears what a role outside the program said in public. -/
def receive : OperationDecl := ⟨.declared key% "receive", one, [], T⟩

/-- The public verifier draws a coin and says it. -/
def coin : OperationDecl := ⟨.declared key% "coin", oneCoin, [], T⟩

/-- A role hears the coin of a verifier outside the program. -/
def getCoin : OperationDecl := ⟨.declared key% "getCoin", oneCoin, [], T⟩

/-- A role sends a value to one role outside the program. Its naturals name the channel: the
sender and the receiver. -/
def sendTo : OperationDecl := ⟨.declared key% "sendTo", channel, [T], unit⟩

/-- A role gets what a role outside the program sent to it. Its naturals name the channel. -/
def receiveFrom : OperationDecl := ⟨.declared key% "receiveFrom", channel, [], T⟩

/-- A role samples a private value. -/
def sample : OperationDecl := ⟨.declared key% "sample", oneCoin, [], T⟩


/-- What the roles outside hear of what a role says in public: the value that it gives, or
the reply of its operation (the coin drawn; the handle of an oracle message). -/
inductive Said where
  | given
  | reply

/-- How an operation takes part in what is said in public. -/
inductive Public where
  /-- A role says something, and the roles outside hear it by the operation `hearing`. -/
  | says (hearing : OperationKey) (said : Said)
  /-- A role hears what a role outside says. -/
  | hears

/-- The part of an operation in what is said in public; none for every other operation. A
role's `send` is the others' `receive`, its `coin` their `getCoin`, its send of an oracle
message their receive of the handle. -/
def publicPart : OperationKey → Option Public
  | .declared key =>
    if key = key% "send" then some (.says receive.key .given)
    else if key = key% "coin" then some (.says getCoin.key .reply)
    else if key = key% "receive" || key = key% "getCoin" then some .hears
    else none
  | .ofKind kind .send => some (.says (.ofKind kind .receive) .reply)
  | .ofKind _ .receive => some .hears
  | .ofKind _ .query => none

/-- Whether a key is of an operation of an interaction: what is said or heard in public, the
send and the receipt of a kind of oracle message among them, and the two ends of a private
send. A statement of one role in a description performs none of them: an interaction is
written as steps. -/
def isInteraction (key : OperationKey) : Bool :=
  (publicPart key).isSome || key == sendTo.key || key == receiveFrom.key

/-- The operation by which the roles outside hear what a role says by this one. -/
def hearing (key : OperationKey) : Option OperationKey :=
  match publicPart key with
  | some (.says hearing _) => some hearing
  | _ => none

/-- Whether an operation hears what a role outside says in public: a value, or the handle of
an oracle message. -/
def hearsValue : OperationKey → Bool
  | .ofKind _ .receive => true
  | key => key == receive.key

/-- Whether an operation is one that the verifier of a public-coin interaction performs
before it decides: it hears what a role outside says, or it says a coin. The reading of a
program as an interaction reads these two and no other operation. -/
def heardOrDrawn (key : OperationKey) : Bool :=
  hearsValue key || key == coin.key

/-- The item of a sequence at a position that is known statically. Its naturals are the
position and the number of items after it, so the sequence has one more item than the two
together, there is an item at the position, and there is no domain condition. Its family is
the item's type by the two naturals that a sequence binds: the items after, and the
position. -/
def sequenceGet : FunctionDecl :=
  ⟨key% "sequence.get", ⟨2, [⟨2, .any⟩]⟩,
    [.sequence (.parameter 0 [.index 1, .index 0])
      (((Size.parameter 0).add (.parameter 1)).add (.literal 1))],
    .parameter 0 [.parameter 1, .parameter 0], false, false⟩

/-- A family of arity zero, of data, and one natural, the profile: which format of each
primitive type is meant. A deployment chooses the profile; a description's types do not fix
it. A handle has no format. -/
def profiled : StaticSignature := ⟨1, [⟨0, .data⟩]⟩

/-- A value as bytes, in the format of its type at a profile. -/
def formatWrite : FunctionDecl := ⟨key% "format.write", profiled, [T], .bytes, false, false⟩

/-- The value that a prefix of the bytes is the format of, with the bytes after it: the second
case. The first case, where no prefix is the format of a value. It has no domain condition: a
verifier that reads a proof branches on the case and rejects, so no bytes stop it. -/
def formatRead : FunctionDecl :=
  ⟨key% "format.read", profiled, [.bytes], .variant [unit, .tuple [T, .bytes]], false, false⟩

/-- A coin of a coin type from bytes, which is what a transcript line does with the output of
a hash: the second case. The first case, where the bytes give no coin: they are too few, or
the type has no value for them. It has no domain condition: the bytes come from what the
other side said, so a verifier branches on the case and rejects, and no bytes stop it. Its
bias is a fact of the formal side about the type. -/
def coinDecode : FunctionDecl :=
  ⟨key% "coin.decode", oneCoin.signature, [.bytes], .variant [unit, T], false, false⟩

/-- The item of a sequence at a position that is a value of the run. Its natural is the
length and its type is the item's, the same at every position; the position is a natural
below the length, so there is an item for every position and no domain condition.
`sequenceGet` is for a position that is known statically, where the item's type may depend on
it; the rounds of a loop read the items of a sequence at the round with no function
(`Statement.loop`). -/
def sequenceItem : FunctionDecl :=
  ⟨key% "sequence.item", ⟨1, [⟨0, .any⟩]⟩,
    [.sequence T (.parameter 0), .bounded (.parameter 0)], T, false, false⟩

/-- The core vocabulary: one item, the same for every store. Each list is in increasing order
of keys, as every vocabulary's is; a key is the number of its name's bytes, so a shorter name
comes first. -/
def vocabulary : Vocabulary where
  types := []
  functions := [coinDecode, formatRead, formatWrite, sequenceGet, sequenceItem]
  operations := [coin, send, sample, sendTo, getCoin, receive, receiveFrom]
  kinds := []

end

end Quod.Datum.Core

namespace Quod.Datum

@[expose] public section

/-! ## The declarations in scope of a unit

The core declarations are in scope of every unit: a unit's vocabulary does not list them, and
declares none of their keys (a rule of the check of a vocabulary). -/

/-- The declaration of an operation in scope of a unit with this vocabulary. -/
def Vocabulary.operationInScope? (vocabulary : Vocabulary) (key : OperationKey) :
    Option OperationDecl :=
  (Core.vocabulary.operation? key).or (vocabulary.operation? key)

/-- The declaration of a function in scope of a unit with this vocabulary. -/
def Vocabulary.functionInScope? (vocabulary : Vocabulary) (key : Key) : Option FunctionDecl :=
  (Core.vocabulary.function? key).or (vocabulary.function? key)

/-- Whether a function is the read of a kind: it has the kind's static parameters (as many
naturals, and a family of no argument for each type parameter, of a class that asks no more
than the kind's), it is from the kind's payload and index to its answer as the kind writes
them, it has no domain condition, and something implements it. The types are compared as
they are written, so the function is written over the kind's own static parameters, in their
order. A function at any type so serves a kind of data, and a function that asks for a coin
type does not serve a kind that allows data. -/
def FunctionDecl.readsAs (declaration : FunctionDecl) (kind : KindDecl) : Bool :=
  declaration.parameters == [kind.payload, kind.index] && declaration.result == kind.answer &&
    !declaration.guarded && !declaration.statementOnly &&
    declaration.statics.naturals == kind.statics.naturals &&
    declaration.statics.families.length == kind.statics.types.length &&
    (declaration.statics.families.zip kind.statics.types).all fun entry =>
      entry.1.arity == 0 && entry.1.bound.allows entry.2

/-- Whether the read of a kind is a function in scope of a unit with this vocabulary that
reads as the kind says. -/
def Vocabulary.reads (vocabulary : Vocabulary) (kind : KindDecl) : Bool :=
  match vocabulary.functionInScope? kind.read with
  | some declaration => declaration.readsAs kind
  | none => false

/-- An operation in scope of the part is the same operation in scope of the whole. -/
theorem Vocabulary.operationInScope?_of_holds {whole part : Vocabulary}
    (held : whole.holds part = true) {key : OperationKey} {declaration : OperationDecl}
    (found : part.operationInScope? key = some declaration) :
    whole.operationInScope? key = some declaration := by
  unfold Vocabulary.operationInScope? at found ⊢
  match core : Core.vocabulary.operation? key with
  | some first => rw [core] at found; exact found
  | none =>
    rw [core, Option.none_or] at found
    exact Vocabulary.operation?_of_holds held found

/-- An operation in scope of a vocabulary is declared under the key that finds it. -/
theorem Vocabulary.operationInScope?_key {vocabulary : Vocabulary} {key : OperationKey}
    {declaration : OperationDecl} (found : vocabulary.operationInScope? key = some declaration) :
    declaration.key = key := by
  unfold Vocabulary.operationInScope? at found
  cases core : Core.vocabulary.operation? key with
  | some first =>
    rw [core, Option.some_or] at found
    cases found
    exact Vocabulary.operation?_key core
  | none =>
    rw [core, Option.none_or] at found
    exact Vocabulary.operation?_key found

/-- A function in scope of the part is the same function in scope of the whole. -/
theorem Vocabulary.functionInScope?_of_holds {whole part : Vocabulary}
    (held : whole.holds part = true) {key : Key} {declaration : FunctionDecl}
    (found : part.functionInScope? key = some declaration) :
    whole.functionInScope? key = some declaration := by
  unfold Vocabulary.functionInScope? at found ⊢
  cases core : Core.vocabulary.function? key with
  | some first => rw [core] at found; exact found
  | none =>
    rw [core, Option.none_or] at found
    rw [Option.none_or]
    exact Vocabulary.function?_of_holds held found

end

end Quod.Datum
