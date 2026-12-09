module

public import Quod.Datum.Vocabulary

/-!
# The core declarations

The operations and primitives whose meaning the formal side fixes once and the runtime
implements once: the two exits, the operations of an interaction, the operations that a kind
of oracle message gives, and the formats.

SKELETON: the keys and the operations of an interaction are real. Owed:
the data primitives (arithmetic, sequences, bytes), HOLE(datum.core.data).
-/

namespace Quod.Datum.Core

@[expose] public section

/-- The family parameter of an operation that has one. -/
def T : Ty := .parameter 0 []

/-- The empty tuple. -/
def unit : Ty := .tuple []

/-- One type parameter. -/
def one : OperationStatics := ⟨0, [.any]⟩

/-- One type parameter that must be a coin type. -/
def oneCoin : OperationStatics := ⟨0, [.coin]⟩

/-- One type parameter and two naturals: the role that sends and the role that receives. -/
def channel : OperationStatics := ⟨2, [.any]⟩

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

/-- The operations of an interaction. A statement of one role in a description uses none of
them: an interaction is written as steps. -/
def interaction : List OperationDecl := [send, receive, coin, getCoin, sendTo, receiveFrom]

/-- What the roles outside perform where a role says something in public: the other end of
the exchange. A role's `send` is their `receive`, its `coin` their `getCoin`, its send of an
oracle message their receive of the handle. -/
def heard : OperationKey → Option OperationKey
  | .declared key =>
    if key = key% "send" then some receive.key
    else if key = key% "coin" then some getCoin.key
    else none
  | .ofKind kind .send => some (.ofKind kind .receive)
  | .ofKind _ _ => none

/-- The item of a sequence at a position. Its naturals are the length and the position; its
family is the item's type by position. Guarded: the position is below the length. -/
def sequenceGet : FunctionDecl :=
  ⟨key% "sequence.get", ⟨2, [⟨1, false⟩]⟩, [.sequence (.parameter 0 [.index 0]) (.parameter 0)],
    .parameter 0 [.parameter 1], true, false⟩

/-- A family of arity zero and one natural, the profile: which format of each primitive type
is meant. A deployment chooses the profile; a description's types do not fix it. -/
def profiled : StaticSignature := ⟨1, [⟨0, false⟩]⟩

/-- A value as bytes, in the format of its type at a profile. -/
def formatWrite : FunctionDecl := ⟨key% "format.write", profiled, [T], .bytes, false, false⟩

/-- The value that a prefix of the bytes is the format of, with the bytes after it: the second
case. The first case, where no prefix is the format of a value. It has no domain condition: a
verifier that reads a proof branches on the case and rejects, so no bytes stop it. -/
def formatRead : FunctionDecl :=
  ⟨key% "format.read", profiled, [.bytes], .variant [unit, .tuple [T, .bytes]], false, false⟩

/-- A coin of a coin type from bytes: what a transcript line does with the output of a hash.
Guarded: the bytes are too few. Its bias is a fact of the formal side about the type. -/
def coinDecode : FunctionDecl :=
  ⟨key% "coin.decode", oneCoin.signature, [.bytes], T, true, false⟩

/-- The core vocabulary: one item, the same for every store. -/
def vocabulary : Vocabulary where
  types := []
  functions := [coinDecode, formatRead, formatWrite, sequenceGet]
  operations := [coin, getCoin, receive, receiveFrom, sample, send, sendTo]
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

/-- The declarations of the operations of an interface, in scope of a unit with this
vocabulary; none where a key is not declared. An interface crosses as keys; what reads it as
declarations reads it through this function. -/
def Vocabulary.interface? (vocabulary : Vocabulary) (keys : List OperationKey) :
    Option (List OperationDecl) :=
  keys.mapM vocabulary.operationInScope?

/-- The declaration of a function in scope of a unit with this vocabulary. -/
def Vocabulary.functionInScope? (vocabulary : Vocabulary) (key : Key) : Option FunctionDecl :=
  (Core.vocabulary.function? key).or (vocabulary.function? key)

end

end Quod.Datum
