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

/-- One family of arity zero: a type. -/
def one : StaticSignature := ⟨0, [⟨0, false⟩]⟩

/-- One family of arity zero that must be a coin type. -/
def oneCoin : StaticSignature := ⟨0, [⟨0, true⟩]⟩

/-- A role sends a value. -/
def send : OperationDecl := ⟨.declared key% "send", one, [T], unit⟩

/-- A role receives a value. -/
def receive : OperationDecl := ⟨.declared key% "receive", one, [], T⟩

/-- The public verifier draws a coin, which is sent. -/
def coin : OperationDecl := ⟨.declared key% "coin", oneCoin, [], T⟩

/-- A role gets the verifier's coin. -/
def getCoin : OperationDecl := ⟨.declared key% "getCoin", oneCoin, [], T⟩

/-- A role samples a private value. -/
def sample : OperationDecl := ⟨.declared key% "sample", oneCoin, [], T⟩

/-- The operations of an interaction. A statement of one role in a description uses none of
them: an interaction is written as steps. -/
def interaction : List OperationDecl := [send, receive, coin, getCoin]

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
def coinDecode : FunctionDecl := ⟨key% "coin.decode", oneCoin, [.bytes], T, true, false⟩

/-- The operations by which the roles of an interaction exchange what is said: a set of roles
that nobody else hears performs none of them. -/
def exchange : List OperationKey := [send.key, receive.key, getCoin.key]

/-- The core vocabulary: one item, the same for every store. -/
def vocabulary : Vocabulary where
  types := []
  functions := [coinDecode, formatRead, formatWrite, sequenceGet]
  operations := [coin, getCoin, receive, sample, send]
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

end

end Quod.Datum
