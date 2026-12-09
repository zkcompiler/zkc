module

public import Quod.Datum.Vocabulary

/-!
# The core declarations

The operations and primitives whose meaning the formal side fixes once and the runtime
implements once: the two exits, the operations of an interaction, the operations that a kind
of oracle message gives, and the formats.

SKELETON: the keys and the operations of the readings and of an interaction are real. Owed:
the data primitives (arithmetic, sequences, bytes), HOLE(datum.core.data).
-/

namespace Quod.Datum.Core

@[expose] public section

/-- The family parameter of an operation that has one. -/
def T : Ty := .parameter 0 []

/-- The empty tuple. -/
def unit : Ty := .tuple []

/-- One family of arity zero: a type. -/
def one : StaticSignature := ⟨0, [0]⟩

/-- A domain condition failed: the run ends, in every reading. It has no reply, so its type
of replies is the variant of no case, and code after it needs no value from it. -/
def stop : OperationDecl := ⟨⟨"stop"⟩, ⟨0, []⟩, [], .variant [], true⟩

/-- The verifier rejects. The strict reading ends with the verdict false; the total reading
sets the verdict false and goes on. -/
def reject : OperationDecl := ⟨⟨"reject"⟩, ⟨0, []⟩, [], unit, true⟩

/-- A role sends a value. -/
def send : OperationDecl := ⟨⟨"send"⟩, one, [T], unit, false⟩

/-- A role receives a value. -/
def receive : OperationDecl := ⟨⟨"receive"⟩, one, [], T, false⟩

/-- The public verifier draws a coin, which is sent. -/
def coin : OperationDecl := ⟨⟨"coin"⟩, one, [], T, false⟩

/-- A role gets the verifier's coin. -/
def getCoin : OperationDecl := ⟨⟨"getCoin"⟩, one, [], T, false⟩

/-- A role samples a private value. -/
def sample : OperationDecl := ⟨⟨"sample"⟩, one, [], T, false⟩

/-- The key of the operation by which a role sends an oracle message of a kind. -/
def kindSend (kind : Key) : Key := ⟨kind.name ++ ".send"⟩

/-- The key of the operation by which a role gets the handle of an oracle message. -/
def kindReceive (kind : Key) : Key := ⟨kind.name ++ ".receive"⟩

/-- The key of the operation by which a check queries a handle. -/
def kindQuery (kind : Key) : Key := ⟨kind.name ++ ".query"⟩

/-- The operations that a kind of oracle message gives: the prover sends a payload and every
role gets a handle; a check queries a handle at an index. -/
def ofKind (kind : KindDecl) : List OperationDecl :=
  [⟨kindSend kind.key, ⟨0, []⟩, [kind.payload], .handle kind.key, false⟩,
   ⟨kindReceive kind.key, ⟨0, []⟩, [], .handle kind.key, false⟩,
   ⟨kindQuery kind.key, ⟨0, []⟩, [.handle kind.key, kind.index], kind.answer, false⟩]

/-- The item of a sequence at a position. Its naturals are the length and the position; its
family is the item's type by position. Guarded: the position is below the length. -/
def sequenceGet : FunctionDecl :=
  ⟨⟨"sequence.get"⟩, ⟨2, [1]⟩, [.sequence (.parameter 0 [.index 0]) (.parameter 0)],
    .parameter 0 [.parameter 1], true⟩

/-- A value as bytes, in the format of its type. -/
def formatWrite : FunctionDecl := ⟨⟨"format.write"⟩, one, [T], .bytes, false⟩

/-- The value that the bytes are the format of. Guarded: other bytes are not read. -/
def formatRead : FunctionDecl := ⟨⟨"format.read"⟩, one, [.bytes], T, true⟩

end

end Quod.Datum.Core
