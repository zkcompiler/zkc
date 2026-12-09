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

/-- A domain condition failed. The strict reading stops with an error; the total reading
goes on. -/
def stop : OperationDecl := ⟨⟨"stop"⟩, ⟨0, []⟩, [], unit, true⟩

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

/-- A check is told: it is run after the interaction. -/
def tell : OperationDecl := ⟨⟨"tell"⟩, one, [T], unit, false⟩

/-- The operations that a kind of oracle message gives: the prover sends a payload and every
role gets a handle; a check queries a handle at an index. -/
def ofKind (kind : KindDecl) : List OperationDecl :=
  [⟨⟨kind.key.name ++ ".send"⟩, ⟨0, []⟩, [kind.payload], .handle kind.key, false⟩,
   ⟨⟨kind.key.name ++ ".receive"⟩, ⟨0, []⟩, [], .handle kind.key, false⟩,
   ⟨⟨kind.key.name ++ ".query"⟩, ⟨0, []⟩, [.handle kind.key, kind.index], kind.answer, false⟩]

/-- A value as bytes, in the format of its type. -/
def formatWrite : FunctionDecl := ⟨⟨"format.write"⟩, one, [T], .bytes, false⟩

/-- The value that the bytes are the format of. Guarded: other bytes are not read. -/
def formatRead : FunctionDecl := ⟨⟨"format.read"⟩, one, [.bytes], T, true⟩

end

end Quod.Datum.Core
