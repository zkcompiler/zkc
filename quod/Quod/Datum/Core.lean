module

public import Quod.Datum.Vocabulary

/-!
# The core declarations

The operations and primitives whose meaning the formal side fixes once and the runtime
implements once: the two exits, the operations of an interaction, the operations that a kind
of oracle message gives, the formats, and the functions on the language's own types.

A function is the core's when its meaning reads only the language's own types (of a primitive
type only what an interpretation gives every primitive type alike: its format and its
equality), when code cannot write it or can write it only through a check that cannot fail or
through control whose only purpose is plain data, and when it is total. A composition of core
functions is code, and a unit declares no function that the core has.

Owed, each with its first use: the decoders of a sequence and of a tuple (`coinDecode` reduces
bytes to a Boolean, to a position and to a value of a primitive type whose values an
interpretation ranks), a difference and a division of naturals, the right half of a sum of
positions, positions from bits and from digits, a sequence split at a position, rows joined into
one sequence, a sequence reversed and a sequence of its own positions, and the functions of bytes
(a sequence of byte strings as one, bytes of a length, their length).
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

/-- The coin of a coin type that bytes reduce to, which is what a transcript line does with a
slot of the output of a hash: the second case. The first case, where the bytes give no coin:
they are too few for the size of the type, or the type is not one that is reduced. It has no
domain condition: a verifier branches on the case and rejects, and no bytes stop it. Its bias
is a fact of the formal side about the size of the type and the number of bytes. -/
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

/-- Whether a natural is a given position below a bound: of the natural and the position. Its
static natural is the bound. A natural that a run gives and a position are values of two types,
and no expression of the language compares them; a position asked is compared with a natural
heard by this function. -/
def boundedIs : FunctionDecl :=
  ⟨key% "bounded.is", ⟨1, []⟩, [.nat, .bounded (.parameter 0)], .bool, false, false⟩

/-- A natural as a position below a bound: the second case, with the position, where the
natural is below the bound, and the first case where it is not. Its static natural is the
bound. It has no domain condition: code that computes a position branches on the case, and no
natural stops it. -/
def boundedOf : FunctionDecl :=
  ⟨key% "bounded.of", ⟨1, []⟩, [.nat], .variant [unit, .bounded (.parameter 0)], false, false⟩

/-- A position below a bound as the natural that it is. Its static natural is the bound. Every
position is a natural, so it has no domain condition. Code that says where it read an item, at
a position that a run gives, says the natural by this function. -/
def boundedNatural : FunctionDecl :=
  ⟨key% "bounded.natural", ⟨1, []⟩, [.bounded (.parameter 0)], .nat, false, false⟩

/-! ## Plain data

The functions on the language's own types that code cannot write, or can write only through a
check that cannot fail or through a loop or a branch whose only purpose is plain data. Each is
total, and a partial operation says so in its result type. The sizes are an algebra of sums,
products and powers of two; positions and sequences follow it, and a function's static naturals
name the sizes in the order of the values that carry them, the outer first. -/

/-- One type parameter, of any type: an item that the function does not read. -/
def anyItem : FamilySignature := ⟨0, .any⟩

/-- Whether two values of one type of data are equal. Its type parameter is of data: no code
compares two handles. -/
def dataEq : FunctionDecl := ⟨key% "data.eq", ⟨0, [⟨0, .data⟩]⟩, [T, T], .bool, false, false⟩

/-- Whether one of two Booleans holds. -/
def boolOr : FunctionDecl := ⟨key% "bool.or", ⟨0, []⟩, [.bool, .bool], .bool, false, false⟩

/-- Whether both of two Booleans hold. -/
def boolAnd : FunctionDecl := ⟨key% "bool.and", ⟨0, []⟩, [.bool, .bool], .bool, false, false⟩

/-- Whether a Boolean does not hold. -/
def boolNot : FunctionDecl := ⟨key% "bool.not", ⟨0, []⟩, [.bool], .bool, false, false⟩

/-- Two byte strings as one: the bytes of the first, then the bytes of the second. -/
def bytesConcat : FunctionDecl :=
  ⟨key% "bytes.concat", ⟨0, []⟩, [.bytes, .bytes], .bytes, false, false⟩

/-- The sum of two naturals. A natural of the run is added by this function; a size is added in
a natural expression. -/
def natAdd : FunctionDecl := ⟨key% "nat.add", ⟨0, []⟩, [.nat, .nat], .nat, false, false⟩

/-- The product of two naturals. -/
def natMul : FunctionDecl := ⟨key% "nat.mul", ⟨0, []⟩, [.nat, .nat], .nat, false, false⟩

/-- Whether the first of two naturals is below the second. -/
def natLt : FunctionDecl := ⟨key% "nat.lt", ⟨0, []⟩, [.nat, .nat], .bool, false, false⟩

/-- The sum of a position below one bound and a position below another: a position below the
sum of the bounds. Its static naturals are the two bounds. Its result type has no value by its
form where both bounds are zero; there neither argument has a value either. -/
def boundedAdd : FunctionDecl :=
  ⟨key% "bounded.add", ⟨2, []⟩, [.bounded (.parameter 0), .bounded (.parameter 1)],
    .bounded ((Size.parameter 0).add (.parameter 1)), false, false⟩

/-- A position below a bound as the same position below the sum of that bound and another. Its
static naturals are the bound and what is added to it. -/
def boundedLeft : FunctionDecl :=
  ⟨key% "bounded.left", ⟨2, []⟩, [.bounded (.parameter 0)],
    .bounded ((Size.parameter 0).add (.parameter 1)), false, false⟩

/-- The position of an item in rows: of the position of a row among `n` and the position in the
row among `k`, with `n` the first static natural and `k` the second, the position below
`n * k` that is the first times `k` and the second. -/
def boundedPair : FunctionDecl :=
  ⟨key% "bounded.pair", ⟨2, []⟩, [.bounded (.parameter 0), .bounded (.parameter 1)],
    .bounded ((Size.parameter 0).mul (.parameter 1)), false, false⟩

/-- A position below a product as the position of its row and the position in the row: of a
position below `n * k`, with `n` the first static natural and `k` the second, its quotient by
`k`, below `n`, and its remainder by `k`, below `k`. It is the inverse of `boundedPair`. -/
def boundedSplit : FunctionDecl :=
  ⟨key% "bounded.split", ⟨2, []⟩, [.bounded ((Size.parameter 0).mul (.parameter 1))],
    .tuple [.bounded (.parameter 0), .bounded (.parameter 1)], false, false⟩

/-- The position as far from the last as a position is from the first: below a bound `n`, the
position `n - 1 - i` of the position `i`. Below two it is the other of two. -/
def boundedReverse : FunctionDecl :=
  ⟨key% "bounded.reverse", ⟨1, []⟩, [.bounded (.parameter 0)], .bounded (.parameter 0), false,
    false⟩

/-- A position below two to a natural as its bits, the lowest first: a sequence of as many
Booleans as the natural, the bit of the position at each place. Its static natural is the
number of bits. -/
def boundedBits : FunctionDecl :=
  ⟨key% "bounded.bits", ⟨1, []⟩, [.bounded (Size.two (.parameter 0))],
    .sequence .bool (.parameter 0), false, false⟩

/-- A sequence with the item at a position replaced: of a sequence, a position and a fresh
item, the sequence with the fresh item at the position and every other item kept. Its natural
is the length and its type is the items', the same at every position. -/
def sequenceUpdate : FunctionDecl :=
  ⟨key% "sequence.update", ⟨1, [anyItem]⟩,
    [.sequence T (.parameter 0), .bounded (.parameter 0), T], .sequence T (.parameter 0), false,
    false⟩

/-- Two sequences of one type of item as one: the items of the first, then the items of the
second. Its static naturals are the two lengths. -/
def sequenceAppend : FunctionDecl :=
  ⟨key% "sequence.append", ⟨2, [anyItem]⟩,
    [.sequence T (.parameter 0), .sequence T (.parameter 1)],
    .sequence T ((Size.parameter 0).add (.parameter 1)), false, false⟩

/-- A sequence as rows: of a sequence of `n * k` items, with `n` the first static natural and
`k` the second, the `n` sequences of `k` items in order. The item of a row at a position in it
is the item of the sequence at the position that `boundedPair` gives the two. -/
def sequenceChunks : FunctionDecl :=
  ⟨key% "sequence.chunks", ⟨2, [anyItem]⟩,
    [.sequence T ((Size.parameter 0).mul (.parameter 1))],
    .sequence (.sequence T (.parameter 1)) (.parameter 0), false, false⟩

/-- The core vocabulary: one item, the same for every store. Each list is in increasing order
of keys, as every vocabulary's is; a key is the number of its name's bytes, so a shorter name
comes first. -/
def vocabulary : Vocabulary where
  types := []
  functions := [natLt, boolOr, dataEq, natAdd, natMul, boolAnd, boolNot, boundedIs, boundedOf,
    boundedAdd, coinDecode, formatRead, boundedBits, boundedLeft, boundedPair, bytesConcat,
    formatWrite, sequenceGet, boundedSplit, sequenceItem, boundedNatural, boundedReverse,
    sequenceAppend, sequenceChunks, sequenceUpdate]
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

/-- Whether an operation is in scope of a unit with this vocabulary: the vocabulary or the core
declares it. -/
def Vocabulary.declaresOperation (vocabulary : Vocabulary) (key : OperationKey) : Bool :=
  (vocabulary.operationInScope? key).isSome

/-- The declaration of a function in scope of a unit with this vocabulary. -/
def Vocabulary.functionInScope? (vocabulary : Vocabulary) (key : Key) : Option FunctionDecl :=
  (Core.vocabulary.function? key).or (vocabulary.function? key)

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
