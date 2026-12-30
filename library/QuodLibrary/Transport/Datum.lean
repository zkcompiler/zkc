module

public import Quod.Datum.Resolved
public import Quod.Datum.Selection
public import Quod.Datum.Unit
public import Quod.Description.Code

/-!
# The transport of a non-interactive proof

A public-coin verifier is deployed as a wrapper around two programs: one that only hears and
draws, and a decision on what it gives. The wrapper runs the first under a package that hears
from the bytes of a proof and draws from the hash of a line, and then runs the decision on the
claim and the transcript.

A message on the wire is a chunk of bytes with no type in it, and a proof is its chunks, each
written as its length and then its bytes. That is the core format of a value of type `bytes`:
a chunk is read off the front of the proof with `format.read` at `bytes`, and its frame is
written with `format.write` at `bytes`. Where a value of a type is heard, the chunk is read
at that type with `format.read`, and only a chunk that is exactly one value is heard: a chunk
with bytes left after the value, or with no value, is a rejection.

The line is what a hash is asked at: the frame of the root of the deployment, the frame of the
input of the run, and the frame of every chunk heard so far. The input is the frames of the tag
that the verifier is given, of the naturals of the instance and of the claim's bytes in the
format of its type. The naturals of an instance reach no statement of the wrapper's own body,
which runs at none: they are given to what fills a slot of the wrapper, and the filler of its
third slot (`naturalsCode`) gives the frame of each natural's bytes, in order. A block of coins
is the coins between two heard chunks; where one opens, one hash of the line gives a seed of
`capacity` slots of `width` bytes, and coin `i` of the block is read from slot `i`
(`coin.decode`). A block with more coins than slots, and a slot that gives no coin, are
rejections. The seed has a type of fixed width, so that a random function over it is uniform;
the operation is declared at literal sizes, a function of the two numbers.

The wrapper first checks that the proof is chunks end to end, before any hash, and rejects
it otherwise. The root is bytes that the wrapper holds: the purpose of a
deployment (`QuodLibrary.Transport.Wrapper`), and the wrapper here is the same at every root.
Bytes left unread when the hearing program ends are a rejection. Code here ends a run only by a
rejection; the equation of its run with the line reads acceptance, and a stop is no acceptance.

The sender (`lineSender`) is the prover of the line, of a tag, a claim and a witness: it starts
the line with the wrapper's own statements (`lineStart`), runs the speaking group's program
under the package of the sender, whose `getCoin` is the line package's `coin` and whose `send`
appends the frame of the value's chunk to the bytes said and to the line, and gives the bytes
said as the proof.

The unit declares the hash and two functions with no domain condition: the guard and the slot
of a seed at a position. Its code joins two byte strings by the core's join (`Core.bytesConcat`)
and compares two by the core's equality of data at bytes (`Core.dataEq`).

The record of the unit (`record`) is what a text names and a deployment uses: a use gives the bytes
of a slot, and the function that computes the hash of the line; the slots of a seed are the capacity
of the deployment. Its meaning is a function of Lean elsewhere (`QuodLibrary.Transport.Unit`), and
the record has the digest of its term.

SKELETON: real.
-/

namespace QuodLibrary.Transport

open Quod.Datum

@[expose] public section

/-- No static argument. -/
def noStatics : StaticArgs := ⟨[], []⟩

/-- A function of the unit, with no domain condition. -/
def function (key : Key) (statics : StaticSignature) (parameters : List Ty) (result : Ty) :
    FunctionDecl :=
  ⟨key, statics, parameters, result, false, false⟩

/-- A slot of a seed: `width` bytes, each a natural below 256. -/
def slotType (width : Size) : Ty := .sequence (.bounded (.literal 256)) width

/-- A seed of `capacity` slots of `width` bytes. -/
def seedOf (width capacity : Size) : Ty := .sequence (slotType width) capacity

/-- The seed that one hash of a line gives, at literal sizes. -/
def seed (width capacity : Nat) : Ty := seedOf (.literal width) (.literal capacity)

/-- Whether bytes are chunks end to end, each its length and then its bytes: the guard of a
proof. -/
def chunked : FunctionDecl := function key% "frames.valid" ⟨0, []⟩ [.bytes] .bool

/-- The bytes of the slot of a seed at a position, and the next position; the first case
where the position is past the capacity. Its naturals are the width and the capacity. -/
def slot : FunctionDecl :=
  function key% "seed.slot" ⟨2, []⟩ [seedOf (.parameter 0) (.parameter 1), .nat]
    (.variant [Core.unit, .tuple [.bytes, .nat]])

/-- The hash of a line: a seed of `capacity` slots of `width` bytes. -/
def hash (width capacity : Nat) : OperationDecl :=
  ⟨.declared key% "line.hash", ⟨0, []⟩, [.bytes], seed width capacity⟩

/-- The declarations of the unit, the functions in increasing order of keys. -/
def vocabulary (width capacity : Nat) : Vocabulary :=
  ⟨[], [slot, chunked], [hash width capacity], []⟩

def declarations (width capacity : Nat) : UnitData :=
  ⟨⟨key% "transport", 1⟩, vocabulary width capacity, vocabulary width capacity⟩

/-- The class of the queries of the hash of the line. -/
def hashClass : Key := key% "queries"

/-- **The record of the unit.** -/
def record : UnitRecord where
  name := (declarations 0 0).name
  part := .transport
  opens := [.bytes]
  settings := [key% "slot"]
  classes := [hashClass]
  declares := fun _ arguments capacity =>
    match arguments with
    | [width] => if width = 0 then none else some (declarations width capacity)
    | _ => none
  meaning := 0x20909cf8696c912df2ec961f9a548882258ee2cf3f880f9a18c6d1e7327cc02f

/-- The port of the hash: the operation, asked at the bytes of a line. -/
def port (width capacity : Nat) : PortName :=
  ⟨(declarations width capacity).name, (hash width capacity).key, key% "line.bytes"⟩

/-! ## The package -/

/-- The block of coins: closed, or open with its seed and the position of its next coin. -/
def blockType (width capacity : Nat) : Ty :=
  .variant [Core.unit, .tuple [seed width capacity, .nat]]

/-- The state of the package: the bytes of the proof not read yet, the line, and the block. -/
def stateType (width capacity : Nat) : Ty :=
  .tuple [.bytes, .bytes, blockType width capacity]

/-- What an operation of the package gives: the state and a value of the operation's type. -/
def replyType (width capacity : Nat) : Ty := .tuple [stateType width capacity, Core.T]

/-- The chunk at the front of bytes and the bytes after it, or none. -/
def chunkRead : Ty := .variant [Core.unit, .tuple [.bytes, .bytes]]

/-- The profile of the formats in the package: its one natural. -/
def packageProfile : Size := .parameter 0

/-- `receive` at a type: the next chunk of the proof; the read of the chunk at the type, with
no byte left after the value; the frame of the chunk appended to the line; the block closed.
A proof with no chunk left, and a chunk that is not exactly a value of the type, are
rejections. -/
def receiveBody (width capacity : Nat) : Body :=
  let reply := replyType width capacity
  .mk [
    .compute .bytes (.project 0 0),
    .compute .bytes (.project 1 1),
    .compute chunkRead (.function Core.formatRead.key ⟨[packageProfile], [.bytes]⟩ [1]),
    .branch reply .variant 0 [ending .reject reply, .mk [
      .compute .bytes (.project 0 0),
      .compute .bytes (.project 1 1),
      .compute (.variant [Core.unit, .tuple [Core.T, .bytes]])
        (.function Core.formatRead.key ⟨[packageProfile], [Core.T]⟩ [1]),
      .branch reply .variant 0 [ending .reject reply, .mk [
        .compute Core.T (.project 0 0),
        .compute .bytes (.project 1 1),
        .compute .bytes (.bytes ByteArray.empty),
        .compute .bool (.function Core.dataEq.key ⟨[], [.bytes]⟩ [1, 0]),
        .branch reply .boolean 0 [ending .reject reply, .mk [
          .compute .bytes (.function Core.formatWrite.key ⟨[packageProfile], [.bytes]⟩ [7]),
          .compute .bytes (.function Core.bytesConcat.key noStatics [11, 0]),
          .compute Core.unit (.tuple []),
          .compute (blockType width capacity) (.inject 0 0),
          .compute (stateType width capacity) (.tuple [10, 2, 0]),
          .compute reply (.tuple [0, 8])] 0]] 0]] 0]] 0

/-- `coin` at a type: the block opened; the slot of its seed at the position of the coin,
which gives the next position; the coin read from the slot. A position past the capacity,
and a slot that gives no coin, are rejections. -/
def coinBody (width capacity : Nat) : Body :=
  let reply := replyType width capacity
  let open_ := Ty.tuple [seed width capacity, .nat]
  .mk [
    .compute .bytes (.project 0 0),
    .compute .bytes (.project 1 1),
    .compute (blockType width capacity) (.project 2 2),
    .branch open_ .variant 0 [
      .mk [
        .op (seed width capacity) (hash width capacity).key noStatics [2],
        .compute .nat (.natural (.literal 0)),
        .compute open_ (.tuple [1, 0])] 0,
      .mk [] 0],
    .compute (seed width capacity) (.project 0 0),
    .compute .nat (.project 1 1),
    .compute (.variant [Core.unit, .tuple [.bytes, .nat]])
      (.function slot.key ⟨[.literal width, .literal capacity], []⟩ [1, 0]),
    .branch reply .variant 0 [ending .reject reply, .mk [
      .compute .bytes (.project 0 0),
      .compute .nat (.project 1 1),
      .compute (.variant [Core.unit, Core.T]) (.function Core.coinDecode.key ⟨[], [Core.T]⟩ [1]),
      .branch reply .variant 0 [ending .reject reply, .mk [
        .compute open_ (.tuple [7, 2]),
        .compute (blockType width capacity) (.inject 1 0),
        .compute (stateType width capacity) (.tuple [13, 12, 0]),
        .compute reply (.tuple [0, 3])] 0]] 0]] 0

/-- The package of the line: it provides `receive` and `coin` at every type and uses the hash.
Its natural is the profile of the formats. -/
def linePackage (width capacity : Nat) : Package where
  vocabulary := vocabulary width capacity
  families := []
  interfaces := []
  slots := []
  packages := []
  naturals := 1
  parameters := []
  state := stateType width capacity
  uses := [(hash width capacity).key]
  operations := [(Core.receive.key, receiveBody width capacity),
    (Core.coin.key, coinBody width capacity)]

/-! ## The wrapper -/

/-- The type of the claim: the first family of the wrapper. -/
def claim : Ty := .parameter 0 []

/-- The type of what the hearing program gives: the second family. -/
def transcript : Ty := .parameter 1 []

/-- The type of what the decision gives: the third family. -/
def output : Ty := .parameter 2 []

/-- The hearing program: of the claim, it only hears and draws. -/
def hearingSlot : Signature := ⟨0, [claim], transcript, [Core.coin.key, Core.receive.key]⟩

/-- The decision: of the claim and the transcript, it may ask what the wrapper's interface
parameter is bound to. -/
def decisionSlot : Signature := ⟨0, [claim, transcript], output, ⟨[], [.direct 0]⟩⟩

/-- The frames of the naturals: of nothing, the frames of the naturals of the instance. -/
def naturalsSlot : Signature := ⟨0, [], .bytes, ⟨[], []⟩⟩

/-- The statements that append the frame of the natural at a position to the bytes before
them: the natural, its bytes in the format of a natural, their frame, and the bytes before
with the frame. -/
def frameStatements (profile position : Nat) : List Statement := [
  .compute .nat (.natural (.parameter position)),
  .compute .bytes (.function Core.formatWrite.key ⟨[.literal profile], [.nat]⟩ [0]),
  .compute .bytes (.function Core.formatWrite.key ⟨[.literal profile], [.bytes]⟩ [0]),
  .compute .bytes (.function Core.bytesConcat.key noStatics [3, 0])]

/-- The code that fills the slot of the naturals, at `count` naturals: of its naturals, the
frame of the bytes of each, in order. -/
def naturalsCode (profile width capacity count : Nat) : Def where
  vocabulary := vocabulary width capacity
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨count, [], .bytes, ⟨[], []⟩⟩
  body := .mk (.compute .bytes (.bytes ByteArray.empty) ::
    (List.range count).flatMap (frameStatements profile)) 0

/-- The statements that start the line, shared by the wrapper of the verifier and the sender:
the root, its frame and the frame of the tag (at `tag`, where the frame of the root is computed);
the frames of the instance's naturals, from the slot `naturals`, and their frame; the claim's
bytes in the format of its type, the first family (at `claimAt`, where they are computed), and
their frame; the input, which is the frame of the tag, the frame of the naturals' frames and the
frame of the claim's bytes; and the line, the frame of the root and the frame of the input,
which is the last value. -/
def lineStart (root : ByteArray) (profile tag naturals claimAt : Nat) : List Statement := [
  .compute .bytes (.bytes root),
  .compute .bytes (.function Core.formatWrite.key ⟨[.literal profile], [.bytes]⟩ [0]),
  .compute .bytes (.function Core.formatWrite.key ⟨[.literal profile], [.bytes]⟩ [tag]),
  .call .bytes naturals [] [],
  .compute .bytes (.function Core.formatWrite.key ⟨[.literal profile], [.bytes]⟩ [0]),
  .compute .bytes (.function Core.formatWrite.key ⟨[.literal profile], [claim]⟩
    [claimAt]),
  .compute .bytes (.function Core.formatWrite.key ⟨[.literal profile], [.bytes]⟩ [0]),
  .compute .bytes (.function Core.bytesConcat.key noStatics [4, 2]),
  .compute .bytes (.function Core.bytesConcat.key noStatics [0, 1]),
  .compute .bytes (.function Core.formatWrite.key ⟨[.literal profile], [.bytes]⟩ [0]),
  .compute .bytes (.function Core.bytesConcat.key noStatics [8, 0])]

/-- The verifier of a proof: of a tag, a claim and the bytes of a proof. The proof is checked
to be chunks end to end before any hash; the line starts with the frame of the root and the
frame of the input, which is the frame of the tag, the frame of the frames of the instance's
naturals (from the slot of the naturals) and the frame of the claim's bytes in the format of
its type; the hearing program runs under the package from the proof, the line and a closed
block; bytes left unread are a rejection; then the decision runs on the claim and the
transcript. -/
def lineVerifier (root : ByteArray) (profile width capacity : Nat) : Def where
  vocabulary := vocabulary width capacity
  families := [⟨0, .data⟩, ⟨0, .any⟩, ⟨0, .any⟩]
  interfaces := [.queries]
  slots := [hearingSlot, decisionSlot, naturalsSlot]
  packages := [(linePackage width capacity).signature]
  signature := ⟨0, [.bytes, claim, .bytes], output, ⟨[(hash width capacity).key], [.direct 0]⟩⟩
  body := .mk [
    .compute .bool (.function chunked.key noStatics [0]),
    .branch output .boolean 0 [ending .reject output, .mk (lineStart root profile 5 2 7 ++ [
      .compute Core.unit (.tuple []),
      .compute (blockType width capacity) (.inject 0 0),
      .compute (stateType width capacity) (.tuple [14, 2, 0]),
      .run (.tuple [transcript, stateType width capacity])
        (.mk [.call transcript 0 [] [16]] 0) 0 [.literal profile] [] 0,
      .compute transcript (.project 0 0),
      .compute (stateType width capacity) (.project 1 1),
      .compute .bytes (.project 0 0),
      .compute .bytes (.bytes ByteArray.empty),
      .compute .bool (.function Core.dataEq.key ⟨[], [.bytes]⟩ [1, 0]),
      .branch output .boolean 0 [ending .reject output,
        .mk [.call output 1 [] [22, 4]] 0]]) 0]] 0

/-- The leading naturals of a filler that is given every natural of the instance, in order. -/
def ownNaturals (count : Nat) : List Size := (List.range count).map Size.parameter

/-- The verifier in hand at a root: the wrapper with the hearing program and the decision of a
description, each given the instance's naturals, the code of the frames of the naturals at
them, and the package of the line. `naturals` is the number of the description's naturals and
`families` the claim's type, the transcript's and the output's. The decision may ask nothing. -/
def lineInstance (root : ByteArray) (profile width capacity : Nat) (hearing decision : Resolved)
    (naturals : Nat) (families : List Ty) : Resolved :=
  .mk (lineVerifier root profile width capacity) naturals families [[]]
    [(hearing, ownNaturals naturals), (decision, ownNaturals naturals),
      (.mk (naturalsCode profile width capacity naturals) 0 [] [] [] [], ownNaturals naturals)]
    [(.mk (linePackage width capacity) 0 [] [] [] [], [])]

/-! ## The sender -/

/-- What `send` of the sender gives: its state and the empty tuple. -/
def sentType (width capacity : Nat) : Ty := .tuple [stateType width capacity, Core.unit]

/-- `send` at a type: the value written in the format of its type is the chunk; the frame of
the chunk is appended to the bytes said so far and to the line, the same frame that `receive`
appends to the line where it hears that chunk; the block closed. The state of the sender is the
bytes said so far, the line and the block. -/
def sendBody (width capacity : Nat) : Body :=
  .mk [
    .compute .bytes (.project 1 0),
    .compute .bytes (.project 2 1),
    .compute .bytes (.function Core.formatWrite.key ⟨[packageProfile], [Core.T]⟩ [2]),
    .compute .bytes (.function Core.formatWrite.key ⟨[packageProfile], [.bytes]⟩ [0]),
    .compute .bytes (.function Core.bytesConcat.key noStatics [3, 0]),
    .compute .bytes (.function Core.bytesConcat.key noStatics [3, 1]),
    .compute Core.unit (.tuple []),
    .compute (blockType width capacity) (.inject 0 0),
    .compute (stateType width capacity) (.tuple [3, 2, 0]),
    .compute Core.unit (.tuple []),
    .compute (sentType width capacity) (.tuple [1, 0])] 0

/-- The package of the sender: it provides `send` and `getCoin` at every type and uses the hash.
A coin is heard as the verifier draws it, by the package of the line's `coin` (`coinBody`):
from the slots of the seed of one hash of the line where a block opens, with the same decoder.
Its natural is the profile of the formats. -/
def senderPackage (width capacity : Nat) : Package where
  vocabulary := vocabulary width capacity
  families := []
  interfaces := []
  slots := []
  packages := []
  naturals := 1
  parameters := []
  state := stateType width capacity
  uses := [(hash width capacity).key]
  operations := [(Core.send.key, sendBody width capacity),
    (Core.getCoin.key, coinBody width capacity)]

/-- The type of a witness: the second family of the sender. -/
def witness : Ty := .parameter 1 []

/-- The type of what the speaking group's program gives: the third family. -/
def spoken : Ty := .parameter 2 []

/-- The speaking group's program: of the claim and a witness, it says and hears the coins, and
it may perform what the sender's interface parameter is bound to. -/
def speakerSlot : Signature :=
  ⟨0, [claim, witness], spoken, ⟨[Core.send.key, Core.getCoin.key], [.direct 0]⟩⟩

/-- The sender of a proof: of a tag, a claim and a witness, the bytes of the proof. The line
starts as the verifier's does (`lineStart`), from the root, the tag, the instance's naturals
(from the slot of the naturals) and the claim; the speaking group's program runs on the claim
and the witness under the package of the sender from no bytes said, the line and a closed
block; the bytes said are the proof. -/
def lineSender (root : ByteArray) (profile width capacity : Nat) : Def where
  vocabulary := vocabulary width capacity
  families := [⟨0, .data⟩, ⟨0, .any⟩, ⟨0, .any⟩]
  interfaces := [.localOnly]
  slots := [speakerSlot, naturalsSlot]
  packages := [(senderPackage width capacity).signature]
  signature := ⟨0, [.bytes, claim, witness], .bytes, ⟨[(hash width capacity).key], [.direct 0]⟩⟩
  body := .mk (lineStart root profile 4 1 6 ++ [
    .compute .bytes (.bytes ByteArray.empty),
    .compute Core.unit (.tuple []),
    .compute (blockType width capacity) (.inject 0 0),
    .compute (stateType width capacity) (.tuple [2, 3, 0]),
    .run (.tuple [spoken, stateType width capacity])
      (.mk [.call spoken 0 [] [16, 15]] 0) 0 [.literal profile] [] 0,
    .compute (stateType width capacity) (.project 0 1),
    .compute .bytes (.project 0 0)]) 0

/-- The sender in hand at a root: the sender with the speaking group's program, given the
instance's naturals and then the addresses of the description's roles, and the code of the
frames of the naturals at the naturals, and the package of the sender. `naturals` is the
number of the description's naturals, `roles` the number of its roles, `families` the claim's
type, the witness's and the type of what the speaking group gives, and `local_` the operations
of the speaking group that are no interaction. -/
def senderInstance (root : ByteArray) (profile width capacity : Nat) (speaker : Resolved)
    (naturals roles : Nat) (families : List Ty) (local_ : List OperationKey) : Resolved :=
  .mk (lineSender root profile width capacity) naturals families [local_]
    [(speaker, ownNaturals naturals ++ (List.range roles).map Size.literal),
      (.mk (naturalsCode profile width capacity naturals) 0 [] [] [] [], ownNaturals naturals)]
    [(.mk (senderPackage width capacity) 0 [] [] [] [], [])]

end

end QuodLibrary.Transport
