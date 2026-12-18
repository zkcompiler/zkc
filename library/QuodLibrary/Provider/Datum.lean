module

public import Quod.Datum.Resolved
public import Quod.Datum.Selection

/-!
# The provider of a kind of oracle message as code, over a commitment's code

The code that provides a kind of oracle message from commitments and openings heard over a
proof, written once for every commitment. What it reads of a commitment is its code
(`CommitmentCode`): the written type of a commitment and of an opening heard, the function that
compares two commitments, the check of an opening against a commitment with the static sizes of
its call, and the vocabulary of the commitment's unit. The binary hash tree is one such
(`QuodLibrary.Tree.treeCode`).

**The kinds served.** The provider serves a kind of fixed vectors (`vectorKind?`): a kind with
no static parameter whose payload is a sequence of a fixed length of items of its answer type,
asked at a position below that length, whose read is the item at the position (the core
function `sequence.item`). Every label of such a kind is the one label of the kind. A kind
whose length is a static parameter has labels of many lengths; such a kind is not served.

**An opening.** The type of an opening heard is the commitment's, a tuple whose first part is
the position opened, a natural, and whose second is the item there; what follows is the
commitment's own. The answers read those two parts and nothing else of an opening.

**The packages** (`receiptPackage`, `answerPackage`). Their state is the count of the handles
made, the commitment of each of at most `handles` handles, and the openings of each
(`providerState`). The receipt hears a commitment through the line's `receive` and replies the
handle that the count names; past `handles` handles it hears the commitment and then rejects, so
that it hears at every count. It is the one package that makes handles. The answers read the
name of the handle that a query is asked through and the commitment at that name, and answer
the item of the first opening at the position asked among the openings of the first handle with
that commitment that holds one, as the theory's table does
(`Demonstrandum.Hashed.Checking.table`); where none does, or the name holds no commitment, they
reject. Whether a position opened is the position asked is the core's comparison of a natural
with a position (`Core.boundedIs`). They ask nothing outward and make no handle. The receipt
fills the package of a hearing, which may hear, and the answers that of a decision, which may
only ask queries.

**The hearing and the decision** (`providerHearing`, `providerDecision`). The hearing runs a
stage's hearer under the receipt, from no handle, and then hears `openings` openings for each
handle made, in the order of the handles, each as one value of the opening's type. The decision
runs a stage's decision under the answers from the state that the hearing gives, so its queries
are answered from the openings heard. Both fill the slots of the line's wrapper, which asks
nothing of the commitment's hash there: the hearing may only hear and draw, and the decision may
only ask queries.

**The check** (`providerVerifier`). The wrapper of the provider holds the line's verifier as its
first slot and the commitment's check as its second: it runs the verifier of the line, and then
checks each opening of each handle against the handle's commitment, rejecting where one fails;
where all pass it gives the decision's output. A decision run on openings that a check then
refuses gives no output: the run rejects.

SKELETON: real.
-/

namespace QuodLibrary.Provider

open Quod.Datum

@[expose] public section

/-! ## What a commitment gives the provider's code -/

/-- **The code of a commitment**: what the provider's code reads of the unit of a commitment. -/
structure CommitmentCode where
  /-- The written type of a commitment. -/
  com : Ty
  /-- The written type of an opening heard: a tuple of the position opened, the item there, and
  what the commitment adds. -/
  opening : Ty
  /-- The key of the function that compares two commitments. -/
  same : Key
  /-- The static sizes of the call of the check. -/
  statics : List Size
  /-- The vocabulary of the commitment's unit. -/
  vocabulary : Vocabulary
  /-- The check of an opening against a commitment: of the two, whether the opening opens the
  commitment. -/
  check : Resolved

/-! ## The kinds served -/

/-- The item type and the length of a kind of fixed vectors: no static parameter, a payload that
is a sequence of a fixed positive length of items of the answer type, which names no position,
an index below that length, and the read of the item at the position. None for every other
kind. -/
def vectorKind? (kind : KindDecl) : Option (Ty × Nat) :=
  match kind.statics, kind.payload with
  | ⟨0, []⟩, .sequence item size =>
    match size.literal? with
    | some length =>
      if 0 < length && item.wellScoped 0 [] 0 && kind.index == .bounded (.literal length) &&
          kind.answer == item && kind.read == Core.sequenceItem.key &&
          kind.readArgs == ⟨[.literal length], [item]⟩ then
        some (item, length)
      else none
    | none => none
  | _, _ => none

/-! ## The state of the package -/

/-- The commitment of a handle, or none where the handle has not been made. -/
def commitmentSlot (com : Ty) : Ty := .variant [Core.unit, com]

/-- The commitments of at most `handles` handles. -/
def commitmentsType (com : Ty) (handles : Nat) : Ty :=
  .sequence (commitmentSlot com) (.literal handles)

/-- The openings of a handle, or none where the handle has not been made. -/
def openingsSlot (opening : Ty) (openings : Nat) : Ty :=
  .variant [Core.unit, .sequence opening (.literal openings)]

/-- The openings of at most `handles` handles. -/
def tableType (opening : Ty) (handles openings : Nat) : Ty :=
  .sequence (openingsSlot opening openings) (.literal handles)

/-- The state of the package: the count of the handles made, their commitments and their openings.
-/
def providerState (com opening : Ty) (handles openings : Nat) : Ty :=
  .tuple [.nat, commitmentsType com handles, tableType opening handles openings]

/-- A body that rejects, of any type. -/
def rejected (type : Ty) : Body := .mk [.exit .reject, .branch type .variant 0 []] 0

/-! ## The receipt -/

/-- The positions of the commitments other than one. -/
def otherPositions (handles count : Nat) : List Nat := (List.range handles).filter (· != count)

/-- The receipt at a count below the bound: the commitment heard, the commitments with it at the
count, the handle that the count names, and the next count. In scope are the table, the commitments,
the count and the state. -/
def receiveArm (com : Ty) (handles count : Nat) (kind : KindDecl) (state : Ty) : Body :=
  let others := otherPositions handles count
  let kept := others.length
  .mk ([
    .op com Core.receive.key ⟨[], [com]⟩ [],
    .compute (commitmentSlot com) (.inject 1 0)] ++
    others.zipIdx.map (fun (position, rank) =>
      .compute (commitmentSlot com) (.function Core.sequenceGet.key
        ⟨[.literal position, .literal (handles - 1 - position)], [commitmentSlot com]⟩
        [3 + rank])) ++ [
    .compute (commitmentsType com handles) (.sequence ((List.range handles).map fun position =>
      if position = count then kept
      else kept - 1 - (if position < count then position else position - 1))),
    .compute kind.handle (.namedHandle kind.key ⟨[], []⟩ (kept + 5)),
    .compute .nat (.natural (.literal (count + 1))),
    .compute state (.tuple [0, 2, kept + 5]),
    .compute (.tuple [state, kind.handle]) (.tuple [0, 2])]) 0

/-- The receipt past the bound: the commitment heard, and then a rejection, so that the receipt
hears at every count and only what follows the commitment differs. -/
def receivePast (com : Ty) (type : Ty) : Body :=
  .mk [.op com Core.receive.key ⟨[], [com]⟩ [], .exit .reject,
    .branch type .variant 0 []] 0

/-- The body of the receipt: in scope is the state. -/
def receiveBody (com opening : Ty) (handles openings : Nat) (kind : KindDecl) : Body :=
  let state := providerState com opening handles openings
  .mk [
    .compute .nat (.project 0 0),
    .compute (commitmentsType com handles) (.project 1 1),
    .compute (tableType opening handles openings) (.project 2 2),
    .branch (.tuple [state, kind.handle]) .natural 2
      ((List.range handles).map (fun count => receiveArm com handles count kind state) ++
        [receivePast com (.tuple [state, kind.handle])])] 0

/-! ## The query -/

/-- The result of a round of the search of the openings and of the handles: go on, or the item
found. -/
def found (item : Ty) : Ty := .variant [Core.unit, item]

/-- A round of the search of a handle's openings: the item of the opening where its position is
the one asked. In scope are the carried unit, the opening, and then the body around the search,
where the index asked is at `index`. -/
def openingRound (item : Ty) (length index : Nat) : Body :=
  .mk [
    .compute .nat (.project 1 0),
    .compute .bool (.function Core.boundedIs.key ⟨[.literal length], []⟩ [0, index + 1]),
    .branch (found item) .boolean 0 [
      .mk [.compute (found item) (.inject 0 2)] 0,
      .mk [.compute item (.project 3 1), .compute (found item) (.inject 1 0)] 0]] 0

/-- A round of the search of the handles: where the handle's commitment is the commitment asked and
it holds openings, the search of its openings. In scope are the carried unit, the openings of the
handle, its commitment, and then the body around the search, where the commitment asked is at `root`
and the index asked at `index`. -/
def handleRound (same : Key) (item : Ty) (length openings root index : Nat) : Body :=
  .mk [
    .branch (found item) .variant 2 [
      .mk [.compute (found item) (.inject 0 1)] 0,
      .mk [
        .compute .bool (.function same ⟨[], []⟩ [0, root + 4]),
        .branch (found item) .boolean 0 [
          .mk [.compute (found item) (.inject 0 2)] 0,
          .mk [
            .branch (found item) .variant 3 [
              .mk [.compute (found item) (.inject 0 3)] 0,
              .mk [
                .search (.variant [Core.unit, item]) (.literal openings) Core.unit 3 [0] item
                  (openingRound item length (index + 8)),
                .branch (found item) .variant 0 [
                  .mk [.compute (found item) (.inject 0 5)] 0,
                  .mk [.compute (found item) (.inject 1 0)] 0]] 0]] 0]] 0]] 0

/-- The answer at the name of a handle below the bound: the commitment at the name, and the search
of the handles for the first with that commitment whose openings hold the position asked. In scope
are the table, the commitments, the name, the index, the handle and the state. -/
def queryArm (com : Ty) (same : Key) (item : Ty) (length handles openings name : Nat) : Body :=
  .mk [
    .compute (commitmentSlot com) (.function Core.sequenceGet.key
      ⟨[.literal name, .literal (handles - 1 - name)], [commitmentSlot com]⟩ [1]),
    .branch item .variant 0 [
      rejected item,
      .mk [
        .compute Core.unit (.tuple []),
        .search (.variant [Core.unit, item]) (.literal handles) Core.unit 0 [4, 3] item
          (handleRound same item length openings 1 6),
        .branch item .variant 0 [rejected item, .mk [] 0]] 0]] 0

/-- The body of the query: in scope are the index, the handle and the state. -/
def queryBody (com opening : Ty) (same : Key) (item : Ty) (length handles openings : Nat)
    (state : Ty) : Body :=
  .mk [
    .compute .nat (.handleName 1),
    .compute (commitmentsType com handles) (.project 3 1),
    .compute (tableType opening handles openings) (.project 4 2),
    .branch item .natural 2
      ((List.range handles).map (queryArm com same item length handles openings) ++
        [rejected item]),
    .compute (.tuple [state, item]) (.tuple [6, 0])] 0

/-! ## The package -/

/-- The vocabulary of the package: the description's types, the commitment's functions
and operations, and the kind. -/
def providerVocabulary (types : List TypeDecl) (functions : List FunctionDecl)
    (operations : List OperationDecl) (kind : KindDecl) : Vocabulary :=
  ⟨types, functions, operations, [kind]⟩

/-- **The receipt of the provider** at a kind of fixed vectors of items of type `item`, at most
`handles` handles with `openings` openings each: it hears a commitment through
the line and replies the handle that the count names. It makes handles. -/
def receiptPackage (types : List TypeDecl) (functions : List FunctionDecl)
    (operations : List OperationDecl) (handles openings : Nat) (kind : KindDecl)
    (com opening : Ty) : Package where
  vocabulary := providerVocabulary types functions operations kind
  families := []
  interfaces := []
  slots := []
  packages := []
  naturals := 0
  parameters := []
  state := providerState com opening handles openings
  uses := ⟨[Core.receive.key], []⟩
  operations := [(.ofKind kind.key .receive, receiveBody com opening handles openings kind)]

/-- **The answers of the provider** at the same kind and bounds, and at the kind's length:
the query answers from the openings heard. It asks nothing outward and makes no handle. -/
def answerPackage (types : List TypeDecl) (functions : List FunctionDecl)
    (operations : List OperationDecl) (handles openings : Nat) (kind : KindDecl)
    (com opening : Ty) (same : Key) (item : Ty) (length : Nat) : Package where
  vocabulary := providerVocabulary types functions operations kind
  families := []
  interfaces := []
  slots := []
  packages := []
  naturals := 0
  parameters := []
  state := providerState com opening handles openings
  uses := ⟨[], []⟩
  operations := [(.ofKind kind.key .query,
    queryBody com opening same item length handles openings
      (providerState com opening handles openings))]

/-! ## The hearing and the decision -/

/-- What the hearing gives: the transcript of the stage's hearer and the state of the package,
with the openings heard. -/
def heardType (transcript state : Ty) : Ty := .tuple [transcript, state]

/-- What the decision gives: the decision's output and the state of the package. -/
def decidedType (output state : Ty) : Ty := .tuple [output, state]

/-- The openings heard where `count` handles were made: `openings` openings of each, in the order
of the handles, and the table of them, none past the count. In scope are the commitments, the count,
the state, the transcript and the rest of the hearing. -/
def openingsArm (opening : Ty) (handles openings count : Nat) : Body :=
  let slot := openingsSlot opening openings
  let received := count * openings
  .mk ((List.range received).map (fun _ => .op opening Core.receive.key ⟨[], [opening]⟩ []) ++
    (List.range count).map (fun handle =>
      .compute (.sequence opening (.literal openings)) (.sequence
        ((List.range openings).map fun position =>
          received - 1 - (handle * openings + position) + handle))) ++
    (List.range count).map (fun _ => .compute slot (.inject 1 (count - 1))) ++ [
    .compute Core.unit (.tuple []),
    .compute slot (.inject 0 0),
    .compute (tableType opening handles openings) (.sequence
      ((List.range handles).map fun handle => if handle < count then count - handle + 1 else 0))])
    0

/-- **The hearing under the provider**: of the claim, the stage's hearer (its one slot) run under
the receipt (its one package) from no handle, and then the openings of each handle made, heard
through the line. It may only hear and draw. -/
def providerHearing (vocabulary : Vocabulary) (naturals : Nat) (claim transcript : Ty)
    (hearer : Signature) (package : PackageSignature) (com opening : Ty)
    (handles openings : Nat) : Def :=
  let state := providerState com opening handles openings
  let table := tableType opening handles openings
  { vocabulary := vocabulary
    families := []
    interfaces := []
    slots := [hearer]
    packages := [package]
    signature := ⟨naturals, [claim], heardType transcript state,
      ⟨[Core.coin.key, Core.receive.key], []⟩⟩
    body := .mk [
      .compute .nat (.natural (.literal 0)),
      .compute Core.unit (.tuple []),
      .compute (commitmentSlot com) (.inject 0 0),
      .compute (openingsSlot opening openings) (.inject 0 1),
      .compute (commitmentsType com handles) (.sequence (List.replicate handles 1)),
      .compute table (.sequence (List.replicate handles 1)),
      .compute state (.tuple [5, 1, 0]),
      .run (.tuple [transcript, state])
        (.mk [.call transcript 0 ((List.range naturals).map Size.parameter) [7]] 0) 0 [] [] 0,
      .compute transcript (.project 0 0),
      .compute state (.project 1 1),
      .compute .nat (.project 0 0),
      .compute (commitmentsType com handles) (.project 1 1),
      .branch table .natural 1
        ((List.range (handles + 1)).map (openingsArm opening handles openings) ++
          [rejected table]),
      .compute state (.tuple [2, 1, 0]),
      .compute (heardType transcript state) (.tuple [5, 0])] 0 }

/-- **The decision under the provider**: of the claim and what the hearing gives, the stage's
decision (its one slot) run under the answers (its one package) from the state that the hearing
gave, so that its queries are answered from the openings heard; it gives the decision's output
and the package's last state. It asks nothing outward. -/
def providerDecision (vocabulary : Vocabulary) (naturals : Nat) (claim transcript output : Ty)
    (decision : Signature) (package : PackageSignature) (state : Ty) : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [decision]
  packages := [package]
  signature := ⟨naturals, [claim, heardType transcript state], decidedType output state,
    ⟨[], []⟩⟩
  body := .mk [
    .compute transcript (.project 0 0),
    .compute state (.project 1 1),
    .run (decidedType output state)
      (.mk [.call output 0 ((List.range naturals).map Size.parameter) [3, 1]] 0) 0 [] [] 0] 0

/-! ## The check of the openings -/

/-- What a round of the check gives: the carried unit and no item. -/
def checkedRound : Ty := .tuple [Core.unit, Core.unit]

/-- A round of the check of a handle's openings: the commitment's check (the second slot) at its
static sizes, of the commitment and the opening, rejecting where it fails. In scope are the carried
unit, the opening, the openings and the commitment. -/
def openingCheck (statics : List Size) : Body :=
  .mk [
    .call .bool 1 statics [3, 1],
    .branch checkedRound .boolean 0 [rejected checkedRound,
      .mk [.compute checkedRound (.tuple [1, 1])] 0]] 0

/-- A round of the check of the handles: where the handle was made, each of its openings checked
against its commitment. In scope are the carried unit, the openings of the handle and its
commitment. -/
def handleCheck (statics : List Size) (openings : Nat) : Body :=
  .mk [
    .branch checkedRound .variant 2 [
      .mk [.compute checkedRound (.tuple [1, 1])] 0,
      .mk [
        .branch checkedRound .variant 2 [
          rejected checkedRound,
          .mk [
            .loop (.tuple [Core.unit, .sequence Core.unit (.literal openings)])
              (.literal openings) Core.unit 2 [0] Core.unit (openingCheck statics),
            .compute checkedRound (.tuple [3, 3])] 0]] 0]] 0

/-- What follows the decision under the provider, from what it gives: its output and the state,
and the check of each opening of each handle made against the handle's commitment (the second slot,
the commitment's check); the output is the fifth value from the last. -/
def checkedAfter (output : Ty) (com opening : Ty) (statics : List Size)
    (handles openings : Nat) : List Statement :=
  let state := providerState com opening handles openings
  [.compute output (.project 0 0),
    .compute state (.project 1 1),
    .compute (commitmentsType com handles) (.project 0 1),
    .compute (tableType opening handles openings) (.project 1 2),
    .compute Core.unit (.tuple []),
    .loop (.tuple [Core.unit, .sequence Core.unit (.literal handles)]) (.literal handles)
      Core.unit 0 [2, 1] Core.unit (handleCheck statics openings)]

/-- **The wrapper of the provider**: of a tag, the claim and a proof, the verifier of the line
around the hearing and the decision under the provider (its first slot), and then the check of
each opening of each handle made against the handle's commitment (its second slot, the commitment's
check); the decision's output where every check passes, and a rejection otherwise. -/
def providerVerifier (vocabulary : Vocabulary) (naturals : Nat) (claim output : Ty)
    (line check : Signature) (com opening : Ty) (statics : List Size)
    (handles openings : Nat) : Def :=
  let state := providerState com opening handles openings
  { vocabulary := vocabulary
    families := []
    interfaces := []
    slots := [line, check]
    packages := []
    signature := ⟨naturals, [.bytes, claim, .bytes], output, line.interface.union check.interface⟩
    body := .mk (.call (decidedType output state) 0 ((List.range naturals).map Size.parameter)
      [2, 1, 0] :: checkedAfter output com opening statics handles openings) 5 }

/-- **The verdict after the hearing**: of the claim and what the hearing under the provider gave,
the decision under the provider (its first slot), and then the check of each opening of each handle
made against the handle's commitment (its second slot), as the wrapper of the provider has them
after the line. -/
def providerVerdict (vocabulary : Vocabulary) (naturals : Nat) (claim transcript output : Ty)
    (deciding check : Signature) (com opening : Ty) (statics : List Size)
    (handles openings : Nat) : Def :=
  let state := providerState com opening handles openings
  { vocabulary := vocabulary
    families := []
    interfaces := []
    slots := [deciding, check]
    packages := []
    signature := ⟨naturals, [claim, heardType transcript state], output,
      deciding.interface.union check.interface⟩
    body := .mk (.call (decidedType output state) 0 ((List.range naturals).map Size.parameter)
      [1, 0] :: checkedAfter output com opening statics handles openings) 5 }

end

end QuodLibrary.Provider
