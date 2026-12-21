module

public import Quod.Datum.Binders
public import Quod.Datum.Resolved
public import Quod.Datum.Selection

/-!
# The provider of a kind of oracle message as code, over a commitment's code

The code that provides a kind of oracle message from commitments and openings heard over a
proof, written once for every commitment. What it reads of a commitment is its code
(`CommitmentCode`): the written type of a commitment and of an opening heard, the check of an
opening against a commitment with the static sizes of its call, and the vocabulary of the
commitment's unit. The binary hash tree is one such
(`QuodLibrary.Tree.treeCode`).

**The kinds served.** The provider serves a kind of fixed vectors (`vectorKind?`): a kind with
no static parameter whose payload is a sequence of a fixed length of items of its answer type,
asked at a position below that length, whose read is the item at the position (the core
function `sequence.item`). Every label of such a kind is the one label of the kind. A kind
whose length is a static parameter has labels of many lengths; such a kind is not served.

**An opening.** The type of an opening heard is the commitment's, a tuple whose first part is
the position opened, a natural, and whose second is the item there; what follows is the
commitment's own. The answers read those two parts and nothing else of an opening.

**The store** (`putCode`, `readCode`). What a provider has made is kept in sequences of a
bound, a slot for each handle. The put writes a value at a natural of the run by one loop over
the sequence and gives the natural after it; the read gives the slot at a natural by the core's
`sequence.item`. Both reject at a natural that is not below the bound, and neither has a
statement more at a larger bound.

**The packages** (`receiptPackage`, `answerPackage`). Their state is the count of the handles
made, the commitment of each of at most `handles` handles, and the openings of each
(`providerState`). The receipt hears a commitment through the line's `receive`, puts it at the
count and replies the handle that the count names; past `handles` handles it hears the
commitment and then rejects, so that it hears at every count. It is the one package that makes
handles. The answers read the slot at the name of the handle that a query is asked through, and
answer the item of the first opening at the position asked among the openings heard at that
name, as the theory's table does (`Demonstrandum.Hashed.Checking.table`); where none does, or
the name holds no openings, they reject. They compare no commitments: two handles of one
commitment are answered each from its own openings. Whether a position opened is the position
asked is the core's comparison of a natural with a position (`Core.boundedIs`). They ask nothing
outward and make no handle. The receipt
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

**The bodies.** Each body is written as code with binders (`Quod.Datum.Binders.Code`), over the
variables that are in scope where it stands, and is the body of that code at the levels of its
parameters. A body that has one statement for each handle or each opening binds the variables of
those statements as a list (`Binders.Code.each`).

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

/-- Code that rejects, of any type: the exit, and the value of no case read at no arm. -/
def rejected (type : Ty) {V : Type} : Binders.Code V :=
  .exit .reject fun never => .cases type never [] .ret

/-- The body of code that rejects, which reads no value in scope and so is the same in every
scope: for a body written at positions. -/
def rejectedBody (type : Ty) : Body := (rejected type (V := Nat)).body 0

/-! ## The store

A provider keeps what it has made in sequences of a bound, a slot for each handle. The code
that puts a value at a natural of the run and the code that reads the slot at one are written
once, each of a number of statements that no bound changes. -/

/-- A round of the put, over the position asked, the fresh value, the carried natural and the
item of the round: the rounds done as a natural, whether they are the position asked, and the
pair of the carried natural and the old item, or there of the natural after the rounds done and
the fresh value. -/
def putRound (slot : Ty) (bound : Size) {V : Type} (position fresh carried old : V) :
    Binders.Code V :=
  .compute .nat (.natural (.index 0)) fun round =>
  .compute .bool (.function Core.boundedIs.key ⟨[bound], []⟩ [round, position]) fun here =>
  .branch (.tuple [.nat, slot]) here
    (.compute (.tuple [.nat, slot]) (.tuple [carried, old]) .ret)
    (.compute .nat (.natural (.add (.index 0) (.literal 1))) fun next =>
      .compute (.tuple [.nat, slot]) (.tuple [next, fresh]) .ret)
    .ret

/-- **The put** of a value at a natural, over the sequence, the natural and the fresh value:
the natural as a position below the bound (`Core.boundedOf`), and one loop over the sequence
that emits the fresh value there and each other item as it was, and carries out the natural
after the one asked. What follows reads the pair of that natural and the sequence. Where the
natural is not below the bound the code rejects. -/
def putCode (slot : Ty) (bound : Size) {V : Type} (sequence index fresh : V)
    (rest : V → Binders.Code V) : Binders.Code V :=
  .compute (.variant [Core.unit, .bounded bound])
    (.function Core.boundedOf.key ⟨[bound], []⟩ [index]) fun found =>
  .cases (.tuple [.nat, .sequence slot bound]) found [
    fun _ => rejected (.tuple [.nat, .sequence slot bound]),
    fun position =>
      .loop (.tuple [.nat, .sequence slot bound]) bound .nat index [sequence] slot
        (fun carried => .item fun old =>
          .code (putRound slot bound position fresh carried old)) .ret] rest

/-- **The read** of the slot at a natural, over the sequence and the natural: the natural as a
position below the bound, and the core's item of the sequence there (`Core.sequenceItem`), which
what follows reads. Where the natural is not below the bound the code rejects. -/
def readCode (slot : Ty) (bound : Size) {V : Type} (sequence index : V)
    (rest : V → Binders.Code V) : Binders.Code V :=
  .compute (.variant [Core.unit, .bounded bound])
    (.function Core.boundedOf.key ⟨[bound], []⟩ [index]) fun found =>
  .cases slot found [
    fun _ => rejected slot,
    fun position =>
      .compute slot (.function Core.sequenceItem.key ⟨[bound], [slot]⟩ [sequence, position])
        .ret] rest

/-! ## The receipt -/

/-- The code of the receipt, over the state: its three parts, the commitment heard, the put of
it at the count among the commitments, which rejects past the bound, the handle that the count
names, and the state with the count after. The commitment is heard before the put, so the
receipt hears at every count and only what follows the commitment differs. -/
def receiveCode (com opening : Ty) (handles openings : Nat) (kind : KindDecl) {V : Type}
    (held : V) : Binders.Code V :=
  .compute .nat (.project held 0) fun count =>
  .compute (commitmentsType com handles) (.project held 1) fun commitments =>
  .compute (tableType opening handles openings) (.project held 2) fun table =>
  .op com Core.receive.key ⟨[], [com]⟩ [] fun heard =>
  .compute (commitmentSlot com) (.inject 1 heard) fun slot =>
  putCode (commitmentSlot com) (.literal handles) commitments count slot fun put =>
  .compute .nat (.project put 0) fun next =>
  .compute (commitmentsType com handles) (.project put 1) fun stored =>
  .compute kind.handle (.namedHandle kind.key ⟨[], []⟩ count) fun handle =>
  .compute (providerState com opening handles openings) (.tuple [next, stored, table])
    fun after =>
  .compute (.tuple [providerState com opening handles openings, kind.handle])
    (.tuple [after, handle]) .ret

/-- The body of the receipt: in scope is the state. -/
def receiveBody (com opening : Ty) (handles openings : Nat) (kind : KindDecl) : Body :=
  (receiveCode com opening handles openings kind (V := Nat) 0).body 1

/-! ## The query -/

/-- The result of a round of the search of the openings: go on, or the item found. -/
def found (item : Ty) : Ty := .variant [Core.unit, item]

/-- A round of the search of a handle's openings, over the index asked, the carried unit and the
opening: the item of the opening where its position is the one asked. -/
def openingRound (item : Ty) (length : Nat) {V : Type} (index carried opening : V) :
    Binders.Code V :=
  .compute .nat (.project opening 0) fun position =>
  .compute .bool (.function Core.boundedIs.key ⟨[.literal length], []⟩ [position, index])
    fun here =>
  .branch (found item) here
    (.compute (found item) (.inject 0 carried) .ret)
    (.compute item (.project opening 1) fun value => .compute (found item) (.inject 1 value) .ret)
    .ret

/-- The answer from the slot of a handle's openings, over the slot and the index asked: the
item of the first opening that opens the position asked; a rejection where the handle holds no
openings or none of them opens it. -/
def slotAnswer (item : Ty) (length openings : Nat) {V : Type} (slot index : V)
    (rest : V → Binders.Code V) : Binders.Code V :=
  .cases item slot [
    fun _ => rejected item,
    fun opened =>
      .compute Core.unit (.tuple []) fun nothing =>
      .search (.variant [Core.unit, item]) (.literal openings) Core.unit nothing [opened] item
        (fun going => .item fun said => .code (openingRound item length index going said))
        fun result =>
      .cases item result [fun _ => rejected item, fun answer => .ret answer] .ret] rest

/-- The code of the query, over the state, the handle and the index: the name of the handle, the
read of the openings at the name, which rejects at a name past the bound, the answer from them,
and the state with the answer. -/
def queryCode (opening item : Ty) (length handles openings : Nat)
    (state : Ty) {V : Type} (held handle index : V) : Binders.Code V :=
  .compute .nat (.handleName handle) fun name =>
  .compute (tableType opening handles openings) (.project held 2) fun table =>
  readCode (openingsSlot opening openings) (.literal handles) table name fun slot =>
  slotAnswer item length openings slot index fun answer =>
  .compute (.tuple [state, item]) (.tuple [held, answer]) .ret

/-- The body of the query: in scope are the index, the handle and the state. -/
def queryBody (opening item : Ty) (length handles openings : Nat) (state : Ty) : Body :=
  (queryCode opening item length handles openings state (V := Nat) 0 1 2).body 3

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
    (com opening : Ty) (item : Ty) (length : Nat) : Package where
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
    queryBody opening item length handles openings
      (providerState com opening handles openings))]

/-! ## The hearing and the decision -/

/-- What the hearing gives: the transcript of the stage's hearer and the state of the package,
with the openings heard. -/
def heardType (transcript state : Ty) : Ty := .tuple [transcript, state]

/-- What the decision gives: the decision's output and the state of the package. -/
def decidedType (output state : Ty) : Ty := .tuple [output, state]

/-- The openings heard where `count` handles were made: `openings` openings of each, in the order
of the handles, the openings of each handle as one sequence, and the table of them, none past the
count. -/
def openingsArm (opening : Ty) (handles openings count : Nat) {V : Type} : Binders.Code V :=
  Binders.Code.each (fun _ : Nat => .op opening Core.receive.key ⟨[], [opening]⟩ [])
    (List.range (count * openings)) fun heard =>
  Binders.Code.each
    (fun handle => .compute (.sequence opening (.literal openings))
      (.sequence ((heard.drop (handle * openings)).take openings)))
    (List.range count) fun rows =>
  Binders.Code.each (fun row => .compute (openingsSlot opening openings) (.inject 1 row)) rows
    fun slots =>
  .compute Core.unit (.tuple []) fun nothing =>
  .compute (openingsSlot opening openings) (.inject 0 nothing) fun unopened =>
  .compute (tableType opening handles openings)
    (.sequence ((List.range handles).map fun handle => slots.getD handle unopened)) .ret

/-- The code of the hearing under the provider, over the claim: the state of no handle, the
stage's hearer under the receipt from it, and then the openings of each handle made. -/
def providerHearingCode (naturals : Nat) (transcript com opening : Ty) (handles openings : Nat)
    {V : Type} (claim : V) : Binders.Code V :=
  .compute .nat (.natural (.literal 0)) fun zero =>
  .compute Core.unit (.tuple []) fun nothing =>
  .compute (commitmentSlot com) (.inject 0 nothing) fun unmade =>
  .compute (openingsSlot opening openings) (.inject 0 nothing) fun unopened =>
  .compute (commitmentsType com handles) (.sequence (List.replicate handles unmade))
    fun commitments =>
  .compute (tableType opening handles openings) (.sequence (List.replicate handles unopened))
    fun table =>
  .compute (providerState com opening handles openings) (.tuple [zero, commitments, table])
    fun start =>
  .under (.tuple [transcript, providerState com opening handles openings])
    (.call transcript 0 ((List.range naturals).map Size.parameter) [claim] .ret) 0 [] [] start
    fun ran =>
  .compute transcript (.project ran 0) fun heard =>
  .compute (providerState com opening handles openings) (.project ran 1) fun after =>
  .compute .nat (.project after 0) fun count =>
  .compute (commitmentsType com handles) (.project after 1) fun made =>
  .natural (tableType opening handles openings) count
    ((List.range (handles + 1)).map (fun reached =>
        openingsArm opening handles openings reached) ++
      [rejected (tableType opening handles openings)]) fun opened =>
  .compute (providerState com opening handles openings) (.tuple [count, made, opened])
    fun final =>
  .compute (heardType transcript (providerState com opening handles openings))
    (.tuple [heard, final]) .ret

/-- **The hearing under the provider**: of the claim, the stage's hearer (its one slot) run under
the receipt (its one package) from no handle, and then the openings of each handle made, heard
through the line. It may only hear and draw. -/
def providerHearing (vocabulary : Vocabulary) (naturals : Nat) (claim transcript : Ty)
    (hearer : Signature) (package : PackageSignature) (com opening : Ty)
    (handles openings : Nat) : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [hearer]
  packages := [package]
  signature := ⟨naturals, [claim],
    heardType transcript (providerState com opening handles openings),
    ⟨[Core.coin.key, Core.receive.key], []⟩⟩
  body := (providerHearingCode naturals transcript com opening handles openings (V := Nat) 0).body 1

/-- The code of the decision under the provider, over the claim and what the hearing gave: the
stage's decision under the answers from the state heard. -/
def providerDecisionCode (naturals : Nat) (transcript output state : Ty) {V : Type}
    (claim heard : V) : Binders.Code V :=
  .compute transcript (.project heard 0) fun said =>
  .compute state (.project heard 1) fun held =>
  .under (decidedType output state)
    (.call output 0 ((List.range naturals).map Size.parameter) [claim, said] .ret) 0 [] [] held
    .ret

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
  body := (providerDecisionCode naturals transcript output state (V := Nat) 0 1).body 2

/-! ## The check of the openings -/

/-- What a round of the check gives: the carried unit and no item. -/
def checkedRound : Ty := .tuple [Core.unit, Core.unit]

/-- A round of the check of a handle's openings, over the handle's commitment, the carried unit
and the opening: the commitment's check (the second slot) at its static sizes, of the commitment
and the opening, rejecting where it fails. -/
def openingCheck (statics : List Size) {V : Type} (made carried opening : V) : Binders.Code V :=
  .call .bool 1 statics [made, opening] fun passed =>
  .branch checkedRound passed (rejected checkedRound)
    (.compute checkedRound (.tuple [carried, carried]) .ret) .ret

/-- A round of the check of the handles, over the carried unit, the openings of the handle and
its commitment: where the handle was made, each of its openings checked against its commitment. -/
def handleCheck (statics : List Size) (openings : Nat) {V : Type}
    (carried held commitment : V) : Binders.Code V :=
  .cases checkedRound commitment [
    fun _ => .compute checkedRound (.tuple [carried, carried]) .ret,
    fun made =>
      .cases checkedRound held [
        fun _ => rejected checkedRound,
        fun opened =>
          .loop (.tuple [Core.unit, .sequence Core.unit (.literal openings)])
            (.literal openings) Core.unit carried [opened] Core.unit
            (fun going => .item fun opening =>
              .code (openingCheck statics made going opening)) fun _ =>
          .compute checkedRound (.tuple [carried, carried]) .ret] .ret] .ret

/-- What follows the decision under the provider, over what it gives: its output and the state,
and the check of each opening of each handle made against the handle's commitment (the second
slot, the commitment's check); then the output. -/
def checkedAfter (output : Ty) (com opening : Ty) (statics : List Size)
    (handles openings : Nat) {V : Type} (decided : V) : Binders.Code V :=
  .compute output (.project decided 0) fun result =>
  .compute (providerState com opening handles openings) (.project decided 1) fun held =>
  .compute (commitmentsType com handles) (.project held 1) fun commitments =>
  .compute (tableType opening handles openings) (.project held 2) fun table =>
  .compute Core.unit (.tuple []) fun nothing =>
  .loop (.tuple [Core.unit, .sequence Core.unit (.literal handles)]) (.literal handles)
    Core.unit nothing [commitments, table] Core.unit
    (fun carried => .item fun commitment => .item fun opened =>
      .code (handleCheck statics openings carried opened commitment)) fun _ =>
  .ret result

/-- The code of the wrapper of the provider, over a tag, the claim and a proof: the verifier of
the line (the first slot), and then the checks. -/
def providerVerifierCode (naturals : Nat) (output com opening : Ty) (statics : List Size)
    (handles openings : Nat) {V : Type} (tag claim proof : V) : Binders.Code V :=
  .call (decidedType output (providerState com opening handles openings)) 0
    ((List.range naturals).map Size.parameter) [tag, claim, proof]
    (checkedAfter output com opening statics handles openings)

/-- **The wrapper of the provider**: of a tag, the claim and a proof, the verifier of the line
around the hearing and the decision under the provider (its first slot), and then the check of
each opening of each handle made against the handle's commitment (its second slot, the commitment's
check); the decision's output where every check passes, and a rejection otherwise. -/
def providerVerifier (vocabulary : Vocabulary) (naturals : Nat) (claim output : Ty)
    (line check : Signature) (com opening : Ty) (statics : List Size)
    (handles openings : Nat) : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [line, check]
  packages := []
  signature := ⟨naturals, [.bytes, claim, .bytes], output, line.interface.union check.interface⟩
  body := (providerVerifierCode naturals output com opening statics handles openings (V := Nat)
    0 1 2).body 3

end

end QuodLibrary.Provider
