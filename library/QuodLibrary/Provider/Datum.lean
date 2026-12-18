module

public import Quod.Datum.Binders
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

/-- Code that rejects, of any type: the exit, and the value of no case read at no arm. -/
def rejected (type : Ty) {V : Type} : Binders.Code V :=
  .exit .reject fun never => .cases type never [] .ret

/-- The body of code that rejects, which reads no value in scope and so is the same in every
scope: for a body written at positions. -/
def rejectedBody (type : Ty) : Body := (rejected type (V := Nat)).body 0

/-! ## The receipt -/

/-- The positions of the commitments other than one. -/
def otherPositions (handles count : Nat) : List Nat := (List.range handles).filter (· != count)

/-- The rank of a position among the positions other than a count. -/
def otherRank (count position : Nat) : Nat := if position < count then position else position - 1

/-- The receipt at a count below the bound, over the table, the commitments and the count of the
state: the commitment heard, the commitment of each other position read from the commitments, the
commitments with the one heard at the count, the handle that the count names, and the next
count. -/
def receiveArm (com : Ty) (handles count : Nat) (kind : KindDecl) (state : Ty) {V : Type}
    (table commitments named : V) : Binders.Code V :=
  .op com Core.receive.key ⟨[], [com]⟩ [] fun heard =>
  .compute (commitmentSlot com) (.inject 1 heard) fun slot =>
  Binders.Code.each
    (fun position => .compute (commitmentSlot com) (.function Core.sequenceGet.key
      ⟨[.literal position, .literal (handles - 1 - position)], [commitmentSlot com]⟩
      [commitments]))
    (otherPositions handles count) fun kept =>
  .compute (commitmentsType com handles) (.sequence ((List.range handles).map fun position =>
    if position = count then slot else kept.getD (otherRank count position) slot)) fun stored =>
  .compute kind.handle (.namedHandle kind.key ⟨[], []⟩ named) fun handle =>
  .compute .nat (.natural (.literal (count + 1))) fun next =>
  .compute state (.tuple [next, stored, table]) fun after =>
  .compute (.tuple [state, kind.handle]) (.tuple [after, handle]) .ret

/-- The receipt past the bound: the commitment heard, and then a rejection, so that the receipt
hears at every count and only what follows the commitment differs. -/
def receivePast (com : Ty) (type : Ty) {V : Type} : Binders.Code V :=
  .op com Core.receive.key ⟨[], [com]⟩ [] fun _ => rejected type

/-- The code of the receipt, over the state: its three parts, and the arm of the count. -/
def receiveCode (com opening : Ty) (handles openings : Nat) (kind : KindDecl) {V : Type}
    (held : V) : Binders.Code V :=
  .compute .nat (.project held 0) fun count =>
  .compute (commitmentsType com handles) (.project held 1) fun commitments =>
  .compute (tableType opening handles openings) (.project held 2) fun table =>
  .natural (.tuple [providerState com opening handles openings, kind.handle]) count
    ((List.range handles).map (fun position =>
        receiveArm com handles position kind (providerState com opening handles openings)
          table commitments count) ++
      [receivePast com (.tuple [providerState com opening handles openings, kind.handle])]) .ret

/-- The body of the receipt: in scope is the state. -/
def receiveBody (com opening : Ty) (handles openings : Nat) (kind : KindDecl) : Body :=
  (receiveCode com opening handles openings kind (V := Nat) 0).body 1

/-! ## The query -/

/-- The result of a round of the search of the openings and of the handles: go on, or the item
found. -/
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

/-- A round of the search of the handles, over the commitment and the index asked, the carried
unit, the openings of the handle and its commitment: where the handle's commitment is the
commitment asked and it holds openings, the search of its openings. -/
def handleRound (same : Key) (item : Ty) (length openings : Nat) {V : Type}
    (root index carried held commitment : V) : Binders.Code V :=
  .cases (found item) commitment [
    fun _ => .compute (found item) (.inject 0 carried) .ret,
    fun made =>
      .compute .bool (.function same ⟨[], []⟩ [made, root]) fun equal =>
      .branch (found item) equal
        (.compute (found item) (.inject 0 carried) .ret)
        (.cases (found item) held [
          fun _ => .compute (found item) (.inject 0 carried) .ret,
          fun opened =>
            .search (.variant [Core.unit, item]) (.literal openings) Core.unit carried [opened]
              item
              (fun going => .item fun opening =>
                .code (openingRound item length index going opening)) fun result =>
            .cases (found item) result [
              fun _ => .compute (found item) (.inject 0 carried) .ret,
              fun answer => .compute (found item) (.inject 1 answer) .ret] .ret] .ret)
        .ret] .ret

/-- The answer at the name of a handle below the bound, over the table, the commitments and the
index asked: the commitment at the name, and the search of the handles for the first with that
commitment whose openings hold the position asked. -/
def queryArm (com : Ty) (same : Key) (item : Ty) (length handles openings name : Nat) {V : Type}
    (table commitments index : V) : Binders.Code V :=
  .compute (commitmentSlot com) (.function Core.sequenceGet.key
    ⟨[.literal name, .literal (handles - 1 - name)], [commitmentSlot com]⟩ [commitments])
    fun slot =>
  .cases item slot [
    fun _ => rejected item,
    fun root =>
      .compute Core.unit (.tuple []) fun nothing =>
      .search (.variant [Core.unit, item]) (.literal handles) Core.unit nothing
        [commitments, table] item
        (fun carried => .item fun commitment => .item fun held =>
          .code (handleRound same item length openings root index carried held commitment))
        fun result =>
      .cases item result [fun _ => rejected item, fun answer => .ret answer] .ret] .ret

/-- The code of the query, over the state, the handle and the index: the name of the handle, the
arm of the name, and the state with the answer. -/
def queryCode (com opening : Ty) (same : Key) (item : Ty) (length handles openings : Nat)
    (state : Ty) {V : Type} (held handle index : V) : Binders.Code V :=
  .compute .nat (.handleName handle) fun name =>
  .compute (commitmentsType com handles) (.project held 1) fun commitments =>
  .compute (tableType opening handles openings) (.project held 2) fun table =>
  .natural item name
    ((List.range handles).map (fun position =>
        queryArm com same item length handles openings position table commitments index) ++
      [rejected item]) fun answer =>
  .compute (.tuple [state, item]) (.tuple [held, answer]) .ret

/-- The body of the query: in scope are the index, the handle and the state. -/
def queryBody (com opening : Ty) (same : Key) (item : Ty) (length handles openings : Nat)
    (state : Ty) : Body :=
  (queryCode com opening same item length handles openings state (V := Nat) 0 1 2).body 3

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

/-- The code of the verdict after the hearing, over the claim and what the hearing gave: the
decision under the provider (the first slot), and then the checks. -/
def providerVerdictCode (naturals : Nat) (output com opening : Ty) (statics : List Size)
    (handles openings : Nat) {V : Type} (claim heard : V) : Binders.Code V :=
  .call (decidedType output (providerState com opening handles openings)) 0
    ((List.range naturals).map Size.parameter) [claim, heard]
    (checkedAfter output com opening statics handles openings)

/-- **The verdict after the hearing**: of the claim and what the hearing under the provider gave,
the decision under the provider (its first slot), and then the check of each opening of each handle
made against the handle's commitment (its second slot), as the wrapper of the provider has them
after the line. -/
def providerVerdict (vocabulary : Vocabulary) (naturals : Nat) (claim transcript output : Ty)
    (deciding check : Signature) (com opening : Ty) (statics : List Size)
    (handles openings : Nat) : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [deciding, check]
  packages := []
  signature := ⟨naturals,
    [claim, heardType transcript (providerState com opening handles openings)], output,
    deciding.interface.union check.interface⟩
  body := (providerVerdictCode naturals output com opening statics handles openings (V := Nat)
    0 1).body 2

end

end QuodLibrary.Provider
