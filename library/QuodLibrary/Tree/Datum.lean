module

public import Quod.Datum.Binders
public import Quod.Datum.Resolved
public import Quod.Datum.Selection

/-!
# The hash of a binary tree, the check of a path, and the provider as code

A unit for the provider of a binary hash tree: the hash of a leaf and the hash of a node, each
an operation answered by one random function, the check of a path against a root as code, and
the code that provides a kind of oracle message from roots and openings heard over a proof.

A digest is `width` bytes, each a natural below 256 (`digest`). The hash of a leaf is asked at
the bytes of the leaf (`leafHash`), so one operation hashes the leaves of every type, in the
format of their type at a profile; the hash of a node is asked at its two children's digests
(`nodeHash`). The two are apart by their operation, so a leaf and a node are never asked at
one input.

An opening of a position is read on the line as one value of its type (`openingType`): the
position, the leaf, and the digests of the siblings along the path, from the leaf up; a
sequence of exactly as many digests as the depth. The check of a path (`pathCheck`) is code of
the vocabulary, at the depth and the type of a leaf: of a root and an opening, whether the
position is below two to the depth and the root recomputed from the leaf and the siblings is
the root. It asks nothing where the position is outside; otherwise it asks the hash of the
leaf's bytes and then, for each level from the leaf up, the hash of the node whose children are
what was computed and the sibling, in the order that the bit of the position at that level
says.

The unit declares two operations and four functions with no domain condition: whether a
position is below two to a depth, the bit of a position at a level, the equality of two
digests, and whether a position opened is a position asked. No expression of the language
computes with a natural that a run gives, so these are functions.

**The kinds served.** The provider serves a kind of fixed vectors (`vectorKind?`): a kind with
no static parameter whose payload is a sequence of a fixed length of items of its answer type,
asked at a position below that length, whose read is the item at the position (the core
function `sequence.item`). Every label of such a kind is the one label of the kind, and its
tree has the depth whose tree holds the length (`depthOf`), a number known where the code is
written. A kind whose length is a static parameter has labels of many depths, and that depth is
no size of the language; such a kind is not served.

**The packages** (`receiptPackage`, `answerPackage`). Their state is the count of the handles
made, the root of each of at most `handles` handles, and the openings of each
(`providerState`). The receipt hears a root through the line's `receive` and replies the handle
that the count names; past `handles` handles it hears the root and then rejects, so that it hears
at every count. It is the one package that makes
handles. The answers read the name of the handle that a query is asked through and the root at
that name, and answer the leaf of the first opening at the position asked among the openings of
the first handle with that root that holds one, as the theory's table does
(`Demonstrandum.Provider.tree`); where none does, or the name holds no root, they reject. They
ask nothing outward and make no handle. The receipt fills the package of a hearing, which may
hear, and the answers that of a decision, which may only ask queries.

**The hearing and the decision** (`providerHearing`, `providerDecision`). The hearing runs a
stage's hearer under the receipt, from no handle, and then hears `openings` openings for each
handle made, in the order of the handles, each as one value of the opening's type. The decision
runs a stage's decision under the answers from the state that the hearing gives, so its queries
are answered from the openings heard. Both fill the slots of the line's wrapper, which asks
nothing of the tree's hash there: the hearing may only hear and draw, and the decision may only
ask queries.

**The check** (`providerVerifier`). The wrapper of the tree holds the line's verifier as its
first slot and the check of a path as its second: it runs the verifier of the line, and then
checks each opening of each handle against the handle's root, rejecting where one fails; where
all pass it gives the decision's output. A decision run on openings that a check then refuses
gives no output: the run rejects.

SKELETON: real for the declarations, the check of a path and its law, with the theory's path
as its theory (`QuodLibrary.Tree.Law`), and the code of the provider. Owed: the prover's side,
the sender that names a message by the receipt's count and opens what the decision's run asks.
-/

namespace QuodLibrary.Tree

open Quod.Datum

@[expose] public section

/-- No static argument. -/
def noStatics : StaticArgs := ⟨[], []⟩

/-- A function of the unit, with no static parameter and no domain condition. -/
def function (key : Key) (parameters : List Ty) (result : Ty) : FunctionDecl :=
  ⟨key, ⟨0, []⟩, parameters, result, false, false⟩

/-- A digest: `width` bytes, each a natural below 256. -/
def digest (width : Nat) : Ty := .sequence (.bounded (.literal 256)) (.literal width)

/-- The hash of a leaf, asked at its bytes. -/
def leafHash (width : Nat) : OperationDecl :=
  ⟨.declared key% "tree.leaf", ⟨0, []⟩, [.bytes], digest width⟩

/-- The hash of a node, asked at the digests of its two children, the left first. -/
def nodeHash (width : Nat) : OperationDecl :=
  ⟨.declared key% "tree.node", ⟨0, []⟩, [digest width, digest width], digest width⟩

/-- Whether a position is below two to a depth: of the position and the depth. -/
def inside : FunctionDecl := function key% "tree.inside" [.nat, .nat] .bool

/-- The bit of a position at a level, the level of the leaves zero: of the position and the
level. -/
def bit : FunctionDecl := function key% "tree.bit" [.nat, .nat] .bool

/-- Whether two digests are the same. -/
def same (width : Nat) : FunctionDecl :=
  function key% "digest.eq" [digest width, digest width] .bool

/-- Whether a position opened is a position asked below a length: of the natural that an
opening gives and the position. Its natural is the length. -/
def opened : FunctionDecl :=
  ⟨key% "tree.opened", ⟨1, []⟩, [.nat, .bounded (.parameter 0)], .bool, false, false⟩

/-- The declarations of the unit, each list in increasing order of keys. -/
def vocabulary (width : Nat) : Vocabulary :=
  ⟨[], [bit, same width, inside, opened], [leafHash width, nodeHash width], []⟩

def declarations (width : Nat) : UnitData :=
  ⟨⟨key% "tree", 1⟩, vocabulary width, vocabulary width⟩

/-- The port of the hash of a leaf: the operation, asked at the bytes of a leaf. -/
def leafPort (width : Nat) : PortName :=
  ⟨(declarations width).name, (leafHash width).key, key% "tree.leaf.bytes"⟩

/-- The port of the hash of a node: the operation, asked at two digests. -/
def nodePort (width : Nat) : PortName :=
  ⟨(declarations width).name, (nodeHash width).key, key% "tree.node.children"⟩

/-! ## An opening, and the check of a path -/

/-- The digests of the siblings along a path, from the leaf up: a sequence of `depth`
digests. -/
def siblingsType (width : Nat) (depth : Size) : Ty := .sequence (digest width) depth

/-- An opening of a position of a tree of a depth with leaves of a type: the position, the
leaf, and the digests of the siblings along its path, from the leaf up. -/
def openingType (width : Nat) (leaf : Ty) (depth : Size) : Ty :=
  .tuple [.nat, leaf, siblingsType width depth]

/-- The type of a leaf in the check of a path: its one family. -/
def leafType : Ty := .parameter 0 []

/-- The depth in the check of a path: its one natural. -/
def depthSize : Size := .parameter 0

/-- What a round of the climb gives: the digest one level up, and no item. -/
def climbItem (width : Nat) : Ty := .tuple [digest width, Core.unit]

/-- One round of the climb from the leaf, at the level of the rounds done, over the position of
the opening, the digest computed and the sibling at the level: the bit of the position there
says whether what was computed is the right child, and the node of the two children is asked. -/
def climbCode (width : Nat) {V : Type} (position computed sibling : V) : Binders.Code V :=
  .compute .nat (.natural (.index 0)) fun level =>
  .compute .bool (.function bit.key noStatics [position, level]) fun side =>
  .branch (digest width) side
    (.op (digest width) (nodeHash width).key noStatics [computed, sibling] .ret)
    (.op (digest width) (nodeHash width).key noStatics [sibling, computed] .ret) fun next =>
  .compute Core.unit (.tuple []) fun nothing =>
  .compute (climbItem width) (.tuple [next, nothing]) .ret

/-- The code of the check of a path, over a root and an opening: where the position is inside,
the hash of the leaf's bytes, the climb over the siblings, and the comparison with the root. -/
def pathCode (profile width : Nat) {V : Type} (root opening : V) : Binders.Code V :=
  .compute .nat (.project opening 0) fun position =>
  .compute .nat (.natural (.parameter 0)) fun depth =>
  .compute .bool (.function inside.key noStatics [position, depth]) fun within =>
  .branch .bool within
    (.compute .bool (.boolean false) .ret)
    (.compute leafType (.project opening 1) fun leaf =>
      .compute (siblingsType width depthSize) (.project opening 2) fun siblings =>
      .compute .bytes
        (.function Core.formatWrite.key ⟨[.literal profile], [leafType]⟩ [leaf]) fun bytes =>
      .op (digest width) (leafHash width).key noStatics [bytes] fun start =>
      .loop (.tuple [digest width, .sequence Core.unit depthSize]) depthSize (digest width)
        start [siblings] Core.unit
        (fun computed => .item fun sibling => .code (climbCode width position computed sibling))
        fun climbed =>
      .compute (digest width) (.project climbed 0) fun top =>
      .compute .bool (.function (same width).key noStatics [top, root]) .ret)
    .ret

/-- **The check of a path against a root**, at a depth (its one natural) and a type of leaf
(its one family), with leaves written in the format of `profile`: of a root and an opening,
whether the position is below two to the depth and the root recomputed from the bytes of the
leaf and the siblings is the root. Where the position is outside it asks nothing. Its body is
the code with binders (`pathCode`) at the levels of its two parameters. -/
def pathCheck (profile width : Nat) : Def where
  vocabulary := vocabulary width
  families := [⟨0, .data⟩]
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [digest width, openingType width leafType depthSize], .bool,
    ⟨[(leafHash width).key, (nodeHash width).key], []⟩⟩
  body := (pathCode profile width (V := Nat) 0 1).body 2

/-- The check of a path in hand, at the type of a leaf. -/
def pathCheckAt (profile width : Nat) (leaf : Ty) : Resolved :=
  .mk (pathCheck profile width) 0 [leaf] [] [] []

/-! ## The kinds served -/

/-- The key of the provider of a binary hash tree in a deployment. -/
def providerKey : Key := key% "tree"

/-- The key of the class of the queries of the tree's hash, named by a deployment. -/
def hashKey : Key := key% "hash"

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

/-- The depth of the tree of a vector of a length: the least depth whose tree holds it. -/
def depthOf (length : Nat) : Nat :=
  if length ≤ 1 then 0 else (length - 1).log2 + 1

/-! ## The state of the package -/

/-- The root of a handle, or none where the handle has not been made. -/
def rootSlot (width : Nat) : Ty := .variant [Core.unit, digest width]

/-- The roots of at most `handles` handles. -/
def rootsType (width handles : Nat) : Ty := .sequence (rootSlot width) (.literal handles)

/-- An opening heard, at the type of the leaves and the depth. -/
def openedType (width : Nat) (item : Ty) (depth : Nat) : Ty :=
  openingType width item (.literal depth)

/-- The openings of a handle, or none where the handle has not been made. -/
def openingsSlot (width : Nat) (item : Ty) (depth openings : Nat) : Ty :=
  .variant [Core.unit, .sequence (openedType width item depth) (.literal openings)]

/-- The openings of at most `handles` handles. -/
def tableType (width : Nat) (item : Ty) (depth handles openings : Nat) : Ty :=
  .sequence (openingsSlot width item depth openings) (.literal handles)

/-- The state of the package: the count of the handles made, their roots and their openings. -/
def providerState (width : Nat) (item : Ty) (depth handles openings : Nat) : Ty :=
  .tuple [.nat, rootsType width handles, tableType width item depth handles openings]

/-- A body that rejects, of any type. -/
def rejected (type : Ty) : Body := .mk [.exit .reject, .branch type .variant 0 []] 0

/-! ## The receipt -/

/-- The positions of the roots other than one. -/
def otherPositions (handles count : Nat) : List Nat := (List.range handles).filter (· != count)

/-- The receipt at a count below the bound: the root heard, the roots with it at the count, the
handle that the count names, and the next count. In scope are the table, the roots, the count
and the state. -/
def receiveArm (width handles count : Nat) (kind : KindDecl) (state : Ty) : Body :=
  let others := otherPositions handles count
  let kept := others.length
  .mk ([
    .op (digest width) Core.receive.key ⟨[], [digest width]⟩ [],
    .compute (rootSlot width) (.inject 1 0)] ++
    others.zipIdx.map (fun (position, rank) =>
      .compute (rootSlot width) (.function Core.sequenceGet.key
        ⟨[.literal position, .literal (handles - 1 - position)], [rootSlot width]⟩
        [3 + rank])) ++ [
    .compute (rootsType width handles) (.sequence ((List.range handles).map fun position =>
      if position = count then kept
      else kept - 1 - (if position < count then position else position - 1))),
    .compute kind.handle (.namedHandle kind.key ⟨[], []⟩ (kept + 5)),
    .compute .nat (.natural (.literal (count + 1))),
    .compute state (.tuple [0, 2, kept + 5]),
    .compute (.tuple [state, kind.handle]) (.tuple [0, 2])]) 0

/-- The receipt past the bound: the root heard, and then a rejection, so that the receipt hears at
every count and only what follows the root differs. -/
def receivePast (width : Nat) (type : Ty) : Body :=
  .mk [.op (digest width) Core.receive.key ⟨[], [digest width]⟩ [], .exit .reject,
    .branch type .variant 0 []] 0

/-- The body of the receipt: in scope is the state. -/
def receiveBody (width : Nat) (item : Ty) (depth handles openings : Nat) (kind : KindDecl) :
    Body :=
  let state := providerState width item depth handles openings
  .mk [
    .compute .nat (.project 0 0),
    .compute (rootsType width handles) (.project 1 1),
    .compute (tableType width item depth handles openings) (.project 2 2),
    .branch (.tuple [state, kind.handle]) .natural 2
      ((List.range handles).map (fun count => receiveArm width handles count kind state) ++
        [receivePast width (.tuple [state, kind.handle])])] 0

/-! ## The query -/

/-- The result of a round of the search of the openings and of the handles: go on, or the leaf
found. -/
def found (item : Ty) : Ty := .variant [Core.unit, item]

/-- A round of the search of a handle's openings: the leaf of the opening where its position is
the one asked. In scope are the carried unit, the opening, and then the body around the search,
where the index asked is at `index`. -/
def openingRound (item : Ty) (length index : Nat) : Body :=
  .mk [
    .compute .nat (.project 1 0),
    .compute .bool (.function opened.key ⟨[.literal length], []⟩ [0, index + 1]),
    .branch (found item) .boolean 0 [
      .mk [.compute (found item) (.inject 0 2)] 0,
      .mk [.compute item (.project 3 1), .compute (found item) (.inject 1 0)] 0]] 0

/-- A round of the search of the handles: where the handle's root is the root asked and it
holds openings, the search of its openings. In scope are the carried unit, the openings of the
handle, its root, and then the body around the search, where the root asked is at `root` and
the index asked at `index`. -/
def handleRound (width : Nat) (item : Ty) (length openings root index : Nat) : Body :=
  .mk [
    .branch (found item) .variant 2 [
      .mk [.compute (found item) (.inject 0 1)] 0,
      .mk [
        .compute .bool (.function (same width).key ⟨[], []⟩ [0, root + 4]),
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

/-- The answer at the name of a handle below the bound: the root at the name, and the search
of the handles for the first with that root whose openings hold the position asked. In scope
are the table, the roots, the name, the index, the handle and the state. -/
def queryArm (width : Nat) (item : Ty) (length handles openings name : Nat) : Body :=
  .mk [
    .compute (rootSlot width) (.function Core.sequenceGet.key
      ⟨[.literal name, .literal (handles - 1 - name)], [rootSlot width]⟩ [1]),
    .branch item .variant 0 [
      rejected item,
      .mk [
        .compute Core.unit (.tuple []),
        .search (.variant [Core.unit, item]) (.literal handles) Core.unit 0 [4, 3] item
          (handleRound width item length openings 1 6),
        .branch item .variant 0 [rejected item, .mk [] 0]] 0]] 0

/-- The body of the query: in scope are the index, the handle and the state. -/
def queryBody (width : Nat) (item : Ty) (depth length handles openings : Nat) (state : Ty) :
    Body :=
  .mk [
    .compute .nat (.handleName 1),
    .compute (rootsType width handles) (.project 3 1),
    .compute (tableType width item depth handles openings) (.project 4 2),
    .branch item .natural 2
      ((List.range handles).map (queryArm width item length handles openings) ++
        [rejected item]),
    .compute (.tuple [state, item]) (.tuple [6, 0])] 0

/-! ## The package -/

/-- The vocabulary of the package: the description's types, the tree's functions and
operations, and the kind. -/
def providerVocabulary (types : List TypeDecl) (width : Nat) (kind : KindDecl) : Vocabulary :=
  ⟨types, (vocabulary width).functions, (vocabulary width).operations, [kind]⟩

/-- **The receipt of the provider** at a kind of fixed vectors of items of type `item`, at most
`handles` handles with `openings` openings each, over trees of `depth`: it hears a root through
the line and replies the handle that the count names. It makes handles. -/
def receiptPackage (types : List TypeDecl) (width handles openings : Nat) (kind : KindDecl)
    (item : Ty) (depth : Nat) : Package where
  vocabulary := providerVocabulary types width kind
  families := []
  interfaces := []
  slots := []
  packages := []
  naturals := 0
  parameters := []
  state := providerState width item depth handles openings
  uses := ⟨[Core.receive.key], []⟩
  operations := [(.ofKind kind.key .receive, receiveBody width item depth handles openings kind)]

/-- **The answers of the provider** at the same kind, bounds and depth, and at the kind's length:
the query answers from the openings heard. It asks nothing outward and makes no handle. -/
def answerPackage (types : List TypeDecl) (width handles openings : Nat) (kind : KindDecl)
    (item : Ty) (length depth : Nat) : Package where
  vocabulary := providerVocabulary types width kind
  families := []
  interfaces := []
  slots := []
  packages := []
  naturals := 0
  parameters := []
  state := providerState width item depth handles openings
  uses := ⟨[], []⟩
  operations := [(.ofKind kind.key .query,
    queryBody width item depth length handles openings
      (providerState width item depth handles openings))]

/-! ## The hearing and the decision -/

/-- What the hearing gives: the transcript of the stage's hearer and the state of the package,
with the openings heard. -/
def heardType (transcript state : Ty) : Ty := .tuple [transcript, state]

/-- What the decision gives: the decision's output and the state of the package. -/
def decidedType (output state : Ty) : Ty := .tuple [output, state]

/-- The openings heard where `count` handles were made: `openings` openings of each, in the order
of the handles, and the table of them, none past the count. In scope are the roots, the count,
the state, the transcript and the rest of the hearing. -/
def openingsArm (width : Nat) (item : Ty) (depth handles openings count : Nat) : Body :=
  let opening := openedType width item depth
  let slot := openingsSlot width item depth openings
  let received := count * openings
  .mk ((List.range received).map (fun _ => .op opening Core.receive.key ⟨[], [opening]⟩ []) ++
    (List.range count).map (fun handle =>
      .compute (.sequence opening (.literal openings)) (.sequence
        ((List.range openings).map fun position =>
          received - 1 - (handle * openings + position) + handle))) ++
    (List.range count).map (fun _ => .compute slot (.inject 1 (count - 1))) ++ [
    .compute Core.unit (.tuple []),
    .compute slot (.inject 0 0),
    .compute (tableType width item depth handles openings) (.sequence
      ((List.range handles).map fun handle => if handle < count then count - handle + 1 else 0))])
    0

/-- **The hearing under the provider**: of the claim, the stage's hearer (its one slot) run under
the receipt (its one package) from no handle, and then the openings of each handle made, heard
through the line. It may only hear and draw. -/
def providerHearing (vocabulary : Vocabulary) (naturals : Nat) (claim transcript : Ty)
    (hearer : Signature) (package : PackageSignature) (width : Nat) (item : Ty)
    (depth handles openings : Nat) : Def :=
  let state := providerState width item depth handles openings
  let table := tableType width item depth handles openings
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
      .compute (rootSlot width) (.inject 0 0),
      .compute (openingsSlot width item depth openings) (.inject 0 1),
      .compute (rootsType width handles) (.sequence (List.replicate handles 1)),
      .compute table (.sequence (List.replicate handles 1)),
      .compute state (.tuple [5, 1, 0]),
      .run (.tuple [transcript, state])
        (.mk [.call transcript 0 ((List.range naturals).map Size.parameter) [7]] 0) 0 [] [] 0,
      .compute transcript (.project 0 0),
      .compute state (.project 1 1),
      .compute .nat (.project 0 0),
      .compute (rootsType width handles) (.project 1 1),
      .branch table .natural 1
        ((List.range (handles + 1)).map (openingsArm width item depth handles openings) ++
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

/-- A round of the check of a handle's openings: the check of a path (the second slot) at the
depth, of the root and the opening, rejecting where it fails. In scope are the carried unit,
the opening, the openings and the root. -/
def openingCheck (depth : Nat) : Body :=
  .mk [
    .call .bool 1 [.literal depth] [3, 1],
    .branch checkedRound .boolean 0 [rejected checkedRound,
      .mk [.compute checkedRound (.tuple [1, 1])] 0]] 0

/-- A round of the check of the handles: where the handle was made, each of its openings checked
against its root. In scope are the carried unit, the openings of the handle and its root. -/
def handleCheck (depth openings : Nat) : Body :=
  .mk [
    .branch checkedRound .variant 2 [
      .mk [.compute checkedRound (.tuple [1, 1])] 0,
      .mk [
        .branch checkedRound .variant 2 [
          rejected checkedRound,
          .mk [
            .loop (.tuple [Core.unit, .sequence Core.unit (.literal openings)])
              (.literal openings) Core.unit 2 [0] Core.unit (openingCheck depth),
            .compute checkedRound (.tuple [3, 3])] 0]] 0]] 0

/-- What follows the decision under the provider, from what it gives: its output and the state,
and the check of each opening of each handle made against the handle's root (the second slot,
the check of a path); the output is the fifth value from the last. -/
def checkedAfter (output : Ty) (width : Nat) (item : Ty) (depth handles openings : Nat) :
    List Statement :=
  let state := providerState width item depth handles openings
  [.compute output (.project 0 0),
    .compute state (.project 1 1),
    .compute (rootsType width handles) (.project 0 1),
    .compute (tableType width item depth handles openings) (.project 1 2),
    .compute Core.unit (.tuple []),
    .loop (.tuple [Core.unit, .sequence Core.unit (.literal handles)]) (.literal handles)
      Core.unit 0 [2, 1] Core.unit (handleCheck depth openings)]

/-- **The wrapper of the provider**: of a tag, the claim and a proof, the verifier of the line
around the hearing and the decision under the provider (its first slot), and then the check of
each opening of each handle made against the handle's root (its second slot, the check of a
path); the decision's output where every check passes, and a rejection otherwise. -/
def providerVerifier (vocabulary : Vocabulary) (naturals : Nat) (claim output : Ty)
    (line check : Signature) (width : Nat) (item : Ty) (depth handles openings : Nat) : Def :=
  let state := providerState width item depth handles openings
  { vocabulary := vocabulary
    families := []
    interfaces := []
    slots := [line, check]
    packages := []
    signature := ⟨naturals, [.bytes, claim, .bytes], output, line.interface.union check.interface⟩
    body := .mk (.call (decidedType output state) 0 ((List.range naturals).map Size.parameter)
      [2, 1, 0] :: checkedAfter output width item depth handles openings) 5 }

/-- **The verdict after the hearing**: of the claim and what the hearing under the provider gave,
the decision under the provider (its first slot), and then the check of each opening of each
handle made against the handle's root (its second slot), as the wrapper of the provider has them
after the line. -/
def providerVerdict (vocabulary : Vocabulary) (naturals : Nat) (claim transcript output : Ty)
    (deciding check : Signature) (width : Nat) (item : Ty) (depth handles openings : Nat) : Def :=
  let state := providerState width item depth handles openings
  { vocabulary := vocabulary
    families := []
    interfaces := []
    slots := [deciding, check]
    packages := []
    signature := ⟨naturals, [claim, heardType transcript state], output,
      deciding.interface.union check.interface⟩
    body := .mk (.call (decidedType output state) 0 ((List.range naturals).map Size.parameter)
      [1, 0] :: checkedAfter output width item depth handles openings) 5 }

end

end QuodLibrary.Tree
