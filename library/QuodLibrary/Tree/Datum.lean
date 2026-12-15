module

public import Quod.Datum.Resolved
public import Quod.Datum.Selection

/-!
# The hash of a binary tree, and the check of a path against a root

A unit for the provider of a binary hash tree: the hash of a leaf and the hash of a node, each
an operation answered by one random function, and the check of a path against a root as code.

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

The unit declares two operations and three functions with no domain condition: whether a
position is below two to a depth, the bit of a position at a level, and the equality of two
digests. No expression of the language computes with a natural that a run gives, so these are
functions.

SKELETON: real for the declarations, the check of a path and its law, with the theory's path
as its theory (`QuodLibrary.Tree.Law`). Owed: the package that provides a kind of oracle
message from the roots and the openings heard, and the reader of deployments that wraps a stage
with it. Both wait for the code that provides a kind of oracle message (owed in
`Quod.Datum.Def`): today's checks give a body a handle only from an operation of its kind that
replies one, the receipt or a send, performed outward, and no expression reads the handle that
a query is asked at.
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

/-- The declarations of the unit, each list in increasing order of keys. -/
def vocabulary (width : Nat) : Vocabulary :=
  ⟨[], [bit, same width, inside], [leafHash width, nodeHash width], []⟩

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

/-- One round of the climb from the leaf, at the level of the rounds done: the bit of the
position there says whether what was computed is the right child, and the node of the two
children is asked. The values in scope are the digest computed, the sibling at the level, and
then those of the body around the climb, where the position is the ninth. -/
def climbRound (width : Nat) : Body :=
  .mk [
    .compute .nat (.natural (.index 0)),
    .compute .bool (.function bit.key noStatics [9, 0]),
    .branch (digest width) .boolean 0 [
      .mk [.op (digest width) (nodeHash width).key noStatics [2, 3]] 0,
      .mk [.op (digest width) (nodeHash width).key noStatics [3, 2]] 0],
    .compute Core.unit (.tuple []),
    .compute (climbItem width) (.tuple [1, 0])] 0

/-- **The check of a path against a root**, at a depth (its one natural) and a type of leaf
(its one family), with leaves written in the format of `profile`: of a root and an opening,
whether the position is below two to the depth and the root recomputed from the bytes of the
leaf and the siblings is the root. Where the position is outside it asks nothing. -/
def pathCheck (profile width : Nat) : Def where
  vocabulary := vocabulary width
  families := [⟨0, .data⟩]
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [digest width, openingType width leafType depthSize], .bool,
    ⟨[(leafHash width).key, (nodeHash width).key], []⟩⟩
  body := .mk [
    .compute .nat (.project 0 0),
    .compute .nat (.natural (.parameter 0)),
    .compute .bool (.function inside.key noStatics [1, 0]),
    .branch .bool .boolean 0 [
      .mk [.compute .bool (.boolean false)] 0,
      .mk [
        .compute leafType (.project 3 1),
        .compute (siblingsType width depthSize) (.project 4 2),
        .compute .bytes (.function Core.formatWrite.key ⟨[.literal profile], [leafType]⟩ [1]),
        .op (digest width) (leafHash width).key noStatics [0],
        .loop (.tuple [digest width, .sequence Core.unit depthSize]) depthSize (digest width) 0
          [2] Core.unit (climbRound width),
        .compute (digest width) (.project 0 0),
        .compute .bool (.function (same width).key noStatics [0, 10])] 0]] 0

/-- The check of a path in hand, at the type of a leaf. -/
def pathCheckAt (profile width : Nat) (leaf : Ty) : Resolved :=
  .mk (pathCheck profile width) 0 [leaf] [] [] []

end

end QuodLibrary.Tree
