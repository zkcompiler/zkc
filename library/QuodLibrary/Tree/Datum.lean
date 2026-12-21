module

public import Quod.Datum.Binders
public import QuodLibrary.Provider.Datum

/-!
# The hash of a binary tree, the check of a path, and the tree as a commitment

A unit for the provider of a binary hash tree: the hash of a leaf and the hash of a node, each
an operation answered by one random function, the check of a path against a root as code, and
what the provider's code reads of the tree as a commitment.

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

The unit declares two operations and five functions with no domain condition: whether a
position is below two to a depth, the bit of a position at a level, and the equality of two
digests, which the check of a path reads (`vocabulary`); and the place of a sibling at a level
of the path of a position and a position below a bound as a natural, which the prover's
programs read (`QuodLibrary.Tree.Prover.Datum`). No expression of the language computes with a
natural that a run gives, so these are functions. Whether a position opened is a position asked
is the core's comparison of a natural with a position (`Core.boundedIs`).

**The tree as a commitment** (`treeCode`). The provider's code is written once over a
commitment's code (`QuodLibrary.Provider.Datum`). The tree's is: a digest as the commitment; an
opening at the depth whose tree holds the kind's length (`depthOf`), a number known where the
code is written; the equality of two digests; and the check of a path at that depth.

SKELETON: real for the declarations, the check of a path and its law, with the theory's path
as its theory (`QuodLibrary.Tree.Law`), and the tree's code.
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

/-- The place of a sibling on a path, the level of the leaves zero: of a position and a level,
the place, among the digests of that level, of the node beside the one that the path of the
position passes through there. -/
def siblingPlace : FunctionDecl := function key% "tree.sibling" [.nat, .nat] .nat

/-- A position below a bound as a natural, its one natural the bound: of the position, the
natural that it is. -/
def positionNatural : FunctionDecl :=
  ⟨key% "tree.position", ⟨1, []⟩, [.bounded (.parameter 0)], .nat, false, false⟩

/-- The declarations that the check of a path and the tree as a commitment read, each list in
increasing order of keys: the unit's, without the two functions of the prover's programs. -/
def vocabulary (width : Nat) : Vocabulary :=
  ⟨[], [bit, same width, inside], [leafHash width, nodeHash width], []⟩

/-- The declarations of the unit, each list in increasing order of keys: those that the check of
a path reads, and the place of a sibling and the natural of a position, which the prover's
programs read (`QuodLibrary.Tree.Prover.Datum`). -/
def unitVocabulary (width : Nat) : Vocabulary :=
  ⟨[], [bit, same width, inside, siblingPlace, positionNatural],
    [leafHash width, nodeHash width], []⟩

/-- The record of the unit's declarations: its name and version, and the unit's declarations
(`unitVocabulary`) as its fragment and as what it owns. -/
def declarations (width : Nat) : UnitData :=
  ⟨⟨key% "tree", 1⟩, unitVocabulary width, unitVocabulary width⟩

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

/-! ## The keys of a deployment, and the depth -/

/-- The key of the provider of a binary hash tree in a deployment. -/
def providerKey : Key := key% "tree"

/-- The key of the class of the queries of the tree's hash, named by a deployment. -/
def hashKey : Key := key% "hash"

/-- The depth of the tree of a vector of a length: the least depth whose tree holds it. -/
def depthOf (length : Nat) : Nat :=
  if length ≤ 1 then 0 else (length - 1).log2 + 1

/-! ## The tree as a commitment -/

/-- An opening heard, at the type of the leaves and the depth. -/
def openedType (width : Nat) (item : Ty) (depth : Nat) : Ty :=
  openingType width item (.literal depth)

/-- **The code of the binary hash tree** at a profile, a width of a digest, and a kind of fixed
vectors of an item and a length: a digest, an opening at the depth of the length, the equality
of two digests, and the check of a path at that depth. -/
def treeCode (profile width : Nat) (item : Ty) (length : Nat) : Provider.CommitmentCode where
  com := digest width
  opening := openedType width item (depthOf length)
  statics := [.literal (depthOf length)]
  vocabulary := vocabulary width
  check := pathCheckAt profile width item

end

end QuodLibrary.Tree
