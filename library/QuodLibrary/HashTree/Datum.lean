module

public import Quod.Datum.Commitment
public import QuodLibrary.Digest.Datum

/-!
# The binary hash tree as a commitment: its declarations and its check

A digest is `width` bytes (`QuodLibrary.Digest.digest`). The hash of a leaf is asked at the bytes of
the leaf (`leafHash`), and the hash of a node at its two children's digests (`nodeHash`). The unit
declares the two operations, and the type of a digest that is said with its two functions (`names`,
`vocabulary`). All are declared under the key of the use (`Key.within`), as `codeword/tree.leaf` for
the use `codeword`, so two trees of two widths are two uses in one vocabulary. One round of the
climb from a leaf asks the node of what was computed and the sibling, in the order that the side
says (`climbCode`).

The tree commits to a kind of vectors whose length is `c * 2 ^ e` over the kind's naturals: its
layout (`layout?`) is the depth `clog c + e` and the leaves past the length. Everything is
written over the naturals of the kind, so one text serves every size, and nothing has a
statement for each level, opening or handle. The commitment is the root. The evidence of an
occurrence is the siblings of its index, from the leaf up, and its check climbs from the hash of the
answer to the root (`checkCode`); the position is the index asked, so no position is read. `code` is
what a verifier has of the tree at a layout, `shape?` the layout of a kind that the tree serves, and
`code?` the code at a kind, given the bytes of a digest. What a prover runs of the tree is apart
(`QuodLibrary.HashTree.Prover.Datum`).

**What is said is packed and what is hashed is bytes.** The commitment and each sibling are packed.
The check gets the bytes of each sibling where it climbs, and compares two packed digests at its
end.

The record of the unit (`record`) is what a text names and a deployment uses: a use gives the bytes
of a digest, and the function that computes both hashes. Its meaning is a function of Lean elsewhere
(`QuodLibrary.HashTree.Unit`), and the record has the digest of its term.

SKELETON: real.
-/

namespace QuodLibrary.HashTree

open Quod.Datum
open QuodLibrary.Digest (Names digest noStatics)

@[expose] public section

/-! ## The declarations and the climb -/

/-- The hash of a leaf, asked at its bytes, under the key of the use. -/
def leafHash (use : Key) (width : Nat) : OperationDecl :=
  ⟨.declared (Key.within use key% "tree.leaf"), ⟨0, []⟩, [.bytes], digest width⟩

/-- The hash of a node, asked at the digests of its two children, the left first, under the key
of the use. What it is asked at has the format of two sequences of naturals, in which a byte from
128 up takes two, so it hashes about half as many bytes again as the two digests have. -/
def nodeHash (use : Key) (width : Nat) : OperationDecl :=
  ⟨.declared (Key.within use key% "tree.node"), ⟨0, []⟩, [digest width, digest width], digest width⟩

/-- The names of the type of a digest that is said and of its two functions, under the key of the
use. -/
def names (use : Key) : Names :=
  .within use key% "tree.digest" key% "tree.pack" key% "tree.unpack"

/-- The declarations of the unit, in increasing order of keys. -/
def vocabulary (use : Key) (width : Nat) : Vocabulary :=
  ⟨[(names use).declared], (names use).functions width, [leafHash use width, nodeHash use width],
    []⟩

/-- The declarations that the unit owns at the key of a use: the type of a digest that is said, its
two functions and the two hashes. -/
def declarations (use : Key) (width : Nat) : UnitData :=
  ⟨⟨Key.within use key% "tree", 1⟩, vocabulary use width, vocabulary use width⟩

/-- The digests of the siblings along a path as they are said, from the leaf up: a sequence of
`depth` digests. -/
def siblingsType (use : Key) (depth : Size) : Ty := .sequence (names use).said depth

/-- What a round of the climb gives: the digest one level up, and no item. -/
def climbItem (width : Nat) : Ty := .tuple [digest width, Core.unit]

/-- The sides of a path, from the leaf up: at each level, whether what was computed below is
the right child. They are the bits of the position, the lowest first. -/
def sidesType (depth : Size) : Ty := .sequence .bool depth

/-- One round of the climb from the leaf, over the digest computed, the sibling at the level
and the side there: the side says whether what was computed is the right child, and the node of
the two children is asked. -/
def climbCode (use : Key) (width : Nat) {V : Type} (computed sibling side : V) : Binders.Code V :=
  .branch (digest width) side
    (.op (digest width) (nodeHash use width).key noStatics [computed, sibling] .ret)
    (.op (digest width) (nodeHash use width).key noStatics [sibling, computed] .ret) fun next =>
  .compute Core.unit (.tuple []) fun nothing =>
  .compute (climbItem width) (.tuple [next, nothing]) .ret

/-! ## The layout by length -/

/-- The least exponent of two whose power is at least a natural. -/
def leastExponent (value : Nat) : Nat := if value ≤ 1 then 0 else (value - 1).log2 + 1

/-- **The layout of a length** `c * 2 ^ e`: the depth `clog c + e` and the leaves past the length,
`(2 ^ clog c - c) * 2 ^ e`, both sizes. None at zero and at a length of another form. -/
structure Layout where
  /-- The length laid out. -/
  length : Size
  /-- The depth of the tree. -/
  depth : Size
  /-- The leaves past the length. -/
  pad : Size
  deriving DecidableEq

/-- The layout of a length of the form `c * 2 ^ e`, at a literal `c` and an exponent `e`. -/
def layout? (length : Size) : Option Layout :=
  match length with
  | .mk [.mk coefficient [] exponent] =>
    if coefficient = 0 then none
    else
      let more := leastExponent coefficient
      some ⟨length, (Size.literal more).add exponent,
        (Size.literal (2 ^ more - coefficient)).mul (Size.two exponent)⟩
  | _ => none

/-- Whether the parts of a layout add up, as data: what the code's types need. -/
def Layout.fits (layout : Layout) : Bool :=
  layout.length.add layout.pad == Size.two layout.depth

/-! ## The code of the tree -/

/-- The check of one occurrence: the position is the index asked, so no position is read. The
digest that the climb ends at is packed, and compared with the root as it was said. -/
def checkCode (use : Key) (profile width : Nat) (item : Ty) (layout : Layout) {V : Type}
    (root index answer siblings : V) : Binders.Code V :=
  .compute (.bounded (Size.two layout.depth))
    (.function Core.boundedLeft.key ⟨[layout.length, layout.pad], []⟩ [index]) fun leaf =>
  .compute (sidesType layout.depth) (.function Core.boundedBits.key ⟨[layout.depth], []⟩ [leaf])
    fun sides =>
  .compute .bytes (.function Core.formatWrite.key ⟨[.literal profile], [item]⟩ [answer])
    fun bytes =>
  .op (digest width) (leafHash use width).key noStatics [bytes] fun start =>
  .loop (.tuple [digest width, .sequence Core.unit layout.depth]) layout.depth (digest width)
    start [siblings, sides] Core.unit
    (fun computed => .item fun said => .item fun side => .code (
      .compute (digest width) (.function (names use).unpack noStatics [said]) fun sibling =>
      climbCode use width computed sibling side)) fun climbed =>
  .compute (digest width) (.project climbed 0) fun top =>
  .compute (names use).said (.function (names use).pack noStatics [top]) fun found =>
  .compute .bool (.function Core.dataEq.key ⟨[], [(names use).said]⟩ [found, root]) .ret

/-- What the check asks, and the commitment: the hash of a leaf and the hash of a node. -/
def asks (use : Key) (width : Nat) : Interface :=
  ⟨[(leafHash use width).key, (nodeHash use width).key], []⟩

/-- The vocabulary of the tree's code: the unit's declarations, with the primitive types that the
item names. -/
abbrev space (use : Key) (width : Nat) (types : List TypeDecl) : Vocabulary :=
  Digest.joined (vocabulary use width) types []

/-- **What a verifier has of the tree as a commitment to a kind of vectors**, at a layout of its
length. `types` are the primitive types that the item names. -/
def code (use : Key) (profile width : Nat) (types : List TypeDecl) (kind : KindDecl)
    (layout : Layout) : CommitmentCode :=
  let vocabulary := space use width types
  let naturals := kind.statics.naturals
  { vocabulary
    setup := Core.unit
    com := (names use).said
    evidence := siblingsType use layout.depth
    check := Resolved.closed vocabulary naturals
      [Core.unit, (names use).said, kind.index, kind.answer, siblingsType use layout.depth] .bool
      (asks use width)
      ((checkCode use profile width kind.answer layout (V := Nat) 1 2 3 4).body 5) }

/-- The layout of a kind that the tree serves: its payload is a sequence of its answer type at a
length with a layout, its index a position there, its read the item. The kind may have naturals. -/
def shape? (kind : KindDecl) : Option Layout :=
  match kind.payload with
  | .sequence item length =>
    if kind.statics.types.isEmpty && item == kind.answer.lift 2 0 &&
        kind.index == .bounded length &&
        kind.read == Core.sequenceItem.key && kind.readArgs == ⟨[length], [kind.answer]⟩ then
      layout? length
    else none
  | _ => none

/-- **What a verifier has of the tree at a kind**, given the bytes of a digest; none where the tree
does not serve the kind. -/
def code? (use : Key) (profile : Nat) (arguments : List Nat) (types : List TypeDecl)
    (_ : List FunctionDecl) (kind : KindDecl) : Option CommitmentCode :=
  match arguments, shape? kind with
  | [width], some layout => if layout.fits then some (code use profile width types kind layout)
    else none
  | _, _ => none

/-- The class of the queries of the two hashes. -/
def hashClass : Key := key% "queries"

/-- **The record of the unit.** It does not take digests of no bytes, which are all the same. -/
def record : UnitRecord where
  name := ⟨key% "tree", 1⟩
  part := .commitment
  opens := [.bytes]
  settings := [key% "digest"]
  classes := [hashClass]
  declares := fun use arguments _ =>
    match arguments with
    | [width] => if width = 0 then none else some (declarations use width)
    | _ => none
  meaning := 0x98d4c0e907769cc8cbbb5f46c277651fa67f67745d23dc09b9a1cb34d9f1853d

end

end QuodLibrary.HashTree
