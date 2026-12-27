module

public import QuodLibrary.HashTree.Datum

/-!
# What a prover runs of the binary hash tree

The tree commits to a sequence by its root (`commitCode`): the leaves, each item hashed and one
empty leaf repeated past the length, then one loop over the levels. What is kept is every level but
the root (`keptType`). The evidence of an occurrence is the siblings of its index, from the leaf up
(`presentCode`). `committing` is the two programs at a layout, beside the code that a verifier has
(`QuodLibrary.HashTree.code`), and `committing?` gives them at each kind where `code?` gives that
code.

What is hashed and kept is bytes: the commitment packs the root at its end and the presentation
packs each sibling.
-/

namespace QuodLibrary.HashTree

open Quod.Datum
open QuodLibrary.Digest (digest noStatics)

@[expose] public section

/-- The digests of a level with `after` levels above the next one. -/
def rowType (width : Nat) : Ty :=
  .sequence (digest width) (Size.two ((Size.index 1).add (.literal 1)))

/-- What is kept: every level but the root, the leaves first. -/
def keptType (width : Nat) (layout : Layout) : Ty := .sequence (rowType width) layout.depth

/-- What a round of a loop over a row gives: no item, and a digest. -/
def rowRound (width : Nat) : Ty := .tuple [Core.unit, digest width]

/-- The leaves: each item hashed, and one empty leaf hashed once and repeated past the length. -/
def leavesCode (use : Key) (profile width : Nat) (item : Ty) (layout : Layout) {V : Type}
    (payload : V) (rest : V → Binders.Code V) : Binders.Code V :=
  .compute Core.unit (.tuple []) fun nothing =>
  .loop (.tuple [Core.unit, .sequence (digest width) layout.length]) layout.length Core.unit
    nothing [payload] (digest width)
    (fun carried => .item fun entry => .code (
      .compute .bytes (.function Core.formatWrite.key ⟨[.literal profile], [item.lift 2 0]⟩ [entry])
        fun bytes =>
      .op (digest width) (leafHash use width).key noStatics [bytes] fun leaf =>
      .compute (rowRound width) (.tuple [carried, leaf]) .ret)) fun hashed =>
  .compute (.sequence (digest width) layout.length) (.project hashed 1) fun own =>
  .compute .bytes (.bytes ByteArray.empty) fun empty =>
  .op (digest width) (leafHash use width).key noStatics [empty] fun blank =>
  .loop (.tuple [Core.unit, .sequence (digest width) layout.pad]) layout.pad Core.unit nothing []
    (digest width)
    (fun carried => .code (.compute (rowRound width) (.tuple [carried, blank]) .ret)) fun padded =>
  .compute (.sequence (digest width) layout.pad) (.project padded 1) fun past =>
  .compute (.sequence (digest width) (Size.two layout.depth))
    (.function Core.sequenceAppend.key ⟨[layout.length, layout.pad], [digest width]⟩ [own, past])
    rest

/-- One level: the level below as pairs, a node of each pair, the left first. -/
def levelCode (use : Key) (width : Nat) {V : Type} (below : V) : Binders.Code V :=
  let half := Size.two (.index 1)
  .compute (.sequence (.sequence (digest width) (.literal 2)) half)
    (.function Core.sequenceChunks.key ⟨[half, .literal 2], [digest width]⟩ [below]) fun pairs =>
  .compute Core.unit (.tuple []) fun nothing =>
  .loop (.tuple [Core.unit, .sequence (digest width) half]) half Core.unit nothing [pairs]
    (digest width)
    (fun carried => .item fun pair => .code (
      .compute (digest width)
        (.function Core.sequenceGet.key ⟨[.literal 0, .literal 1], [digest width]⟩ [pair])
        fun left =>
      .compute (digest width)
        (.function Core.sequenceGet.key ⟨[.literal 1, .literal 0], [digest width]⟩ [pair])
        fun right =>
      .op (digest width) (nodeHash use width).key noStatics [left, right] fun node =>
      .compute (rowRound width) (.tuple [carried, node]) .ret)) fun built =>
  .compute (.sequence (digest width) half) (.project built 1) fun level =>
  .compute (.tuple [.sequence (digest width) half, rowType width]) (.tuple [level, below]) .ret

/-- The commitment of a payload: the leaves, one loop over the levels, the root packed. -/
def commitCode (use : Key) (profile width : Nat) (item : Ty) (layout : Layout) {V : Type}
    (payload : V) : Binders.Code V :=
  leavesCode use profile width item layout payload fun leaves =>
  .loop (.tuple [.sequence (digest width) (.literal 1), keptType width layout]) layout.depth
    (.sequence (digest width) (Size.two (.index 1))) leaves [] (rowType width)
    (fun below => .code (levelCode use width below)) fun climbed =>
  .compute (.sequence (digest width) (.literal 1)) (.project climbed 0) fun top =>
  .compute (keptType width layout) (.project climbed 1) fun rows =>
  .compute (digest width)
    (.function Core.sequenceGet.key ⟨[.literal 0, .literal 0], [digest width]⟩ [top]) fun root =>
  .compute (names use).said (.function (names use).pack noStatics [root]) fun said =>
  .compute (.tuple [(names use).said, keptType width layout]) (.tuple [said, rows]) .ret

/-- The siblings of an index packed, from the leaf up: one loop over the levels kept. -/
def presentCode (use : Key) (width : Nat) (layout : Layout) {V : Type} (kept index : V) :
    Binders.Code V :=
  let half := Size.two (.index 1)
  let whole := Size.two ((Size.index 1).add (.literal 1))
  .compute (.bounded (Size.two layout.depth))
    (.function Core.boundedLeft.key ⟨[layout.length, layout.pad], []⟩ [index]) fun leaf =>
  .loop (.tuple [.bounded (.literal 1), siblingsType use layout.depth]) layout.depth
    (.bounded (Size.two (.index 1))) leaf [kept] (names use).said
    (fun place => .item fun row => .code (
      .compute (.tuple [.bounded half, .bounded (.literal 2)])
        (.function Core.boundedSplit.key ⟨[half, .literal 2], []⟩ [place]) fun parts =>
      .compute (.bounded half) (.project parts 0) fun above =>
      .compute (.bounded (.literal 2)) (.project parts 1) fun side =>
      .compute (.bounded (.literal 2)) (.function Core.boundedReverse.key ⟨[.literal 2], []⟩ [side])
        fun other =>
      .compute (.bounded whole)
        (.function Core.boundedPair.key ⟨[half, .literal 2], []⟩ [above, other]) fun beside =>
      .compute (digest width) (.function Core.sequenceItem.key ⟨[whole], [digest width]⟩
        [row, beside]) fun sibling =>
      .compute (names use).said (.function (names use).pack noStatics [sibling]) fun said =>
      .compute (.tuple [.bounded half, (names use).said]) (.tuple [above, said]) .ret))
    fun climbed =>
  .compute (siblingsType use layout.depth) (.project climbed 1) .ret

/-- **What a prover runs of the tree as a commitment to a kind of vectors**, at a layout of its
length. `types` are the primitive types that the item names. -/
def committing (use : Key) (profile width : Nat) (types : List TypeDecl) (kind : KindDecl)
    (layout : Layout) : CommittingCode :=
  let vocabulary := space use width types
  let naturals := kind.statics.naturals
  { kept := keptType width layout
    commit := Resolved.closed vocabulary naturals [Core.unit, kind.payload]
      (.tuple [(names use).said, keptType width layout]) (asks use width)
      ((commitCode use profile width kind.answer layout (V := Nat) 1).body 2)
    present := Resolved.closed vocabulary naturals
      [Core.unit, kind.payload, keptType width layout, kind.index]
      (siblingsType use layout.depth) ⟨[], []⟩
      ((presentCode use width layout (V := Nat) 2 3).body 4) }

/-- **What a prover runs of the tree at a kind**, given the bytes of a digest; none where the tree
does not serve the kind. -/
def committing? (use : Key) (profile : Nat) (arguments : List Nat) (types : List TypeDecl)
    (_ : List FunctionDecl) (kind : KindDecl) : Option CommittingCode :=
  match arguments, shape? kind with
  | [width], some layout =>
    if layout.fits then some (committing use profile width types kind layout) else none
  | _, _ => none

/-- The tree as a unit that a deployment chooses at the key of the use, its argument the bytes of a
digest. -/
def commitmentUnit : CommitmentUnit where
  name := record.name.key
  code?
  committing?

end

end QuodLibrary.HashTree
