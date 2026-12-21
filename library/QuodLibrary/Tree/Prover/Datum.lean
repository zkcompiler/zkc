module

public import QuodLibrary.Tree.Datum
public import QuodLibrary.Provider.Prover.Datum

/-!
# The prover's programs of the binary hash tree

The three programs that the prover of a provider calls (`QuodLibrary.Provider.ProverPrograms`),
at the binary hash tree (`treeProverPrograms`): what the prover keeps of a vector, the root of
what is kept, and the openings of the positions asked. Each is code with binders, with a loop
over the vector, over the nodes of each level and over the positions asked, and one group of
statements for each level of the tree, so that its statements grow with the depth of the tree
and not with the length of the vector. They call the core's functions and ask the unit's two
hashes; no statement of theirs rejects.

**What is kept** (`keptType`): the digests of the tree level by level, from the leaves to the
root, each level a sequence of half as many digests as the level below it, the root's of one.

**The tree of a vector** (`keepCode`). One loop over the vector: the leaf of an item is the
hash of its bytes, in the format of the profile. The leaves past the vector's length
(`padCount`) are the last of those leaves again, one loop of as many rounds, since the leaves
of a vector are read there as the item at the last position (`QuodLibrary.Tree.vectorLeaves`);
the leaves of the tree are the two sequences as one (`Core.sequenceAppend`). Then, for each
level up to the root, the level below as pairs (`Core.sequenceChunks`) and one loop over them:
the node of a pair is the hash of its two digests, the left first, as the check of a path
climbs (`climbCode`).

**The root** (`rootCode`): the one digest of the last level. It asks nothing.

**The openings** (`openAskedCode`). Of a vector, what is kept and the positions asked, a sequence
of slots of the bound of the openings: one loop over the slots, the opening of the position at a
slot that holds one, and of the position zero at a slot that holds none, as the theory's prover
pads the positions that it opens (`Demonstrandum.paddedPositions`). An opening is the position
as a natural (`Core.boundedNatural`), the item there and the digests of the siblings from the leaf
up, as the verifier hears it (`openingType`). At a position asked, a position below the length,
the sibling at a level is read at a position of that level (`siblingCode`): the position asked
as a position among the leaves (`Core.boundedLeft`), its part above the level
(`Core.boundedSplit`), and that part with its last bit turned (`Core.boundedSplit`,
`Core.boundedReverse`, `Core.boundedPair`). At a slot that holds none it is the second digest of
the level (`secondCode`).

The programs are written over the type of an item, their one family, as the check of a path is
(`pathCheck`), and in the unit's declarations (`vocabulary`); the length, the depth and the
bound of the openings are written in them, and they have no natural of their own.
-/

namespace QuodLibrary.Tree

open Quod.Datum
open QuodLibrary.Provider (ProverPrograms)

@[expose] public section

/-! ## What is kept -/

/-- The number of digests at a level of the tree of a depth, the level of the leaves zero. -/
def levelCount (depth level : Nat) : Nat := 2 ^ (depth - level)

/-- The digests of a level of the tree of a depth. -/
def levelType (width depth level : Nat) : Ty :=
  .sequence (digest width) (.literal (levelCount depth level))

/-- **What the prover keeps of a vector of a length**: the digests of the tree of the depth of
the length, level by level, the leaves first and the root last. -/
def keptType (width length : Nat) : Ty :=
  .tuple ((List.range (depthOf length + 1)).map (levelType width (depthOf length)))

/-- What a round of a loop that builds a sequence of digests gives: the carried unit and the
digest. -/
def digestRound (width : Nat) : Ty := .tuple [Core.unit, digest width]

/-- The vector of the programs: `length` items of their one family. -/
def leafVector (length : Nat) : Ty := .sequence leafType (.literal length)

/-! ## The tree of a vector -/

/-- The number of leaves of the tree of a length past the length. -/
def padCount (length : Nat) : Nat := 2 ^ depthOf length - length

/-- A round of the loop over the vector, over the carried unit and the item of the round: the
leaf of the item, the hash of its bytes in the format of `profile`. -/
def leafRound (profile width : Nat) {V : Type} (carried item : V) : Binders.Code V :=
  .compute .bytes (.function Core.formatWrite.key ⟨[.literal profile], [leafType]⟩ [item])
    fun bytes =>
  .op (digest width) (leafHash width).key noStatics [bytes] fun leaf =>
  .compute (digestRound width) (.tuple [carried, leaf]) .ret

/-- A round of the loop over the leaves past the length, over the carried unit and the last leaf
of the vector: that leaf again. -/
def padRound (width : Nat) {V : Type} (carried leaf : V) : Binders.Code V :=
  .compute (digestRound width) (.tuple [carried, leaf]) .ret

/-- A round of the loop over the pairs of a level, over the carried unit and the pair of the
round: the node of the pair, the hash of its two digests, the left first. -/
def nodeRound (width : Nat) {V : Type} (carried pair : V) : Binders.Code V :=
  .compute (digest width)
    (.function Core.sequenceGet.key ⟨[.literal 0, .literal 1], [digest width]⟩ [pair]) fun left =>
  .compute (digest width)
    (.function Core.sequenceGet.key ⟨[.literal 1, .literal 0], [digest width]⟩ [pair])
    fun right =>
  .op (digest width) (nodeHash width).key noStatics [left, right] fun node =>
  .compute (digestRound width) (.tuple [carried, node]) .ret

/-- A level of `count` digests as pairs: half as many sequences of two. -/
def pairsType (width count : Nat) : Ty :=
  .sequence (.sequence (digest width) (.literal 2)) (.literal (count / 2))

/-- The levels above a level of `count` digests, `levels` of them, over the carried unit and the
level: for each, the level below as pairs and one loop over them. What follows reads the levels
built, from the lowest to the root's. -/
def levelsCode (width : Nat) {V : Type} (nothing : V) :
    (levels count : Nat) → V → (List V → Binders.Code V) → Binders.Code V
  | 0, _, _, rest => rest []
  | levels + 1, count, below, rest =>
    .compute (pairsType width count)
      (.function Core.sequenceChunks.key ⟨[.literal (count / 2), .literal 2], [digest width]⟩
        [below]) fun pairs =>
    .loop (.tuple [Core.unit, .sequence (digest width) (.literal (count / 2))])
      (.literal (count / 2)) Core.unit nothing [pairs] (digest width)
      (fun carried => .item fun pair => .code (nodeRound width carried pair)) fun built =>
    .compute (.sequence (digest width) (.literal (count / 2))) (.project built 1) fun level =>
    levelsCode width nothing levels (count / 2) level fun above => rest (level :: above)

/-- **The tree of a vector**, over the vector: one loop over the vector (`leafRound`); the last
of its leaves, and one loop of that leaf over the leaves past the length (`padRound`); the two
as the leaves of the tree; then, for each level up to the root, one loop over its pairs
(`levelsCode`); and the levels as what is kept. -/
def keepCode (profile width length : Nat) {V : Type} (vector : V) : Binders.Code V :=
  let depth := depthOf length
  let pad := padCount length
  .compute Core.unit (.tuple []) fun nothing =>
  .loop (.tuple [Core.unit, .sequence (digest width) (.literal length)]) (.literal length)
    Core.unit nothing [vector] (digest width)
    (fun carried => .item fun item => .code (leafRound profile width carried item)) fun hashed =>
  .compute (.sequence (digest width) (.literal length)) (.project hashed 1) fun own =>
  .compute (digest width)
    (.function Core.sequenceGet.key ⟨[.literal (length - 1), .literal 0], [digest width]⟩ [own])
    fun last =>
  .loop (.tuple [Core.unit, .sequence (digest width) (.literal pad)]) (.literal pad)
    Core.unit nothing [] (digest width) (fun carried => .code (padRound width carried last))
    fun padded =>
  .compute (.sequence (digest width) (.literal pad)) (.project padded 1) fun past =>
  .compute (levelType width depth 0)
    (.function Core.sequenceAppend.key ⟨[.literal length, .literal pad], [digest width]⟩
      [own, past]) fun bottom =>
  levelsCode width nothing depth (levelCount depth 0) bottom fun above =>
  .compute (keptType width length) (.tuple (bottom :: above)) .ret

/-! ## The root -/

/-- **The root of what is kept**, over it: the last level, and its one digest. -/
def rootCode (width length : Nat) {V : Type} (kept : V) : Binders.Code V :=
  let depth := depthOf length
  .compute (levelType width depth depth) (.project kept depth) fun top =>
  .compute (digest width)
    (.function Core.sequenceGet.key ⟨[.literal 0, .literal 0], [digest width]⟩ [top]) .ret

/-! ## The openings -/

/-- A slot of the positions asked: a position below the length, or none. -/
def askedSlotType (length : Nat) : Ty := .variant [Core.unit, .bounded (.literal length)]

/-- The positions asked at a handle: `openings` slots. -/
def askedSlots (length openings : Nat) : Ty := .sequence (askedSlotType length) (.literal openings)

/-- The opening of the programs at the depth of a length: the position, the item, and the
digests of the siblings from the leaf up. -/
def openingAt (width length : Nat) : Ty := openingType width leafType (.literal (depthOf length))

/-- What a round of the loop over the positions asked gives: the carried unit and the
opening. -/
def openedRound (width length : Nat) : Ty := .tuple [Core.unit, openingAt width length]

/-- The sibling at a level of the path of a position, over what is kept and the position among
the leaves: the level kept; the part of the position above the level, its place there; that
place with its last bit turned, the place of the sibling; and the digest of the level at it. -/
def siblingCode (width depth level : Nat) {V : Type} (kept leaf : V)
    (rest : V → Binders.Code V) : Binders.Code V :=
  let count := levelCount depth level
  let half := levelCount depth (level + 1)
  .compute (levelType width depth level) (.project kept level) fun row =>
  .compute (.tuple [.bounded (.literal count), .bounded (.literal (2 ^ level))])
    (.function Core.boundedSplit.key ⟨[.literal count, .literal (2 ^ level)], []⟩ [leaf])
    fun parts =>
  .compute (.bounded (.literal count)) (.project parts 0) fun place =>
  .compute (.tuple [.bounded (.literal half), .bounded (.literal 2)])
    (.function Core.boundedSplit.key ⟨[.literal half, .literal 2], []⟩ [place]) fun halves =>
  .compute (.bounded (.literal half)) (.project halves 0) fun above =>
  .compute (.bounded (.literal 2)) (.project halves 1) fun side =>
  .compute (.bounded (.literal 2)) (.function Core.boundedReverse.key ⟨[.literal 2], []⟩ [side])
    fun other =>
  .compute (.bounded (.literal count))
    (.function Core.boundedPair.key ⟨[.literal half, .literal 2], []⟩ [above, other])
    fun beside =>
  .compute (digest width)
    (.function Core.sequenceItem.key ⟨[.literal count], [digest width]⟩ [row, beside]) rest

/-- The sibling at a level of the path of the position zero, over what is kept: the second
digest of the level kept. -/
def secondCode (width depth level : Nat) {V : Type} (kept : V) (rest : V → Binders.Code V) :
    Binders.Code V :=
  .compute (levelType width depth level) (.project kept level) fun row =>
  .compute (digest width)
    (.function Core.sequenceGet.key
      ⟨[.literal 1, .literal (levelCount depth level - 2)], [digest width]⟩ [row]) rest

/-- The opening of a position, an item and the siblings given level by level: the siblings as
one sequence from the leaf up, and the three. -/
def openingCode (width length : Nat) {V : Type} (place item : V)
    (sibling : Nat → (V → Binders.Code V) → Binders.Code V) : Binders.Code V :=
  Binders.Code.each sibling (List.range (depthOf length)) fun siblings =>
  .compute (siblingsType width (.literal (depthOf length))) (.sequence siblings) fun path =>
  .compute (openingAt width length) (.tuple [place, item, path]) .ret

/-- A round of the loop over the positions asked, over the vector, what is kept, the carried
unit and the slot. At a slot that holds none, the opening of the position zero: the first item
and the second digest of each level (`secondCode`). At a position, a position below the length:
the position as a natural, the item there, and the siblings of the position among the leaves,
level by level from the leaf up (`siblingCode`). -/
def askedRound (width length : Nat) {V : Type} (vector kept carried slot : V) :
    Binders.Code V :=
  let depth := depthOf length
  .cases (openingAt width length) slot [
    fun _ =>
      .compute .nat (.natural (.literal 0)) fun place =>
      .compute leafType (.function Core.sequenceGet.key
        ⟨[.literal 0, .literal (length - 1)], [leafType]⟩ [vector]) fun item =>
      openingCode width length place item fun level => secondCode width depth level kept,
    fun position =>
      .compute .nat (.function Core.boundedNatural.key ⟨[.literal length], []⟩ [position])
        fun place =>
      .compute leafType
        (.function Core.sequenceItem.key ⟨[.literal length], [leafType]⟩ [vector, position])
        fun item =>
      .compute (.bounded (.literal (levelCount depth 0)))
        (.function Core.boundedLeft.key ⟨[.literal length, .literal (padCount length)], []⟩
          [position]) fun leaf =>
      openingCode width length place item fun level => siblingCode width depth level kept leaf]
    fun opening =>
  .compute (openedRound width length) (.tuple [carried, opening]) .ret

/-- **The openings of the positions asked**, over the vector, what is kept and the positions
asked: one loop over the slots (`askedRound`), and the openings that it gives, in the order of
the slots. -/
def openAskedCode (width length openings : Nat) {V : Type} (vector kept asked : V) :
    Binders.Code V :=
  .compute Core.unit (.tuple []) fun nothing =>
  .loop (.tuple [Core.unit, .sequence (openingAt width length) (.literal openings)])
    (.literal openings) Core.unit nothing [asked] (openingAt width length)
    (fun carried => .item fun slot => .code (askedRound width length vector kept carried slot))
    fun said =>
  .compute (.sequence (openingAt width length) (.literal openings)) (.project said 1) .ret

/-! ## The three programs -/

/-- The definition of the tree of a vector: of a vector of `length` items of its one family, what
is kept, asking the two hashes. Its body is `keepCode` at the level of its parameter. -/
def keepDef (profile width length : Nat) : Def where
  vocabulary := vocabulary width
  families := [⟨0, .data⟩]
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [leafVector length], keptType width length,
    ⟨[(leafHash width).key, (nodeHash width).key], []⟩⟩
  body := (keepCode profile width length (V := Nat) 0).body 1

/-- The definition of the root: of what is kept, the root's digest, asking nothing. Its body is
`rootCode` at the level of its parameter. -/
def rootDef (width length : Nat) : Def where
  vocabulary := vocabulary width
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [keptType width length], digest width, ⟨[], []⟩⟩
  body := (rootCode width length (V := Nat) 0).body 1

/-- The definition of the openings: of a vector of `length` items of its one family, what is kept
and `openings` slots of positions asked, as many openings, asking nothing. Its body is
`openAskedCode` at the levels of its three parameters. -/
def openAskedDef (width length openings : Nat) : Def where
  vocabulary := vocabulary width
  families := [⟨0, .data⟩]
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [leafVector length, keptType width length, askedSlots length openings],
    .sequence (openingAt width length) (.literal openings), ⟨[], []⟩⟩
  body := (openAskedCode width length openings (V := Nat) 0 1 2).body 3

/-- The tree of a vector in hand, at the type of an item. -/
def keepAt (profile width : Nat) (item : Ty) (length : Nat) : Resolved :=
  .mk (keepDef profile width length) 0 [item] [] [] []

/-- The root in hand. -/
def rootAt (width length : Nat) : Resolved :=
  .mk (rootDef width length) 0 [] [] [] []

/-- The openings in hand, at the type of an item. -/
def openAskedAt (width : Nat) (item : Ty) (length openings : Nat) : Resolved :=
  .mk (openAskedDef width length openings) 0 [item] [] [] []

/-- **The prover's programs of the binary hash tree** at a profile, a width of a digest, a kind of
fixed vectors of an item and a length, and a bound of the openings: the tree's code for the
verifier (`treeCode`), the levels of the tree as what is kept, the unit's declarations, no static
size, and the three programs. -/
def treeProverPrograms (profile width : Nat) (item : Ty) (length openings : Nat) :
    ProverPrograms :=
  { treeCode profile width item length with
    kept := keptType width length
    proverVocabulary := vocabulary width
    proverStatics := []
    keep := keepAt profile width item length
    root := rootAt width length
    openAsked := openAskedAt width item length openings }

end

end QuodLibrary.Tree
