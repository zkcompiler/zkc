module

public import QuodLibrary.Tree.Datum
public import QuodLibrary.Provider.Prover.Datum

/-!
# The prover's programs of the binary hash tree

The three programs that the prover of a provider calls (`QuodLibrary.Provider.ProverPrograms`),
at the binary hash tree (`treeProverPrograms`): what the prover keeps of a vector, the root of
what is kept, and the openings of the positions asked. Each is code with binders, with a loop
over the leaves, over the nodes of each level and over the positions asked, and one group of
statements for each level of the tree, so that its statements grow with the depth of the tree
and not with the length of the vector.

**What is kept** (`keptType`): the digests of the tree level by level, from the leaves to the
root, each level a sequence of half as many digests as the level below it, the root's of one.

**The tree of a vector** (`keepCode`). One loop over the leaves: the leaf at a position is the
hash of the bytes of the item there, in the format of the profile, and past the vector's length
of the item at the last position, as the leaves of a vector are read
(`QuodLibrary.Tree.vectorLeaves`). Then, for each level up to the root, one loop over its nodes:
the node at a place is the hash of its two children, at twice the place and the place after it,
the left first, as the check of a path climbs (`climbCode`).

**The root** (`rootCode`): the one digest of the last level. It asks nothing.

**The openings** (`openAskedCode`). Of a vector, what is kept and the positions asked, a sequence
of slots of the bound of the openings: one loop over the slots, the opening of the position at a
slot that holds one, and of the position zero at a slot that holds none, as the theory's prover
pads the positions that it opens (`Demonstrandum.paddedPositions`). An opening is the position
as a natural (`Core.boundedNatural`), the item there and the digests of the siblings from the leaf
up, as the verifier hears it (`openingType`): at each level, the digest of that level at the
place of the sibling (`siblingPlace`).

The programs are written over the type of an item, their one family, as the check of a path is
(`pathCheck`), and in the unit's declarations (`unitVocabulary`); the length, the depth and the
bound of the openings are written in them, and they have no natural of their own.
-/

namespace QuodLibrary.Tree

open Quod.Datum
open QuodLibrary.Provider (ProverPrograms rejected)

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

/-- A round of the loop over the leaves, over the vector, the item at its last position and the
carried unit: the leaf at the rounds done, the hash of the bytes of the item there in the format
of `profile`, and of the item at the last position past the length. -/
def leafRound (profile width length : Nat) {V : Type} (vector last carried : V) :
    Binders.Code V :=
  .compute .nat (.natural (.index 0)) fun place =>
  .compute (.variant [Core.unit, .bounded (.literal length)])
    (.function Core.boundedOf.key ⟨[.literal length], []⟩ [place]) fun found =>
  .cases leafType found [
    fun _ => .ret last,
    fun position =>
      .compute leafType
        (.function Core.sequenceItem.key ⟨[.literal length], [leafType]⟩ [vector, position])
        .ret]
    fun value =>
  .compute .bytes (.function Core.formatWrite.key ⟨[.literal profile], [leafType]⟩ [value])
    fun bytes =>
  .op (digest width) (leafHash width).key noStatics [bytes] fun leaf =>
  .compute (digestRound width) (.tuple [carried, leaf]) .ret

/-- The digest at a place of a level of `count` digests, over the level and the place: the place
as a position below the count, and the digest there. Past the count the code rejects. -/
def digestAt (width count : Nat) {V : Type} (level place : V) (rest : V → Binders.Code V) :
    Binders.Code V :=
  .compute (.variant [Core.unit, .bounded (.literal count)])
    (.function Core.boundedOf.key ⟨[.literal count], []⟩ [place]) fun found =>
  .cases (digest width) found [
    fun _ => rejected (digest width),
    fun position =>
      .compute (digest width)
        (.function Core.sequenceItem.key ⟨[.literal count], [digest width]⟩ [level, position])
        .ret] rest

/-- A round of the loop over the nodes of a level, over the level below, of `count` digests, and
the carried unit: the node at the rounds done, the hash of its two children, at twice the
rounds done and the place after it, the left first. -/
def nodeRound (width count : Nat) {V : Type} (below carried : V) : Binders.Code V :=
  .compute .nat (.natural (.mul (.literal 2) (.index 0))) fun leftPlace =>
  .compute .nat (.natural (.add (.mul (.literal 2) (.index 0)) (.literal 1))) fun rightPlace =>
  digestAt width count below leftPlace fun left =>
  digestAt width count below rightPlace fun right =>
  .op (digest width) (nodeHash width).key noStatics [left, right] fun node =>
  .compute (digestRound width) (.tuple [carried, node]) .ret

/-- The levels above a level of `count` digests, `levels` of them, over the carried unit and the
level: for each, one loop over its nodes. What follows reads the levels built, from the lowest
to the root's. -/
def levelsCode (width : Nat) {V : Type} (nothing : V) :
    (levels count : Nat) → V → (List V → Binders.Code V) → Binders.Code V
  | 0, _, _, rest => rest []
  | levels + 1, count, below, rest =>
    .loop (.tuple [Core.unit, .sequence (digest width) (.literal (count / 2))])
      (.literal (count / 2)) Core.unit nothing [] (digest width)
      (fun carried => .code (nodeRound width count below carried)) fun built =>
    .compute (.sequence (digest width) (.literal (count / 2))) (.project built 1) fun level =>
    levelsCode width nothing levels (count / 2) level fun above => rest (level :: above)

/-- **The tree of a vector**, over the vector: the item at its last position; one loop over the
leaves (`leafRound`); then, for each level up to the root, one loop over its nodes
(`levelsCode`); and the levels as what is kept. -/
def keepCode (profile width length : Nat) {V : Type} (vector : V) : Binders.Code V :=
  let depth := depthOf length
  let leaves := levelCount depth 0
  .compute Core.unit (.tuple []) fun nothing =>
  .compute leafType
    (.function Core.sequenceGet.key ⟨[.literal (length - 1), .literal 0], [leafType]⟩ [vector])
    fun last =>
  .loop (.tuple [Core.unit, .sequence (digest width) (.literal leaves)]) (.literal leaves)
    Core.unit nothing [] (digest width)
    (fun carried => .code (leafRound profile width length vector last carried)) fun hashed =>
  .compute (levelType width depth 0) (.project hashed 1) fun bottom =>
  levelsCode width nothing depth leaves bottom fun above =>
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

/-- The position opened at a slot, over the vector and the slot: at a position, the position as
a natural (`Core.boundedNatural`) and the item there; at none, the position zero and the first
item. What follows reads the pair. -/
def openedAt (length : Nat) {V : Type} (vector slot : V) (rest : V → Binders.Code V) :
    Binders.Code V :=
  .cases (.tuple [.nat, leafType]) slot [
    fun _ =>
      .compute .nat (.natural (.literal 0)) fun zero =>
      .compute leafType (.function Core.sequenceGet.key
        ⟨[.literal 0, .literal (length - 1)], [leafType]⟩ [vector]) fun first =>
      .compute (.tuple [.nat, leafType]) (.tuple [zero, first]) .ret,
    fun position =>
      .compute .nat (.function Core.boundedNatural.key ⟨[.literal length], []⟩ [position])
        fun place =>
      .compute leafType
        (.function Core.sequenceItem.key ⟨[.literal length], [leafType]⟩ [vector, position])
        fun item =>
      .compute (.tuple [.nat, leafType]) (.tuple [place, item]) .ret] rest

/-- The sibling at a level of the path of a position, over what is kept and the position as a
natural: the level kept, the place of the sibling there (`siblingPlace`), and the digest at that
place. Past the level's digests the code rejects, which no position of the tree reaches. -/
def siblingCode (width depth level : Nat) {V : Type} (kept place : V)
    (rest : V → Binders.Code V) : Binders.Code V :=
  .compute (levelType width depth level) (.project kept level) fun row =>
  .compute .nat (.natural (.literal level)) fun height =>
  .compute .nat (.function siblingPlace.key noStatics [place, height]) fun beside =>
  digestAt width (levelCount depth level) row beside rest

/-- A round of the loop over the positions asked, over the vector, what is kept, the carried
unit and the slot: the position opened at the slot (`openedAt`), the siblings of its path level
by level from the leaf up (`siblingCode`), and the opening of the three. -/
def askedRound (width length : Nat) {V : Type} (vector kept carried slot : V) :
    Binders.Code V :=
  let depth := depthOf length
  openedAt length vector slot fun opened =>
  .compute .nat (.project opened 0) fun place =>
  .compute leafType (.project opened 1) fun item =>
  Binders.Code.each (fun level => siblingCode width depth level kept place) (List.range depth)
    fun siblings =>
  .compute (siblingsType width (.literal depth)) (.sequence siblings) fun path =>
  .compute (openingAt width length) (.tuple [place, item, path]) fun opening =>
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
  vocabulary := unitVocabulary width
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
  vocabulary := unitVocabulary width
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
  vocabulary := unitVocabulary width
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
    proverVocabulary := unitVocabulary width
    proverStatics := []
    keep := keepAt profile width item length
    root := rootAt width length
    openAsked := openAskedAt width item length openings }

end

end QuodLibrary.Tree
