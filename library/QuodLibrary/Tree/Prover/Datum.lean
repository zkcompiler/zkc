module

public import QuodLibrary.Tree.Datum

/-!
# The prover of the tree provider

The code that the tree's reader gives as its prover, inside the line's sender: of the claim and
a witness, the description's speaking group under the commitment of the provider, then the
stage's decision under a record of its queries, then the openings of each handle made.

**The commitment** (`commitPackage`) provides the kind's send. Of a vector, it writes each
position's item in the format of the profile and hashes it as a leaf, a position past the
vector's length as the item at the last position, as the serving of vectors defines the leaves of
a payload (`Demonstrandum.vectorServing`); it hashes the nodes up to the root, says the
root's digest through `send`, keeps the vector and its tree at the count of the handles made,
and replies the handle that the count names, as the receipt names the handle that it hears.
Past the most handles it rejects, as the receipt does.

**The record** (`recordPackage`) provides the kind's query, as the answers of the provider do,
from the vectors kept: the item of the vector at the handle's name at the index asked. It keeps,
at each handle made, the first `openings` positions asked at a handle of the same root, in
order, repeats included.

**The prover** (`proverSpeaking`). The speaking group's program gives the stage's transcript
first, so the decision is run on what the speaking group gives, under the record, with no
replay of the hearer. Then, for each handle made in order, it says `openings` openings at the
type that the receipt's hearing hears: the positions recorded and then the position zero, each
with its item and the digests of the siblings along its path, from the leaf up. That these are
the chunks of the theory's prover of the tree provider is owed by the law of acceptance
(`QuodLibrary.Provider.ProverAccepts`) at the tree (`QuodLibrary.Tree.treeProverLaw`).

The code is written with each value named by its position counted from the bottom of the scope
(`PositionalWriting`), and each reference computed where the statement is written.
-/

namespace QuodLibrary.Tree

open Quod.Datum

open QuodLibrary.Provider (rejectedBody)

@[expose] public section

/-! ## PositionalWriting code by positions from the bottom -/

/-- Code being written: the statements so far, and how many values are in scope after them. -/
abbrev PositionalWriting := StateM (List Statement × Nat)

/-- Write a statement made from the number of values in scope and the index of a value at each
position counted from the bottom; the position of its value. -/
def emitSized (make : Nat → (Nat → Nat) → Statement) : PositionalWriting Nat := fun state =>
  (state.2, (state.1 ++ [make state.2 fun position => state.2 - 1 - position], state.2 + 1))

/-- Write a statement made from the index of a value at each position. -/
def emitStatement (make : (Nat → Nat) → Statement) : PositionalWriting Nat :=
  emitSized fun _ => make

/-- The body that a writing gives from a scope of `size` values, its result the value at the
position that the writing gives. -/
def writtenBody (size : Nat) (writing : PositionalWriting Nat) : Body :=
  let out := (writing.run ([], size)).run
  .mk out.2.1 (out.2.2 - 1 - out.1)

/-- The item of a sequence of a length at a position known statically. -/
def staticItem (type : Ty) (length position sequence : Nat) : Expression :=
  .function Core.sequenceGet.key ⟨[.literal position, .literal (length - 1 - position)], [type]⟩
    [sequence]

/-! ## Types -/

/-- The leaves of the tree of a vector of a length. -/
def leafCount (length : Nat) : Nat := 2 ^ depthOf length

/-- The digests of the tree of a vector of a length: its leaves, then each level up to the
root, the root last. -/
def treeSize (length : Nat) : Nat := 2 * leafCount length - 1

/-- The digests of a tree, in that order. -/
def treeType (width length : Nat) : Ty := .sequence (digest width) (.literal (treeSize length))

/-- The vector of a handle, or none where the handle has not been made. -/
def vectorSlot (kind : KindDecl) : Ty := .variant [Core.unit, kind.payload]

/-- The tree of a handle, or none where the handle has not been made. -/
def treeSlot (width length : Nat) : Ty := .variant [Core.unit, treeType width length]

/-- The state of the commitment: the count of the handles made, their vectors and their trees. -/
def commitState (width handles : Nat) (kind : KindDecl) (length : Nat) : Ty :=
  .tuple [.nat, .sequence (vectorSlot kind) (.literal handles),
    .sequence (treeSlot width length) (.literal handles)]

/-- The positions recorded of a handle, zero where none is recorded. -/
def positionsType (openings : Nat) : Ty := .sequence .nat (.literal openings)

/-- The state of the record: the commitment's, the count of positions recorded of each handle,
and the positions. -/
def recordState (width handles openings : Nat) (kind : KindDecl) (length : Nat) : Ty :=
  .tuple [commitState width handles kind length, .sequence .nat (.literal handles),
    .sequence (positionsType openings) (.literal handles)]

/-! ## The tree of a vector -/

/-- The nodes of the levels above a level, written level by level; all of them, the root last. -/
def writeLevels (width : Nat) : Nat → List Nat → PositionalWriting (List Nat)
  | 0, _ => pure []
  | levels + 1, level => do
    let next ← (List.range (level.length / 2)).mapM fun position =>
      emitStatement fun ix => .op (digest width) (nodeHash width).key noStatics
        [ix (level.getD (2 * position) 0), ix (level.getD (2 * position + 1) 0)]
    let above ← writeLevels width levels next
    pure (next ++ above)

/-- **The tree of a vector** at the value at a position: each leaf the hash of the format of the
item at its position, the item at the last position past the length, and the nodes up to the
root; the sequence of the digests. -/
def writeTree (profile width : Nat) (item : Ty) (length vector : Nat) : PositionalWriting Nat := do
  let leaves ← (List.range (leafCount length)).mapM fun position => do
    let kept := min position (length - 1)
    let value ← emitStatement fun ix => .compute item (staticItem item length kept (ix vector))
    let bytes ← emitStatement fun ix => .compute .bytes
      (.function Core.formatWrite.key ⟨[.literal profile], [item]⟩ [ix value])
    emitStatement fun ix => .op (digest width) (leafHash width).key noStatics [ix bytes]
  let nodes ← writeLevels width (depthOf length) leaves
  emitStatement fun ix => .compute (treeType width length) (.sequence ((leaves ++ nodes).map ix))

/-- The position among a tree's digests of the sibling at a level of the path of a position. -/
def siblingAt (length position level : Nat) : Nat :=
  let offset := 2 * leafCount length - 2 * (leafCount length / 2 ^ level)
  let along := position / 2 ^ level
  offset + (if along % 2 = 0 then along + 1 else along - 1)

/-! ## The commitment -/

/-- A slot of a sequence of `handles` slots replaced at a count: the slots, the one at the count
the value at `fresh`, and then the sequence of them. -/
def writeReplaced (slot : Ty) (handles count sequence fresh : Nat) : PositionalWriting Nat := do
  let slots ← (List.range handles).mapM fun other =>
    if other = count then pure fresh
    else emitStatement fun ix => .compute slot (staticItem slot handles other (ix sequence))
  emitStatement fun ix => .compute (.sequence slot (.literal handles)) (.sequence (slots.map ix))

/-- The commitment at a count below the bound: the vector and its tree kept at the count, the
handle that the count names, and the next count. -/
def commitArm (width handles : Nat) (kind : KindDecl) (length count : Nat)
    (counted vectors trees vector tree : Nat) : PositionalWriting Nat := do
  let state := commitState width handles kind length
  let keptVector ← emitStatement fun ix => .compute (vectorSlot kind) (.inject 1 (ix vector))
  let vectors' ← writeReplaced (vectorSlot kind) handles count vectors keptVector
  let keptTree ← emitStatement fun ix => .compute (treeSlot width length) (.inject 1 (ix tree))
  let trees' ← writeReplaced (treeSlot width length) handles count trees keptTree
  let handle ← emitStatement fun ix =>
    .compute kind.handle (.namedHandle kind.key ⟨[], []⟩ (ix counted))
  let next ← emitStatement fun _ => .compute .nat (.natural (.literal (count + 1)))
  let state' ← emitStatement fun ix => .compute state (.tuple [ix next, ix vectors', ix trees'])
  emitStatement fun ix => .compute (.tuple [state, kind.handle]) (.tuple [ix state', ix handle])

/-- The body of the commitment: in scope are the state and the vector. -/
def commitBody (profile width handles : Nat) (kind : KindDecl) (item : Ty) (length : Nat) :
    Body :=
  let state := commitState width handles kind length
  writtenBody 2 do
    let counted ← emitStatement fun ix => .compute .nat (.project (ix 0) 0)
    let vectors ← emitStatement fun ix =>
      .compute (.sequence (vectorSlot kind) (.literal handles)) (.project (ix 0) 1)
    let trees ← emitStatement fun ix =>
      .compute (.sequence (treeSlot width length) (.literal handles)) (.project (ix 0) 2)
    let tree ← writeTree profile width item length 1
    let root ← emitStatement fun ix =>
      .compute (digest width) (staticItem (digest width) (treeSize length) (treeSize length - 1)
        (ix tree))
    let _ ← emitStatement fun ix => .op Core.unit Core.send.key ⟨[], [digest width]⟩ [ix root]
    emitSized fun size ix => .branch (.tuple [state, kind.handle]) .natural (ix counted)
      ((List.range handles).map (fun count => writtenBody size
        (commitArm width handles kind length count counted vectors trees 1 tree)) ++
        [rejectedBody (.tuple [state, kind.handle])])

/-- **The commitment of the provider's prover** at a kind of fixed vectors: it hashes a vector's
tree, says its root through the line, keeps the vector and the tree, and replies the handle that
the count names. It makes handles. -/
def commitPackage (types : List TypeDecl) (profile width handles : Nat) (kind : KindDecl)
    (item : Ty) (length : Nat) : Package where
  vocabulary := Provider.providerVocabulary types (vocabulary width).functions
    (vocabulary width).operations kind
  families := []
  interfaces := []
  slots := []
  packages := []
  naturals := 0
  parameters := []
  state := commitState width handles kind length
  uses := ⟨[Core.send.key, (leafHash width).key, (nodeHash width).key], []⟩
  operations := [(.ofKind kind.key .send, commitBody profile width handles kind item length)]

/-! ## The record -/

/-- The record of a position at a handle where `recorded` positions were recorded at it before:
the position at the next place, and the count one more. -/
def recordArm (handles openings : Nat) (state : Ty) (handle recorded : Nat)
    (committed counts positions position : Nat) : PositionalWriting Nat := do
  let own ← emitStatement fun ix => .compute (positionsType openings)
    (staticItem (positionsType openings) handles handle (ix positions))
  let own' ← writeReplaced .nat openings recorded own position
  let positions' ← writeReplaced (positionsType openings) handles handle positions own'
  let next ← emitStatement fun _ => .compute .nat (.natural (.literal (recorded + 1)))
  let counts' ← writeReplaced .nat handles handle counts next
  emitStatement fun ix => .compute state (.tuple [ix committed, ix counts', ix positions'])

/-- The record of a position at a handle in a state: where fewer than `openings` positions are
recorded at it, the position at the next place; the state as it is where `openings` are. -/
def recordAt (width handles openings : Nat) (kind : KindDecl) (length : Nat) (state : Ty)
    (handle current position : Nat) : PositionalWriting Nat := do
  let committed ← emitStatement fun ix =>
    .compute (commitState width handles kind length) (.project (ix current) 0)
  let counts ← emitStatement fun ix =>
    .compute (.sequence .nat (.literal handles)) (.project (ix current) 1)
  let positions ← emitStatement fun ix =>
    .compute (.sequence (positionsType openings) (.literal handles)) (.project (ix current) 2)
  let recorded ← emitStatement fun ix =>
    .compute .nat (staticItem .nat handles handle (ix counts))
  emitSized fun size ix => .branch state .natural (ix recorded)
    ((List.range openings).map (fun count => writtenBody size
      (recordArm handles openings state handle count committed counts positions position)) ++
      [writtenBody size (pure current)])

/-- The record of a position asked at a root: at each handle made whose tree has that root, in
order, the record of the position. -/
def recordAtRoot (width handles openings : Nat) (kind : KindDecl) (length : Nat) (state : Ty)
    (trees root position : Nat) : Nat → List Nat → PositionalWriting Nat
  | current, [] => pure current
  | current, handle :: rest => do
    let slot ← emitStatement fun ix => .compute (treeSlot width length)
      (staticItem (treeSlot width length) handles handle (ix trees))
    let next ← emitSized fun size ix => .branch state .variant (ix slot) [
      writtenBody (size + 1) (pure current),
      writtenBody (size + 1) do
        let other ← emitStatement fun ix => .compute (digest width)
          (staticItem (digest width) (treeSize length) (treeSize length - 1) (ix size))
        let alike ← emitStatement fun ix =>
          .compute .bool (.function (same width).key noStatics [ix other, ix root])
        emitSized fun inner ix => .branch state .boolean (ix alike) [
          writtenBody inner (pure current),
          writtenBody inner
            (recordAt width handles openings kind length state handle current position)]]
    recordAtRoot width handles openings kind length state trees root position next rest

/-- The answer at the name of a handle below the bound: the item of its vector at the index
asked, and the position recorded at the handles of its root. -/
def answerArm (width handles openings : Nat) (kind : KindDecl) (item : Ty) (length handle : Nat)
    (state : Ty) (vectors trees whole asked : Nat) : PositionalWriting Nat := do
  let slot ← emitStatement fun ix => .compute (vectorSlot kind)
    (staticItem (vectorSlot kind) handles handle (ix vectors))
  let own ← emitStatement fun ix => .compute (treeSlot width length)
    (staticItem (treeSlot width length) handles handle (ix trees))
  emitSized fun size ix => .branch (.tuple [state, item]) .variant (ix slot) [
    rejectedBody (.tuple [state, item]),
    writtenBody (size + 1) do
      let answer ← emitStatement fun ix => .compute item
        (.function Core.sequenceItem.key ⟨[.literal length], [item]⟩ [ix size, ix asked])
      let position ← emitStatement fun ix => .branch .nat .natural (ix asked)
        ((List.range (length + 1)).map fun known =>
          .mk [.compute .nat (.natural (.literal (if known < length then known else 0)))] 0)
      emitSized fun inner ix => .branch (.tuple [state, item]) .variant (ix own) [
        rejectedBody (.tuple [state, item]),
        writtenBody (inner + 1) do
          let root ← emitStatement fun ix => .compute (digest width)
            (staticItem (digest width) (treeSize length) (treeSize length - 1) (ix inner))
          let state' ← recordAtRoot width handles openings kind length state trees root position
            whole (List.range handles)
          emitStatement fun ix => .compute (.tuple [state, item]) (.tuple [ix state', ix answer])]]

/-- The body of the record: in scope are the state, the handle and the index asked. -/
def recordBody (width handles openings : Nat) (kind : KindDecl) (item : Ty) (length : Nat) :
    Body :=
  let state := recordState width handles openings kind length
  writtenBody 3 do
    let name ← emitStatement fun ix => .compute .nat (.handleName (ix 1))
    let committed ← emitStatement fun ix =>
      .compute (commitState width handles kind length) (.project (ix 0) 0)
    let vectors ← emitStatement fun ix =>
      .compute (.sequence (vectorSlot kind) (.literal handles)) (.project (ix committed) 1)
    let trees ← emitStatement fun ix =>
      .compute (.sequence (treeSlot width length) (.literal handles)) (.project (ix committed) 2)
    emitSized fun size ix => .branch (.tuple [state, item]) .natural (ix name)
      ((List.range handles).map (fun handle => writtenBody size
        (answerArm width handles openings kind item length handle state vectors trees 0 2)) ++
        [rejectedBody (.tuple [state, item])])

/-- **The record of the provider's prover** at the same kind: the query answers from the vectors
kept, and at each handle the first `openings` positions asked at its root are recorded. It asks
nothing outward and makes no handle. -/
def recordPackage (types : List TypeDecl) (width handles openings : Nat) (kind : KindDecl)
    (item : Ty) (length : Nat) : Package where
  vocabulary := Provider.providerVocabulary types (vocabulary width).functions
    (vocabulary width).operations kind
  families := []
  interfaces := []
  slots := []
  packages := []
  naturals := 0
  parameters := []
  state := recordState width handles openings kind length
  uses := ⟨[], []⟩
  operations := [(.ofKind kind.key .query, recordBody width handles openings kind item length)]

/-! ## The openings -/

/-- The opening of a position known statically: the position, its item and the digests of its
siblings from the leaf up, said through the line. -/
def openingArm (width : Nat) (item : Ty) (length position vector tree : Nat) :
    PositionalWriting Nat := do
  let depth := depthOf length
  let known ← emitStatement fun _ => .compute .nat (.natural (.literal position))
  let leaf ← emitStatement fun ix => .compute item (staticItem item length position (ix vector))
  let siblings ← (List.range depth).mapM fun level =>
    emitStatement fun ix => .compute (digest width)
      (staticItem (digest width) (treeSize length) (siblingAt length position level) (ix tree))
  let path ← emitStatement fun ix => .compute (siblingsType width (.literal depth))
    (.sequence (siblings.map ix))
  let opening ← emitStatement fun ix => .compute (openedType width item depth)
    (.tuple [ix known, ix leaf, ix path])
  emitStatement fun ix =>
    .op Core.unit Core.send.key ⟨[], [openedType width item depth]⟩ [ix opening]

/-- The openings of a handle made: at each of the `openings` positions recorded, branched on the
position, its opening. -/
def handleOpenings (width handles openings : Nat) (item : Ty) (length handle : Nat)
    (positions vector tree : Nat) : PositionalWriting Nat := do
  let own ← emitStatement fun ix => .compute (positionsType openings)
    (staticItem (positionsType openings) handles handle (ix positions))
  (List.range openings).forM fun slot => do
    let position ← emitStatement fun ix => .compute .nat (staticItem .nat openings slot (ix own))
    discard <| emitSized fun size ix => .branch Core.unit .natural (ix position)
      ((List.range length).map (fun known => writtenBody size
        (openingArm width item length known vector tree)) ++ [rejectedBody Core.unit])
  emitStatement fun _ => .compute Core.unit (.tuple [])

/-- The openings of the handle at a name, where it was made: its vector and its tree. -/
def writeHandle (width handles openings : Nat) (kind : KindDecl) (item : Ty) (length handle : Nat)
    (positions vectors trees : Nat) : PositionalWriting Nat := do
  let vectorAt ← emitStatement fun ix => .compute (vectorSlot kind)
    (staticItem (vectorSlot kind) handles handle (ix vectors))
  let treeAt ← emitStatement fun ix => .compute (treeSlot width length)
    (staticItem (treeSlot width length) handles handle (ix trees))
  emitSized fun size ix => .branch Core.unit .variant (ix vectorAt) [
    rejectedBody Core.unit,
    writtenBody (size + 1) do
      emitSized fun inner ix => .branch Core.unit .variant (ix treeAt) [
        rejectedBody Core.unit,
        writtenBody (inner + 1)
          (handleOpenings width handles openings item length handle positions size inner)]]

/-- The openings where `count` handles were made: those of each handle, in order. -/
def handlesOpened (width handles openings : Nat) (kind : KindDecl) (item : Ty) (length count : Nat)
    (positions vectors trees : Nat) : PositionalWriting Nat := do
  (List.range count).forM fun handle =>
    discard <| writeHandle width handles openings kind item length handle positions vectors trees
  emitStatement fun _ => .compute Core.unit (.tuple [])

/-! ## The prover -/

/-- What the prover performs: what the line's sender provides (`send`, `getCoin`), the hashes
of the tree, and what the speaking group and the decision perform but the kind's send and
query, which the commitment and the record provide. -/
def proverInterface (width : Nat) (kind : KindDecl) (speaker decision : Signature) : Interface :=
  ⟨([Core.send.key, Core.getCoin.key, (leafHash width).key, (nodeHash width).key] ++
    (speaker.interface.keys ++ decision.interface.keys).filter fun key =>
      key != .ofKind kind.key .send && key != .ofKind kind.key .query).eraseDups, []⟩

/-- **The prover of the tree provider**, inside the line's sender: of the claim and a witness,
the speaking group's program (its first slot) under the commitment (its first package) from no
handle; the stage's decision (its second slot) on the claim and the transcript that the speaking
group gives, under the record (its second package); and the openings of each handle made, said
through the line. It gives what the speaking group gives. -/
def proverSpeaking (vocabulary : Vocabulary) (naturals roles : Nat) (claim witness : Ty)
    (speaker decision : Signature) (commit record : PackageSignature)
    (width handles openings : Nat) (kind : KindDecl) (item : Ty) (length : Nat) : Def :=
  let spoken := speaker.result
  let transcript := match spoken with
    | .tuple (first :: _) => first
    | _ => spoken
  let output := decision.result
  let state := commitState width handles kind length
  let recorded := recordState width handles openings kind length
  { vocabulary := vocabulary
    families := []
    interfaces := []
    slots := [speaker, decision]
    packages := [commit, record]
    signature := ⟨naturals + roles, [claim, witness], spoken,
      proverInterface width kind speaker decision⟩
    body := writtenBody 2 do
      let empty ← emitStatement fun _ => .compute Core.unit (.tuple [])
      let noVector ← emitStatement fun ix => .compute (vectorSlot kind) (.inject 0 (ix empty))
      let noTree ← emitStatement fun ix => .compute (treeSlot width length) (.inject 0 (ix empty))
      let vectors ← emitStatement fun ix =>
        .compute (.sequence (vectorSlot kind) (.literal handles))
        (.sequence (List.replicate handles (ix noVector)))
      let trees ← emitStatement fun ix =>
        .compute (.sequence (treeSlot width length) (.literal handles))
        (.sequence (List.replicate handles (ix noTree)))
      let origin ← emitStatement fun _ => .compute .nat (.natural (.literal 0))
      let start ← emitStatement fun ix => .compute state (.tuple [ix origin, ix vectors, ix trees])
      let ran ← emitStatement fun ix => .run (.tuple [spoken, state])
        (.mk [.call spoken 0 ((List.range (naturals + roles)).map Size.parameter) [ix 0, ix 1]] 0)
        0 [] [] (ix start)
      let said ← emitStatement fun ix => .compute spoken (.project (ix ran) 0)
      let made ← emitStatement fun ix => .compute state (.project (ix ran) 1)
      let heard ← emitStatement fun ix => .compute transcript (.project (ix said) 0)
      let zeros ← emitStatement fun ix => .compute (positionsType openings)
        (.sequence (List.replicate openings (ix origin)))
      let positions ← emitStatement fun ix => .compute (.sequence (positionsType openings)
        (.literal handles)) (.sequence (List.replicate handles (ix zeros)))
      let counts ← emitStatement fun ix => .compute (.sequence .nat (.literal handles))
        (.sequence (List.replicate handles (ix origin)))
      let begun ← emitStatement fun ix =>
        .compute recorded (.tuple [ix made, ix counts, ix positions])
      let decided ← emitStatement fun ix => .run (.tuple [output, recorded])
        (.mk [.call output 1 ((List.range naturals).map Size.parameter) [ix 0, ix heard]] 0)
        1 [] [] (ix begun)
      let last ← emitStatement fun ix => .compute recorded (.project (ix decided) 1)
      let kept ← emitStatement fun ix => .compute state (.project (ix last) 0)
      let asked ← emitStatement fun ix => .compute (.sequence (positionsType openings)
        (.literal handles)) (.project (ix last) 2)
      let count ← emitStatement fun ix => .compute .nat (.project (ix kept) 0)
      let keptVectors ← emitStatement fun ix => .compute (.sequence (vectorSlot kind)
        (.literal handles)) (.project (ix kept) 1)
      let keptTrees ← emitStatement fun ix => .compute (.sequence (treeSlot width length)
        (.literal handles)) (.project (ix kept) 2)
      let _ ← emitSized fun size ix => .branch Core.unit .natural (ix count)
        ((List.range (handles + 1)).map (fun made => writtenBody size
          (handlesOpened width handles openings kind item length made asked keptVectors
            keptTrees)) ++ [rejectedBody Core.unit])
      pure said }

end

end QuodLibrary.Tree
