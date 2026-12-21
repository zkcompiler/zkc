module

public import QuodLibraryTests.Tree.Prover
public import QuodLibrary.Tree.Prover.Share

/-! The tree's share of the law of the provider's prover, evaluated.

At the tests' library of the kind of three (`QuodLibraryTests.Tree.Prover.library`: digests of one
byte, the profile 0, depth two) and the tests' fixed functions for the two hashes.

**`keep` against the theory's tree.** `keep` at the vector 5, 9 and 4 gives the levels 6, 10, 5,
5, then 35, 27, then 139; read as the share reads what is kept (`treeKept`, by position), it is the
theory's tree of the serving's leaves under the same functions, digest by digest, and its root is
the digest at the place zero of the last level. The control: the theory's tree of the vector 5, 9
and 8 is another. This is the law of `keep` (`tree.keep`) at one point.

**`openAsked` at a value kept that no `keep` gives.** What is kept holds digests that are the
hashes of nothing: the leaves 11, 22, 33 and 44, the nodes 55 and 66, and the root 77. At the
vector 5, 9 and 4 and the slots of the position 2 and then none, `openAsked` gives the position 2
with the item 4 and the digests 44 (level 0, place 3) and 55 (level 1, place 0) from the leaf up,
and the position 0 with the item 5 and the digests 22 and 66: it reads the digests at the places
of the siblings and checks nothing. Read by the share's reader of an opening (`treeOpened`), the
openings are what the theory's opener says of the vector's leaves and of that value kept read as a
tree by position, at the bound 2 and the position 2: the law of the openings said holds at a value
kept that no run of `keep` gives. The controls: another digest is not what the run gives, the run
gives openings, and at a vector of other items the theory's opener says other chunks.

**The openings at what is kept of another vector.** At the vector 5, 9 and 4 said and what `keep`
gives of the vector 5, 9 and 8, the openings that `openAsked` gives are refused by the theory's
check of a path against the root of the vector said; at what `keep` gives of the vector said, the
same check accepts them.

**The tree of one leaf.** At the length one the tree is its leaf: `keep` at the vector 7 gives the
one level of the one digest 8, and `openAsked` at the slots of the position 0 and then none gives
twice the position 0 with the item 7 and no sibling.

**The declarations of the programs.** The prover's programs are written in the unit's
declarations, those that the verifier's side reads. -/

namespace QuodLibraryTests.Tree.ProverShare

open Quod.Datum Demonstrandum QuodLibrary.Tree QuodLibraryTests.Tree.Prover

@[expose] public section

/-! ## `keep` against the theory's tree -/

/-- The digests of a tree as bytes, the root first, then the left subtree, then the right. -/
def flatten {D : Type} (byte : D → Nat) : {height : Nat} → DigestTree D height → List Nat
  | _, .leaf digest => [byte digest]
  | _, .node digest left right => byte digest :: flatten byte left ++ flatten byte right

/-- A vector of three naturals in the universal form. -/
def vectorOfThree (first second third : Nat) : Val library.carrier :=
  .sequence #[.nat first, .nat second, .nat third]

/-- The run of `keep` at a vector against the tests' fixed functions. -/
def keptRun (vector : Val library.carrier) : Except Ending (Val library.carrier) :=
  runFixed library.interpretation 0
    (meaning library.interpretation (keepAt 0 1 .nat 3) [] [vector])

/-- What `keep` gives of the vector 5, 9 and 4, read as the share reads what is kept, as the
bytes of its digests. -/
def keptTree : Option (List Nat) :=
  match keptRun (vectorOfThree 5 9 4) with
  | .ok kept => some (flatten (fun digest : Digest 1 => (digest 0).val)
      (fromLevels (keptDigest library.interpretation 1 kept) 2 0))
  | _ => none

/-- The root that the share reads of what `keep` gives: the digest at the place zero of the last
level. -/
def keptRoot : Option Nat :=
  match keptRun (vectorOfThree 5 9 4) with
  | .ok kept => some ((keptDigest library.interpretation 1 kept 2 0) 0).val
  | _ => none

-- `keep` gives the levels 6, 10, 5, 5, then 35, 27, then 139 under the fixed functions.
example : keptTree = some [139, 35, 6, 10, 27, 5, 5] := by decide +kernel
example : keptRoot = some 139 := by decide +kernel
-- **What `keep` gives, read as the share reads it, is the theory's tree** of the serving's
-- leaves under the same functions, digest by digest.
example : keptTree = some (flatten (fun digest : Digest 1 => (digest 0).val)
    (theoryTree (servingLeaves ![5, 9, 4]))) := by
  decide +kernel
-- The control: the theory's tree of another vector is another.
example : keptTree ≠ some (flatten (fun digest : Digest 1 => (digest 0).val)
    (theoryTree (servingLeaves ![5, 9, 8]))) := by
  decide +kernel

/-! ## `openAsked` at a value kept that no `keep` gives -/

/-- A digest of one byte in the universal form. -/
def byte (value : Nat) : Val library.carrier := .sequence #[.nat value]

/-- What is kept, with digests that are the hashes of nothing: the level of the leaves, the level
of the nodes and the level of the root. -/
def unkeptValue : Val library.carrier :=
  .tuple [.sequence #[byte 11, byte 22, byte 33, byte 44], .sequence #[byte 55, byte 66],
    .sequence #[byte 77]]

/-- The slots of the positions asked: the position 2, then none. -/
def askedValue : Val library.carrier := .sequence #[.inject 1 (.nat 2), .inject 0 (.tuple [])]

/-- The run of `openAsked` at the vector 5, 9 and 4, a value kept and the slots, against the
tests' fixed functions. -/
def openedRun (kept : Val library.carrier) : Except Ending (Val library.carrier) :=
  runFixed library.interpretation 0
    (meaning library.interpretation (openAskedAt 1 .nat 3 2) []
      [vectorOfThree 5 9 4, kept, askedValue])

/-- An opening of the code as its position, its item and the bytes of its siblings from the leaf
up. -/
def openingView : Val library.carrier → Option (Nat × Nat × List Nat)
  | .tuple [.nat position, .nat item, .sequence siblings] =>
    (siblings.toList.mapM fun (digest : Val library.carrier) =>
      match digest with
      | .sequence #[.nat value] => some value
      | _ => none).map fun bytes => (position, item, bytes)
  | _ => none

/-- The openings that the run gives at a value kept, viewed. -/
def openedView (kept : Val library.carrier) : Option (List (Nat × Nat × List Nat)) :=
  match openedRun kept with
  | .ok (.sequence openings) => openings.toList.mapM openingView
  | _ => none

-- **`openAsked` at a value kept that no `keep` gives**: the opening of the position 2 with the
-- item 4 and the digests 44 and 55 kept at the places of its siblings, and of the position 0
-- (the slot holds none) with the item 5 and the digests 22 and 66. Nothing is checked against
-- the root 77.
example : openedView unkeptValue = some [(2, 4, [44, 55]), (0, 5, [22, 66])] := by
  decide +kernel
-- The controls: another digest is not what the run gives, and the run gives openings.
example : openedView unkeptValue ≠ some [(2, 4, [44, 56]), (0, 5, [22, 66])] := by
  decide +kernel
example : openedView unkeptValue ≠ none := by decide +kernel

/-- The ground type of an opening of the code at the kind of three. -/
abbrev openingGround : GroundTy :=
  .tuple [.nat, .nat, .sequence 2 fun _ => digestType 1]

/-- The code's openings at a value kept, read by the share's reader of an opening. -/
def codeChunks (kept : Val library.carrier) : Option (List (List UInt8)) :=
  match openedRun kept with
  | .ok (.sequence openings) =>
    openings.toList.mapM fun opening =>
      (decode library.carrier openingGround opening).map
        (treeOpened library.interpretation 0 .nat 2)
  | _ => none

/-- What the tree's opener says at the leaves of a vector and at the value kept that no `keep`
gives, read as a tree by position, at the bound 2 and the position 2 asked. -/
noncomputable def theoryChunks (vector : Val library.carrier) : List (List UInt8) :=
  (chunkOpener library.interpretation 0 1).said vectorLabel
    (vectorLeaves library.interpretation 0 3 vectorLabel vector)
    (fromLevels (keptDigest library.interpretation 1 unkeptValue)
      (vectorDepth (jointAt 3) vectorLabel) 0) 2 [2]

-- **The openings said at that value kept**: the code's openings read by the share's reader are
-- what the theory's opener says of the leaves and of what is kept read by position.
example : codeChunks unkeptValue = some (theoryChunks (vectorOfThree 5 9 4)) := by
  decide +kernel
-- The siblings that the tree read by position gives the position 2, from the root down: the
-- digest 55 of the level of the nodes, then 44 of the level of the leaves.
example : ((fromLevels (keptDigest library.interpretation 1 unkeptValue) 2 0).siblings 2).map
    (fun digest => (digest 0).val) = [55, 44] := by
  decide +kernel
-- The control: at a vector of other items the theory's opener says other chunks.
example : codeChunks unkeptValue ≠ some (theoryChunks (vectorOfThree 5 9 8)) := by
  decide +kernel

/-! ## The openings at what is kept of another vector -/

/-- The openings that `openAsked` gives at the vector 5, 9 and 4 and at what `keep` gives of a
vector, viewed. -/
def openedAtKeep (vector : Val library.carrier) : Option (List (Nat × Nat × List Nat)) :=
  match keptRun vector with
  | .ok kept => openedView kept
  | _ => none

/-- The theory's check of a path of the tree of depth two against a root, at the fixed
functions, of an opening viewed: its siblings are said from the leaf up, and the check reads them
from the root down. -/
def pathAccepted (root : Digest 1) : Nat × Nat × List Nat → Bool
  | (position, item, siblings) =>
    (simulateQ fixedHash (checkOpening (Leaf := ByteArray) (Digest := Digest 1)
      ⟨id, some, fun _ => rfl⟩ 2 root
      ⟨position, leafBytes (.nat item), (siblings.map digestOf).reverse⟩).run).isSome

/-- The root of the vector said, 5, 9 and 4: the theory's root of its leaves at the fixed
functions. -/
noncomputable def saidRoot : Digest 1 := (theoryTree (servingLeaves ![5, 9, 4])).digest

-- **The openings at what `keep` gives of another vector are refused** by the check of a path
-- against the root of the vector said: at the vector 5, 9 and 8 the sibling of the fourth leaf
-- and the second node are other digests.
example : (openedAtKeep (vectorOfThree 5 9 8)).map (·.map (pathAccepted saidRoot)) =
    some [false, false] := by
  decide +kernel
-- The control: at what `keep` gives of the vector said, the same check accepts them.
example : (openedAtKeep (vectorOfThree 5 9 4)).map (·.map (pathAccepted saidRoot)) =
    some [true, true] := by
  decide +kernel

/-! ## The tree of one leaf -/

/-- The digest that `keep` at the length one gives of the vector 7, the one of its one level. -/
def keptOne : Option Nat :=
  match runFixed library.interpretation 0
      (meaning library.interpretation (keepAt 0 1 .nat 1) [] [.sequence #[.nat 7]]) with
  | .ok (.tuple [.sequence #[.sequence #[.nat digest]]]) => some digest
  | _ => none

/-- The openings that `openAsked` at the length one gives at the vector 7, what is kept of one
digest and the slots of the position 0 and then none, viewed. -/
def openedOne : Option (List (Nat × Nat × List Nat)) :=
  match runFixed library.interpretation 0
      (meaning library.interpretation (openAskedAt 1 .nat 1 2) []
        [.sequence #[.nat 7], .tuple [.sequence #[byte 8]],
          .sequence #[.inject 1 (.nat 0), .inject 0 (.tuple [])]]) with
  | .ok (.sequence openings) => openings.toList.mapM openingView
  | _ => none

-- The leaf's digest is one more than its byte; each opening holds no sibling.
example : keptOne = some 8 := by decide +kernel
example : openedOne = some [(0, 7, []), (0, 7, [])] := by decide +kernel

/-! ## The declarations of the programs -/

example : (treeProverPrograms 0 1 .nat 3 2).proverVocabulary = QuodLibrary.Tree.vocabulary 1 :=
  rfl

end

end QuodLibraryTests.Tree.ProverShare
