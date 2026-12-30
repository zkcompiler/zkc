module

public import QuodLibrary.Commitment.Interfaces
public import QuodLibrary.Digest.Spec
public import QuodLibrary.HashTree.Datum
public import Demonstrandum.Theory.Hash.Tree

/-!
# The hashes, the rows and the leaves of a tree of the theory

The fixed functions of the tree's two operations are one function of the theory (`TreeAnswers`):
the hash of a leaf at bytes and of a node at two digests, asked as operations at values (`askAt`),
give the theory's answers, written. A tree of the theory is kept as its rows (`rowsOf`): every level
but the root, the leaves first. Its leaves are the answers in their format and empty leaves past the
length (`leavesOf`).
-/

@[expose] public section

namespace QuodLibrary.Commitment

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment

variable {v : Vocabulary} (I : Interpretation v)

/-- The fixed functions of the tree's two operations, as one function of the theory. -/
structure TreeAnswers (use : Key) (width : Nat) (digest : GroundTy)
    (fixed : (operation : Operation I) → Option (El I.carrier operation.reply))
    (answers : QueryImpl (TreeHash (List UInt8) (El I.carrier digest)) Id) : Prop where
  /-- The type is that of what the hashes reply. -/
  type : digest = QuodLibrary.Digest.digestType width
  /-- The hash of a leaf, asked at bytes, gives the answer at the bytes, written. -/
  leaf : ∀ bytes : ByteArray, simulateQ (fixedAll I fixed)
    (askAt I (QuodLibrary.HashTree.leafHash use width).key [.bytes bytes]) =
      some (encode I.carrier digest (answers (.inl bytes.data.toList)))
  /-- The hash of a node, asked at two digests written, gives the answer at the two, written. -/
  node : ∀ left right, simulateQ (fixedAll I fixed)
    (askAt I (QuodLibrary.HashTree.nodeHash use width).key
      [encode I.carrier digest left, encode I.carrier digest right]) =
      some (encode I.carrier digest (answers (.inr (left, right))))

/-- A tree of the theory as the rows that the code keeps: every level but the root, the leaves
first. -/
def rowsOf {Digest : Type} : {depth : Nat} → DigestTree Digest depth → List (List Digest)
  | 0, .leaf _ => []
  | _ + 1, .node _ left right =>
    (List.zipWith (· ++ ·) (rowsOf left) (rowsOf right)) ++ [[left.digest, right.digest]]

/-- The leaves of the theory's tree: each answer in its format, and empty leaves past the
length. -/
def leavesOf (profile : Nat) {item : GroundTy} (items : List (El I.carrier item)) (depth : Nat) :
    Fin (2 ^ depth) → List UInt8 :=
  fun place => (items[place.val]?.map (writeValue I.formats profile item)).getD []

end QuodLibrary.Commitment

end
