module

public import Demonstrandum.Theory.Provider.Hashed

/-!
# The binary hash tree

A hash of a leaf and a hash of two digests, as one function (`TreeHash`), generic in the type of
a leaf. The binary hash tree of a vector of `2 ^ depth` leaves (`buildTree`): a leaf's digest is
the hash of the leaf, a node's the hash of its children's. An opening (`TreeOpening`) is a
position, a leaf and the digests of the siblings along the path from the root, written as a plain
value by a format (`OpeningFormat`); its check recomputes the root from the leaf and the siblings
(`pathRoot`, `checkOpening`). Where the hash answers as one function, an opening of a leaf of a
vector with the siblings of its position in the tree passes the check against the root
(`checkOpening_passes`).

The vector under a root is read from the log of the hash, walking down from the root through the
first node hashed to each digest to the first leaf hashed to the digest at the bottom, with a
fixed leaf where the log has no preimage (`extractLeaves`). A path verified against a root agrees
with the tree extracted at the declaration of the root unless two entries of the log collide, or a
draw of the hash gives a digest noted before: a root declared, or a child of a node hashed before
(`treeChildren`, `Hashed.Kept`).

How a position of a label is a position of the vector, and how a leaf is a reply there, is a layout
(`TreeLayout`); the check and the extraction at a layout are one side of a commitment over a hash
(`treeChecking`). The rules of the tree over which an interaction is compiled are
`Demonstrandum.Opening.Tree.hash`.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/-! ## The hash and the trees -/

section Trees

variable {Leaf Digest : Type}

/-- A hash of a leaf, on the left, and of two digests, on the right, to a digest. -/
abbrev TreeHash (Leaf Digest : Type) : OracleSpec.{0, 0} (Leaf ⊕ Digest × Digest) :=
  (Leaf ⊕ Digest × Digest) →ₒ Digest

/-- The digest of a leaf, asked. -/
def hashLeaf (leaf : Leaf) : OracleComp (TreeHash Leaf Digest) Digest :=
  liftM ((TreeHash Leaf Digest).query (.inl leaf))

/-- The digest of two digests, asked. -/
def hashNode (left right : Digest) : OracleComp (TreeHash Leaf Digest) Digest :=
  liftM ((TreeHash Leaf Digest).query (.inr (left, right)))

/-- A tree of digests of a depth: a leaf's digest, or a node's digest with its two subtrees. -/
inductive DigestTree (Digest : Type) : Nat → Type where
  | leaf (digest : Digest) : DigestTree Digest 0
  | node {depth : Nat} (digest : Digest) (left right : DigestTree Digest depth) :
      DigestTree Digest (depth + 1)

/-- The digest at the root of a tree. -/
def DigestTree.digest {depth : Nat} : DigestTree Digest depth → Digest
  | .leaf digest => digest
  | .node digest _ _ => digest

/-- The digests of the siblings along the path to a position, from the root down. -/
def DigestTree.siblings : {depth : Nat} → DigestTree Digest depth → Nat → List Digest
  | 0, .leaf _, _ => []
  | depth + 1, .node _ left right, position =>
    if position < 2 ^ depth then right.digest :: left.siblings position
    else left.digest :: right.siblings (position - 2 ^ depth)

/-- A position of a half is a position of the whole. -/
theorem lower_lt {depth : Nat} (index : Fin (2 ^ depth)) : index.val < 2 ^ (depth + 1) := by
  have := index.isLt
  rw [Nat.pow_succ]
  omega

/-- A position of a half, after the first half, is a position of the whole. -/
theorem upper_lt {depth : Nat} (index : Fin (2 ^ depth)) :
    index.val + 2 ^ depth < 2 ^ (depth + 1) := by
  have := index.isLt
  rw [Nat.pow_succ]
  omega

/-- The first half of a vector of `2 ^ (depth + 1)` items. -/
def lowerHalf {Item : Type} {depth : Nat} (items : Fin (2 ^ (depth + 1)) → Item) :
    Fin (2 ^ depth) → Item :=
  fun index => items ⟨index.val, lower_lt index⟩

/-- The second half of a vector of `2 ^ (depth + 1)` items. -/
def upperHalf {Item : Type} {depth : Nat} (items : Fin (2 ^ (depth + 1)) → Item) :
    Fin (2 ^ depth) → Item :=
  fun index => items ⟨index.val + 2 ^ depth, upper_lt index⟩

/-- Two halves as one vector. -/
def joinHalves {Item : Type} {depth : Nat} (lower upper : Fin (2 ^ depth) → Item) :
    Fin (2 ^ (depth + 1)) → Item :=
  fun index =>
    if below : index.val < 2 ^ depth then lower ⟨index.val, below⟩
    else upper ⟨index.val - 2 ^ depth, by
      have bound := index.isLt
      have doubled : 2 ^ (depth + 1) = 2 ^ depth * 2 := Nat.pow_succ 2 depth
      omega⟩

/-- The binary hash tree of a vector of `2 ^ depth` leaves, asked. -/
def buildTree : (depth : Nat) → (Fin (2 ^ depth) → Leaf) →
    OracleComp (TreeHash Leaf Digest) (DigestTree Digest depth)
  | 0, leaves => DigestTree.leaf <$> hashLeaf (leaves ⟨0, Nat.two_pow_pos 0⟩)
  | depth + 1, leaves => do
    let left ← buildTree depth (lowerHalf leaves)
    let right ← buildTree depth (upperHalf leaves)
    let digest ← hashNode left.digest right.digest
    pure (.node digest left right)

/-- The root recomputed from a leaf at a position and the digests of its siblings, from the
root down, asked from the leaf up. -/
def pathRoot (leaf : Leaf) : List Digest → Nat → OracleComp (TreeHash Leaf Digest) Digest
  | [], _ => hashLeaf leaf
  | sibling :: rest, position =>
    if position < 2 ^ rest.length then do
      let below ← pathRoot leaf rest position
      hashNode below sibling
    else do
      let below ← pathRoot leaf rest (position - 2 ^ rest.length)
      hashNode sibling below

/-! ## Extraction from the log -/

variable [DecidableEq Digest]

/-- The first leaf that the log hashed to a digest. -/
def leafOf (digest : Digest) (log : QueryLog (TreeHash Leaf Digest)) : Option Leaf :=
  log.findSome? fun entry =>
    match entry.1 with
    | .inl leaf => if entry.2 = digest then some leaf else none
    | .inr _ => none

/-- The first two digests that the log hashed to a digest. -/
def nodeOf (digest : Digest) (log : QueryLog (TreeHash Leaf Digest)) : Option (Digest × Digest) :=
  log.findSome? fun entry =>
    match entry.1 with
    | .inl _ => none
    | .inr children => if entry.2 = digest then some children else none

/-- The vector under a root as the log holds it: through the first node hashed to each digest
down to the first leaf hashed to the digest at the bottom; a fixed leaf where the log has no
preimage. -/
def extractLeaves [Inhabited Leaf] (log : QueryLog (TreeHash Leaf Digest)) :
    (depth : Nat) → Digest → Fin (2 ^ depth) → Leaf
  | 0, digest => fun _ => (leafOf digest log).getD default
  | depth + 1, digest =>
    match nodeOf digest log with
    | some (left, right) =>
      joinHalves (extractLeaves log depth left) (extractLeaves log depth right)
    | none => fun _ => default

end Trees

/-! ## Openings, their format and the layout of labels -/

/-- An opening of a position of a tree: the position, its leaf, and the digests of the
siblings along its path, from the root down. -/
structure TreeOpening (Leaf Digest : Type) where
  position : Nat
  leaf : Leaf
  siblings : List Digest
  deriving DecidableEq

/-- How an opening is a plain value, and read back. -/
structure OpeningFormat (Plain Leaf Digest : Type) where
  write : TreeOpening Leaf Digest → Plain
  read : Plain → Option (TreeOpening Leaf Digest)
  read_write : ∀ opening, read (write opening) = some opening

/-- Openings heard as themselves. -/
def OpeningFormat.self (Leaf Digest : Type) :
    OpeningFormat (TreeOpening Leaf Digest) Leaf Digest where
  write := id
  read := some
  read_write := fun _ => rfl

/-- The layout of labels over trees: the depth of each label, the position of the vector that
a position of a label reads, and the reply of a leaf there. -/
structure TreeLayout (Label : Type) (Position Reply : Label → Type) (Leaf : Type) where
  depth : Label → Nat
  index : (label : Label) → Position label → Fin (2 ^ depth label)
  reply : (label : Label) → Position label → Leaf → Reply label

/-- Labels whose positions are the positions of their vectors and whose replies are leaves. -/
def TreeLayout.whole {Label : Type} (Leaf : Type) (depth : Label → Nat) :
    TreeLayout Label (fun label => Fin (2 ^ depth label)) (fun _ => Leaf) Leaf where
  depth := depth
  index := fun _ position => position
  reply := fun _ _ leaf => leaf

/-! ## The check of an opening -/

section Check

variable {Leaf Digest Plain Label : Type} {Position Reply : Label → Type}
  [DecidableEq Digest] [DecidableEq Label]
  (format : OpeningFormat Plain Leaf Digest) (layout : TreeLayout Label Position Reply Leaf)

/-- The check of an opened plain value against a root at a depth: it reads as an opening of a
position below `2 ^ depth`, with `depth` siblings, whose path recomputes the root. -/
def checkOpening (depth : Nat) (root : Digest) (plain : Plain) :
    OptionT (OracleComp (TreeHash Leaf Digest)) PUnit :=
  match format.read plain with
  | none => failure
  | some opening =>
    if opening.position < 2 ^ depth ∧ opening.siblings.length = depth then do
      let computed ← OptionT.lift (pathRoot opening.leaf opening.siblings opening.position)
      if computed = root then pure ⟨⟩ else failure
    else failure

/-- The leaf at a position given as a number; a fixed leaf beyond the vector. -/
def leafAt [Inhabited Leaf] {depth : Nat} (leaves : Fin (2 ^ depth) → Leaf) (position : Nat) :
    Leaf :=
  if inside : position < 2 ^ depth then leaves ⟨position, inside⟩ else default

/-- **The verifier's side of the binary hash tree.** A position of a label reads the position of
the vector that the layout gives; a plain value is checked as an opening against a root at the
depth of the label, and opens a position where it reads as an opening there; a payload answers
by the layout; the vector under a root is extracted from the log of the hash. -/
abbrev treeChecking [Inhabited Leaf] :
    Hashed.Checking (Leaf ⊕ Digest × Digest) Digest Plain Label Position Reply
      (fun label => Fin (2 ^ layout.depth label) → Leaf) where
  Leaf := Leaf
  index := fun label position => (layout.index label position).val
  reply := layout.reply
  verify := fun label root plain => checkOpening format (layout.depth label) root plain
  claimed := fun plain position => (format.read plain).bind fun opening =>
    if opening.position = position then some opening.leaf else none
  read := fun label leaves position =>
    layout.reply label position (leaves (layout.index label position))
  extract := fun label root log => extractLeaves log (layout.depth label) root

end Check

/-! ## The openings of a tree pass -/

section Law

variable {Leaf Digest : Type} (answers : QueryImpl (TreeHash Leaf Digest) Id)

/-- The tree of a vector of `2 ^ (depth + 1)` leaves, where the hash answers as one function: a
node of the trees of its halves, with the answer at their roots. -/
theorem buildTree_succ_run (depth : Nat) (leaves : Fin (2 ^ (depth + 1)) → Leaf) :
    (simulateQ answers (buildTree depth.succ leaves)).run =
      .node (answers (.inr ((simulateQ answers (buildTree depth (lowerHalf leaves))).run.digest,
          (simulateQ answers (buildTree depth (upperHalf leaves))).run.digest)))
        (simulateQ answers (buildTree depth (lowerHalf leaves))).run
        (simulateQ answers (buildTree depth (upperHalf leaves))).run := by
  simp [buildTree, hashNode]
  rfl

/-- A leaf of a vector and the siblings of its position in the tree, where the hash answers as
one function, recompute the root; there are as many siblings as the depth. -/
theorem pathRoot_buildTree :
    (depth : Nat) → (leaves : Fin (2 ^ depth) → Leaf) → (position : Nat) →
      (inside : position < 2 ^ depth) →
      ((simulateQ answers (buildTree depth leaves)).run.siblings position).length = depth ∧
        (simulateQ answers (pathRoot (leaves ⟨position, inside⟩)
          ((simulateQ answers (buildTree depth leaves)).run.siblings position) position)).run =
          (simulateQ answers (buildTree depth leaves)).run.digest
  | 0, leaves, position, inside => by
    have zero : position = 0 := by simpa using inside
    subst zero
    simp [buildTree, hashLeaf, DigestTree.siblings, pathRoot, DigestTree.digest]
  | depth + 1, leaves, position, inside => by
    rw [buildTree_succ_run]
    by_cases below : position < 2 ^ depth
    · obtain ⟨length, root⟩ := pathRoot_buildTree depth (lowerHalf leaves) position below
      simp only [DigestTree.siblings, below, ite_true, List.length_cons, length, pathRoot,
        DigestTree.digest]
      refine ⟨trivial, ?_⟩
      simp only [simulateQ_bind, hashNode, simulateQ_spec_query]
      change (answers (.inr ((simulateQ answers (pathRoot (lowerHalf leaves ⟨position, below⟩)
        _ position)).run, _))) = _
      rw [root]
      rfl
    · have upper : position - 2 ^ depth < 2 ^ depth := by
        have doubled : 2 ^ (depth + 1) = 2 ^ depth * 2 := Nat.pow_succ 2 depth
        omega
      obtain ⟨length, root⟩ :=
        pathRoot_buildTree depth (upperHalf leaves) (position - 2 ^ depth) upper
      have same : leaves ⟨position, inside⟩ = upperHalf leaves ⟨position - 2 ^ depth, upper⟩ := by
        simp only [upperHalf]
        congr 2
        omega
      simp only [DigestTree.siblings, below, ite_false, List.length_cons, length, pathRoot,
        DigestTree.digest, same]
      refine ⟨trivial, ?_⟩
      simp only [simulateQ_bind, hashNode, simulateQ_spec_query]
      change (answers (.inr (_, (simulateQ answers (pathRoot (upperHalf leaves
        ⟨position - 2 ^ depth, upper⟩) _ (position - 2 ^ depth))).run))) = _
      rw [root]
      rfl

variable [DecidableEq Digest] {Plain : Type} (format : OpeningFormat Plain Leaf Digest)

/-- An opening of a leaf of a vector with the siblings of its position in the tree, where the
hash answers as one function, passes the check against the root. -/
theorem checkOpening_passes [Inhabited Leaf] (depth : Nat) (leaves : Fin (2 ^ depth) → Leaf)
    (position : Nat) (inside : position < 2 ^ depth) :
    (simulateQ answers (checkOpening format depth
      (simulateQ answers (buildTree depth leaves)).run.digest
      (format.write ⟨position, leafAt leaves position,
        (simulateQ answers (buildTree depth leaves)).run.siblings position⟩)).run).run =
      some ⟨⟩ := by
  obtain ⟨length, root⟩ := pathRoot_buildTree answers depth leaves position inside
  have leaf : leafAt leaves position = leaves ⟨position, inside⟩ := by simp [leafAt, inside]
  unfold checkOpening
  rw [format.read_write]
  simp only [inside, length, and_self, ite_true, leaf]
  simp [root]

end Law

/-- The digests that a query of the hash of the trees takes: none for a leaf, and the two
children for a node. -/
def treeChildren {Leaf Digest : Type} (asked : Leaf ⊕ Digest × Digest) : List Digest :=
  match asked with
  | .inl _ => []
  | .inr (left, right) => [left, right]

end

end Demonstrandum
