module

public import Demonstrandum.Theory.Provider.Hashed

/-!
# The provider of a binary hash tree

A provider over a hash of a leaf and a hash of two digests (`TreeHash`), generic in the type
of a leaf and in the depth of each label (`Provider.tree`). A payload of a label is a vector of
`2 ^ depth` leaves, and its commitment is the root of its binary hash tree (`buildTree`): a
leaf's digest is the hash of the leaf, a node's the hash of its children's.

The opening phase hears, for each commitment, as many plain values as the bound of its label,
in the order of the commitments, and draws no coin. A plain value is read as an opening
(`TreeOpening`): a position, a leaf and the digests of the siblings along the path from the
root, by a format of the provider (`OpeningFormat`). The check verifies each opening against
its commitment, recomputing the root from the leaf and the siblings (`pathRoot`), and gives
the table that answers exactly the positions it verified (`Hashed.Checking.table`). How a
position of a label is a position of the vector, and how a leaf is a reply there, is a layout
(`TreeLayout`).

A label extracts: the vector under a root is read from the log of the hash, walking down from
the root through the first node hashed to each digest to the first leaf hashed to the digest
at the bottom, with a fixed leaf where the log has no preimage (`extractLeaves`). The prover
keeps the tree of digests, and its prover of the opening phase says, at each commitment, an
opening of each position of the queries recorded at its name, then of the position zero, as many
as the bound (`treeOpenings`). Its law holds (`Provider.tree_opens`): lists of values heard in
turn end at the lists said one after another (`hearEach_advance`, in
`Demonstrandum.Theory.Provider.Opens`), and the openings at a name are all of the payload at
that name, so the table answers each query as that payload reads, whatever the commitments of
the other payloads are.

The provider's theorem (`Provider.treeTheorem`, in `Demonstrandum.Theory.Provider.TreeBound`) is
a route from its game at one opening to no problem, with a loss in the player's budget
(`treeLoss`) under the hash drawn as it is asked. Its depth is bounded only at the labels that
are opened at all: a label with no opening is not checked, so a layout may give a label as deep
a tree as its length needs.
A path verified against a root agrees with the tree extracted at the declaration of the root
unless two entries of the log collide, or a draw of the hash gives a digest already noted: a
root declared, or a child of a node hashed before (`Hashed.Kept`).

The opening phase hears at most the bound of each label at each commitment, so an interaction
compiled at the provider hears at most its own values and that many openings of each handle
that it heard (`Provider.tree_compile_heardAtMost`).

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

/-! ## The provider -/

section Provider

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

/-- The positions that the prover opens at the commitment of a name: those of the queries
recorded at the name, and then the position zero, as many as the bound. -/
def openedPositions (most : Nat) (label : Label) (name : Nat)
    (asked : List ((label : Label) × Nat × Position label)) : List Nat :=
  ((asked.filterMap fun (query : (label : Label) × Nat × Position label) =>
    if query.1 = label ∧ query.2.1 = name then some (layout.index query.1 query.2.2).val
    else none) ++ List.replicate most 0).take most

/-- The prover's openings, for what it committed to in order: at the commitment of each name, a
leaf and its siblings at each position that it opens there. -/
def treeOpenings [Inhabited Leaf]
    (committed : List ((label : Label) × Digest × (Fin (2 ^ layout.depth label) → Leaf) ×
      DigestTree Digest (layout.depth label)))
    (most : Label → Nat) (asked : List ((label : Label) × Nat × Position label)) :
    List Plain :=
  (committed.mapIdx fun name entry =>
    (openedPositions layout (most entry.1) entry.1 name asked).map fun position =>
      format.write ⟨position, leafAt entry.2.2.1 position, entry.2.2.2.siblings position⟩).flatten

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

/-- **The prover's side of the binary hash tree.** The prover keeps the tree of digests of a
vector, commits to its root, and says its openings in the opening phase. -/
abbrev treeProver [Inhabited Leaf] {CoinType : Type} {Coin : CoinType → Type} :
    Hashed.Prover (Leaf ⊕ Digest × Digest) Digest Plain Label Position
      (fun label => Fin (2 ^ layout.depth label) → Leaf) Coin where
  Kept := fun label => DigestTree Digest (layout.depth label)
  commit := fun label leaves =>
    (fun tree => (tree.digest, tree)) <$> buildTree (layout.depth label) leaves
  respond := fun committed most asked =>
    Speaking.sayAll (treeOpenings format layout committed most asked)

/-- **The provider of a binary hash tree**: the provider of a commitment over a hash, at the
tree's two sides. A commitment is the root of the tree of a vector of leaves; the opening phase
hears, for each commitment, as many openings as the bound of its label; the check verifies each
against its root and answers the positions verified. Each label extracts its vector from the
log of the hash. The prover keeps the tree of digests. -/
abbrev Provider.tree [Inhabited Leaf] {CoinType : Type} {Coin : CoinType → Type} :
    Provider (TreeHash Leaf Digest) Plain Label CoinType Coin Position Reply (fun _ => Digest)
      (fun label => Fin (2 ^ layout.depth label) → Leaf) :=
  (treeChecking format layout).provider (treeProver format layout)

end Provider

/-! ## The law of the prover -/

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

variable [DecidableEq Digest] {Plain Label : Type} {Position Reply : Label → Type}
  [DecidableEq Label] (format : OpeningFormat Plain Leaf Digest)
  (layout : TreeLayout Label Position Reply Leaf)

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

/-- The positions that the prover opens at a name are positions of its label's vector. -/
theorem openedPositions_lt (most : Nat) (label : Label) (name : Nat)
    (asked : List ((label : Label) × Nat × Position label)) :
    ∀ position ∈ openedPositions layout most label name asked,
      position < 2 ^ layout.depth label := by
  intro position member
  rcases List.mem_append.mp (List.mem_of_mem_take member) with recorded | padding
  · obtain ⟨query, _, picked⟩ := List.mem_filterMap.mp recorded
    split at picked
    · next at_label =>
      obtain ⟨rfl, _⟩ := at_label
      cases picked
      exact (layout.index query.1 query.2.2).isLt
    · cases picked
  · rw [List.eq_of_mem_replicate padding]
    exact Nat.two_pow_pos _

/-- The prover opens as many positions at a name as the bound. -/
theorem length_openedPositions (most : Nat) (label : Label) (name : Nat)
    (asked : List ((label : Label) × Nat × Position label)) :
    (openedPositions layout most label name asked).length = most := by
  simp [openedPositions]

/-- Within the bound of its label, the position of a query recorded at a name is opened there. -/
theorem mem_openedPositions (most : Nat) (asked : List ((label : Label) × Nat × Position label))
    (query : (label : Label) × Nat × Position label) (member : query ∈ asked)
    (within : asked.countP (fun other => decide (other.1 = query.1)) ≤ most) :
    (layout.index query.1 query.2.2).val ∈ openedPositions layout most query.1 query.2.1 asked := by
  have found : (layout.index query.1 query.2.2).val ∈ asked.filterMap
      fun (other : (label : Label) × Nat × Position label) =>
        if other.1 = query.1 ∧ other.2.1 = query.2.1 then
          some (layout.index other.1 other.2.2).val else none :=
    List.mem_filterMap.mpr ⟨query, member, by simp⟩
  have short : (asked.filterMap
      fun (other : (label : Label) × Nat × Position label) =>
        if other.1 = query.1 ∧ other.2.1 = query.2.1 then
          some (layout.index other.1 other.2.2).val else none).length ≤ most := by
    rw [List.length_filterMap_eq_countP]
    refine le_trans (List.countP_mono_left fun other _ picked => ?_) within
    by_cases at_label : other.1 = query.1 ∧ other.2.1 = query.2.1
    · simp [at_label.1]
    · simp [at_label] at picked
  unfold openedPositions
  rw [List.take_append, List.take_of_length_le short]
  exact List.mem_append_left _ found

variable {CoinType : Type} {Coin : CoinType → Type}

/-- The commitment of the tree provider, where the hash answers as one function: the root of
the tree of the vector, and the tree. -/
theorem tree_commitOf [Inhabited Leaf]
    (entry : (label : Label) × (Fin (2 ^ layout.depth label) → Leaf)) :
    (Provider.tree format layout (CoinType := CoinType) (Coin := Coin)).commitOf answers entry =
      ((simulateQ answers (buildTree (layout.depth entry.1) entry.2)).run.digest,
        (simulateQ answers (buildTree (layout.depth entry.1) entry.2)).run) := by
  simp [Provider.commitOf, Provider.tree, treeProver]

/-- The check of the tree provider, where each opening passes against its root: the table of
the openings at the handles. -/
theorem tree_check [Inhabited Leaf] (handles : Handles Label fun _ => Digest)
    (opened : List (List Plain)) (lengths : opened.length = handles.length)
    (passes : (simulateQ answers ((handles.zip opened).forM fun entry =>
      entry.2.forM (checkOpening format (layout.depth entry.1.1) entry.1.2)).run).run =
        some ⟨⟩) :
    (simulateQ answers ((Provider.tree format layout (CoinType := CoinType)
      (Coin := Coin)).check handles opened).run).run =
      some ((treeChecking format layout).table handles opened) := by
  have passed : (simulateQ answers (forM (handles.zip opened) fun entry =>
      forM entry.2 ((treeChecking format layout).verify entry.1.1 entry.1.2)).run).run =
        some ⟨⟩ := passes
  simp only [lengths, ite_true, OptionT.run_bind, Option.elimM, simulateQ_bind]
  simp [passed]

omit [DecidableEq Digest] [DecidableEq Label] in
/-- A list with its items changed, each then changed at its index, is the list with each item
changed at its index through both. -/
theorem mapIdx_map {Item Mid Last : Type} (change : Item → Mid) (indexed : Nat → Mid → Last)
    (items : List Item) :
    (items.map change).mapIdx indexed =
      items.mapIdx fun index item => indexed index (change item) := by
  apply List.ext_getElem?
  intro index
  simp only [List.getElem?_mapIdx, List.getElem?_map, Option.map_map]
  rfl

omit [DecidableEq Digest] [DecidableEq Label] in
/-- A list changed at each index, and then changed, is the list changed at each index through
both. -/
theorem map_mapIdx {Item Mid Last : Type} (indexed : Nat → Item → Mid) (change : Mid → Last)
    (items : List Item) :
    (items.mapIdx indexed).map change =
      items.mapIdx fun index item => change (indexed index item) := by
  apply List.ext_getElem?
  intro index
  simp only [List.getElem?_mapIdx, List.getElem?_map, Option.map_map]
  rfl

omit [DecidableEq Digest] [DecidableEq Label] in
/-- A list changed at each index by a change that reads no index is the list changed. -/
theorem mapIdx_const {Item Last : Type} (change : Item → Last) (items : List Item) :
    items.mapIdx (fun _ item => change item) = items.map change := by
  apply List.ext_getElem?
  intro index
  simp only [List.getElem?_mapIdx, List.getElem?_map]

/-- **The tree provider's prover passes its check.** It says at the commitment of each name the
positions of the queries recorded at that name, within the bound of its label, each with the
leaf of the payload at that name and the siblings of its position; each recomputes its root, and
the first opening at the position of a query, at its name, has the leaf of the payload there.
No two names share their openings, so the payloads of other names do not enter. -/
theorem Provider.tree_opens [Inhabited Leaf] [DecidableEq CoinType] :
    (Provider.tree format layout (CoinType := CoinType) (Coin := Coin)).Opens := by
  intro answers payloads most asked choose members within
  let P := Provider.tree format layout (CoinType := CoinType) (Coin := Coin)
  let treeOf : (entry : (label : Label) × (Fin (2 ^ layout.depth label) → Leaf)) →
      DigestTree Digest (layout.depth entry.1) := fun entry =>
    (simulateQ answers (buildTree (layout.depth entry.1) entry.2)).run
  let chunkOf : Nat → (label : Label) × (Fin (2 ^ layout.depth label) → Leaf) → List Plain :=
    fun name entry => (openedPositions layout (most entry.1) entry.1 name asked).map
      fun position =>
        format.write ⟨position, leafAt entry.2 position, (treeOf entry).siblings position⟩
  have commits : ∀ entry, P.commitOf answers entry = ((treeOf entry).digest, treeOf entry) :=
    tree_commitOf answers format layout
  have speaks : P.respond (P.commitAll answers payloads) most asked =
      Speaking.sayAll ((payloads.mapIdx chunkOf).flatten) := by
    change Speaking.sayAll (treeOpenings format layout (P.commitAll answers payloads) most
      asked) = _
    congr 1
    unfold treeOpenings Provider.commitAll
    rw [mapIdx_map]
    simp only [commits]
    rfl
  have counts : ((payloads.map (P.handleOf answers)).map fun handle => most handle.1) =
      (payloads.mapIdx chunkOf).map List.length := by
    rw [map_mapIdx, List.map_map]
    simp only [chunkOf, List.length_map, length_openedPositions]
    rw [mapIdx_const]
    rfl
  change Ends (hearEach ((payloads.map (P.handleOf answers)).map fun handle => most handle.1))
    _ (Speaking.said (answering answers) _ (P.respond (P.commitAll answers payloads) most
      asked) [])
  rw [speaks, counts, Speaking.said_sayAll_alone]
  refine ⟨(), _, payloads.mapIdx chunkOf, rfl, hearEach_advance _, ?_⟩
  have rowAt : ∀ name entry, payloads[name]? = some entry →
      ((payloads.map (P.handleOf answers)).zip (payloads.mapIdx chunkOf))[name]? =
        some (P.handleOf answers entry, chunkOf name entry) := by
    intro name entry found
    rw [List.getElem?_zip_eq_some]
    simp [List.getElem?_map, List.getElem?_mapIdx, found]
  refine ⟨(treeChecking format layout).table (payloads.map (P.handleOf answers))
    (payloads.mapIdx chunkOf), ?_, ?_⟩
  · have passes : (simulateQ answers (((payloads.map (P.handleOf answers)).zip
        (payloads.mapIdx chunkOf)).forM fun entry =>
          entry.2.forM (checkOpening format (layout.depth entry.1.1) entry.1.2)).run).run =
            some ⟨⟩ := by
      refine forM_passes answers _ _ fun item member => ?_
      obtain ⟨name, found⟩ := List.mem_iff_getElem?.mp member
      obtain ⟨atHandle, atChunk⟩ := List.getElem?_zip_eq_some.mp found
      rw [List.getElem?_map] at atHandle
      rw [List.getElem?_mapIdx] at atChunk
      obtain ⟨entry, inPayloads, handleSame⟩ := Option.map_eq_some_iff.mp atHandle
      rw [inPayloads] at atChunk
      have chunkSame : chunkOf name entry = item.2 := Option.some.inj atChunk
      refine forM_passes answers _ _ fun plain inside => ?_
      rw [← chunkSame] at inside
      obtain ⟨position, opened, rfl⟩ := List.mem_map.mp inside
      have handle : item.1.2 = (treeOf entry).digest := by
        rw [← handleSame]
        simp only [Provider.handleOf, commits]
      have label : item.1.1 = entry.1 := by rw [← handleSame]; rfl
      rw [handle, label]
      exact checkOpening_passes answers format _ entry.2 position
        (openedPositions_lt layout _ _ _ _ position opened)
    exact tree_check answers format layout _ _ (by simp) passes
  · intro query member payload found
    have opened := mem_openedPositions layout (most query.1) asked query member
      (within query.1)
    have leaf : leafAt payload (layout.index query.1 query.2.2).val =
        payload (layout.index query.1 query.2.2) := by simp [leafAt]
    have inChunk : (treeChecking format layout).leafOpened (layout.index query.1 query.2.2).val
        (chunkOf query.2.1 ⟨query.1, payload⟩) =
          some (payload (layout.index query.1 query.2.2)) := by
      unfold Hashed.Checking.leafOpened treeChecking
      rw [List.findSome?_map]
      refine findSome?_of_agree _ _ _ _ opened ?_ fun position _ => ?_
      · simp [format.read_write, leaf]
      · by_cases same : position = (layout.index query.1 query.2.2).val
        · subst same
          right
          simp [format.read_write, leaf]
        · left
          simp [format.read_write, same]
    simp only [Hashed.Checking.table, rowAt _ _ found, Option.bind_some]
    change Option.map _ (if query.1 = query.1 then _ else none) = _
    rw [ite_eq_left rfl, inChunk]
    rfl

end Law

/-- Lists of values heard in turn hear before any coin: they draw none. -/
theorem hearEach_hearsFirst {Message CoinType : Type} {Coin : CoinType → Type} :
    (counts : List Nat) → (hearEach counts : Hearing Message CoinType Coin _).HearsFirst
  | [] => trivial
  | 0 :: rest => by
    have first := hearEach_hearsFirst (Message := Message) (Coin := Coin) rest
    change ((hearEach rest).map ([] :: ·) : Hearing Message CoinType Coin _).HearsFirst
    revert first
    cases hearEach rest <;> simp [Hearing.map, Hearing.HearsFirst]
  | (_ + 1) :: _ => trivial

/-- The opening phase of the tree provider hears before it draws a coin: it draws none. -/
theorem Provider.tree_hearsFirst {Leaf Digest Plain Label : Type} {Position Reply : Label → Type}
    [DecidableEq Digest] [DecidableEq Label] [Inhabited Leaf]
    (format : OpeningFormat Plain Leaf Digest) (layout : TreeLayout Label Position Reply Leaf)
    {CoinType : Type} {Coin : CoinType → Type} (handles : Handles Label fun _ => Digest)
    (most : Label → Nat) :
    ((Provider.tree format layout (CoinType := CoinType) (Coin := Coin)).opening handles
      most).HearsFirst :=
  hearEach_hearsFirst _

/-- The opening phase of the tree provider at the commitments of at most `count` handles, at a
bound of at most `width` openings of each label, hears at most `count * width` values. -/
theorem Provider.tree_opening_heardAtMost {Leaf Digest Plain Label : Type}
    {Position Reply : Label → Type} [DecidableEq Digest] [DecidableEq Label] [Inhabited Leaf]
    (format : OpeningFormat Plain Leaf Digest) (layout : TreeLayout Label Position Reply Leaf)
    {CoinType : Type} {Coin : CoinType → Type} (handles : Handles Label fun _ => Digest)
    (most : Label → Nat) (count width : Nat) (narrow : ∀ label, most label ≤ width)
    (few : handles.length ≤ count) :
    ((Provider.tree format layout (CoinType := CoinType) (Coin := Coin)).opening handles
      most).heardAtMost (count * width) := by
  refine Hearing.heardAtMost_mono _ _ _ (hearEach_heardAtMost _) ?_
  have summed := List.sum_le_length_nsmul (handles.map fun handle => most handle.1) width
    (by simpa using fun _ label _ _ same => same ▸ narrow label)
  rw [List.length_map, smul_eq_mul] at summed
  exact summed.trans (Nat.mul_le_mul_right width few)

/-- **The values heard by an interaction compiled at the tree provider.** An interaction at
names that hears at most `count` values, compiled at a bound of at most `width` openings of
each label, hears at most `count + count * width` values: at most `count` handles are heard. -/
theorem Provider.tree_compile_heardAtMost {Leaf Digest Plain Label : Type}
    {Position Reply : Label → Type} [DecidableEq Digest] [DecidableEq Label] [Inhabited Leaf]
    (format : OpeningFormat Plain Leaf Digest) (layout : TreeLayout Label Position Reply Leaf)
    {CoinType : Type} {Coin : CoinType → Type} {Claim View Output : Type} (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (count width : Nat) (heard : ∀ claim, (names.hearing claim).heardAtMost count)
    (narrow : ∀ label, most label ≤ width) (claim : Claim) :
    (((Provider.tree format layout (CoinType := CoinType) (Coin := Coin)).compile most
      names).hearing claim).heardAtMost (count + count * width) :=
  Provider.compile_heardAtMost _ most names count (count * width) heard
    (fun handles few => Provider.tree_opening_heardAtMost format layout handles most count width
      narrow few) claim

/-! ## The provider's theorem -/

section Theorem

/-- The class of the queries of the hash of the trees. -/
def treeHashed : Key := key% "hash"

/-- Every query of the hash of the trees is counted. -/
def treeClasses (Leaf Digest : Type) : List (Key × (Leaf ⊕ Digest × Digest → Bool)) :=
  Hashed.classes (Leaf ⊕ Digest × Digest) treeHashed

/-- The digests that a query of the hash of the trees takes: none for a leaf, and the two
children for a node. -/
def treeChildren {Leaf Digest : Type} (asked : Leaf ⊕ Digest × Digest) : List Digest :=
  match asked with
  | .inl _ => []
  | .inr (left, right) => [left, right]

/-- The loss of the tree provider's game at one opening: the loss of a provider over a hash
(`Hashed.loss`) at the weight three, an answer and two children, and at `height + 1` queries of
one check, the leaf and a node at each level. At most `asked` queries of the hash are logged:
the player's, and the check's for each of at most `width` openings of each of at most `messages`
commitments. At most `noted` roots are noted: those declared, and the commitments given. Each
query drawn afresh gives, with at most `3 * asked + noted` over the size of the range, a digest
of the log, a child of a node hashed before, or a root noted. -/
noncomputable def treeLoss (Digest : Type) [Fintype Digest] (messages width height : Nat)
    (budget : Budget) : ENNReal :=
  Hashed.loss Digest treeHashed 3 messages width (height + 1) budget

end Theorem

end

end Demonstrandum
