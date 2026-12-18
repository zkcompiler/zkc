module

public import Demonstrandum.Theory.Provider.HashedBound

/-!
# A second commitment over a hash: a hash tree of any arity

The bound of the game of a provider over a hash (`Hashed.Checking.bounded`) reads a commitment
through what it supplies (`Hashed.Checking.Sound`). The binary hash tree is one commitment
(`Demonstrandum.treeSound`). This module gives another, so that the interface is not the binary
tree's shape: a tree whose node hashes its `arity` children, an opening that carries the
children of each node on its path, and a vector of `arity ^ depth` leaves. Its weight is one
more than the arity, and a check asks one query more than the depth. The bound holds at it
(`ary_bounded`), for any prover's side.
-/

namespace DemonstrandumTests.Theory.Provider.ArityTree

open Quod.Datum Demonstrandum Demonstrandum.Hashed OracleSpec OracleComp

@[expose] public section

section Ary

variable {Leaf Digest : Type} (arity : Nat)

/-- A hash of a leaf, on the left, and of the `arity` children of a node, on the right. -/
abbrev AryHash (Leaf Digest : Type) (arity : Nat) :
    OracleSpec.{0, 0} (Leaf ⊕ (Fin arity → Digest)) :=
  (Leaf ⊕ (Fin arity → Digest)) →ₒ Digest

/-- The digests that a query takes: none for a leaf, the children for a node. -/
def aryChildren : Leaf ⊕ (Fin arity → Digest) → List Digest
  | .inl _ => []
  | .inr children => List.ofFn children

/-- The children of a node with the child at a digit put in place. -/
def place (node : Fin arity → Digest) (digit : Nat) (child : Digest) : Fin arity → Digest :=
  fun slot => if slot.val = digit then child else node slot

/-- The root recomputed from a leaf at a position and the children of each node on its path,
from the root down; the child on the path, at the digit of the position there, is the digest
recomputed below. -/
def aryRoot (leaf : Leaf) :
    List (Fin arity → Digest) → Nat → OracleComp (AryHash Leaf Digest arity) Digest
  | [], _ => liftM ((AryHash Leaf Digest arity).query (.inl leaf))
  | node :: rest, position => do
    let below ← aryRoot leaf rest (position % arity ^ rest.length)
    liftM ((AryHash Leaf Digest arity).query
      (.inr (place arity node (position / arity ^ rest.length) below)))

/-- An opening of a position: the position, its leaf, and the children of each node on its
path, from the root down. -/
structure AryOpening (Leaf Digest : Type) (arity : Nat) where
  position : Nat
  leaf : Leaf
  nodes : List (Fin arity → Digest)

/-- The layout of labels over trees of an arity. -/
structure AryLayout (Label : Type) (Position Reply : Label → Type) (Leaf : Type) (arity : Nat) where
  depth : Label → Nat
  index : (label : Label) → Position label → Fin (arity ^ depth label)
  reply : (label : Label) → Position label → Leaf → Reply label

variable [DecidableEq Digest] {Plain : Type}

/-- The check of an opened plain value against a root at a depth: it reads as an opening of a
position below `arity ^ depth`, with `depth` nodes, whose path recomputes the root. -/
def aryCheck (read : Plain → Option (AryOpening Leaf Digest arity)) (depth : Nat) (root : Digest)
    (plain : Plain) : OptionT (OracleComp (AryHash Leaf Digest arity)) PUnit :=
  match read plain with
  | none => failure
  | some opening =>
    if opening.position < arity ^ depth ∧ opening.nodes.length = depth then do
      let computed ← OptionT.lift (aryRoot arity opening.leaf opening.nodes opening.position)
      if computed = root then pure ⟨⟩ else failure
    else failure

/-- The query of the first entry of a log that answers a digest. -/
def preimage {Query : Type} (digest : Digest) (log : QueryLog (Query →ₒ Digest)) :
    Option Query :=
  log.findSome? fun entry => if (entry.2 : Digest) = digest then some entry.1 else none

/-- In a part of a log whose answers are apart, the preimage of a digest is any query that the
part answers with it. -/
theorem preimage_of_apart {Query : Type} {full part : QueryLog (Query →ₒ Digest)}
    (apart : Apart full) (within : part ⊆ full) {asked : Query} {digest : Digest}
    (member : ⟨asked, digest⟩ ∈ part) : preimage digest part = some asked := by
  refine findSome?_of_agree _ _ _ _ member (by simp) ?_
  rintro ⟨other, reply⟩ inLog
  by_cases same : (reply : Digest) = digest
  · have here : other = asked := apart _ (within inLog) _ (within member) same
    subst here
    simp [same]
  · simp [same]

/-- The vector under a root as the log holds it, at positions given as numbers: through the
node first answered with each digest, down to the leaf first answered with the digest at the
bottom; a fixed leaf where the log has no such preimage. -/
def aryExtract [Inhabited Leaf] (log : QueryLog (AryHash Leaf Digest arity)) :
    Nat → Digest → Nat → Leaf
  | 0, digest, _ =>
    match preimage digest log with
    | some (.inl leaf) => leaf
    | _ => default
  | depth + 1, digest, position =>
    match preimage digest log with
    | some (.inr children) =>
      if inside : position / arity ^ depth < arity then
        aryExtract log depth (children ⟨position / arity ^ depth, inside⟩)
          (position % arity ^ depth)
      else default
    | _ => default

/-- The log holds the path of a leaf at a position, up to a root. -/
def AryPathLogged (log : QueryLog (AryHash Leaf Digest arity)) (leaf : Leaf) :
    List (Fin arity → Digest) → Nat → Digest → Prop
  | [], _, root => ⟨.inl leaf, root⟩ ∈ log
  | node :: rest, position, root =>
    ∃ below, AryPathLogged log leaf rest (position % arity ^ rest.length) below ∧
      ⟨.inr (place arity node (position / arity ^ rest.length) below), root⟩ ∈ log

omit [DecidableEq Digest] in
theorem AryPathLogged.mono {log wider : QueryLog (AryHash Leaf Digest arity)} {leaf : Leaf}
    {nodes : List (Fin arity → Digest)} {position : Nat} {root : Digest}
    (logged : AryPathLogged arity log leaf nodes position root) (within : log ⊆ wider) :
    AryPathLogged arity wider leaf nodes position root := by
  induction nodes generalizing position root with
  | nil => exact within logged
  | cons node rest step =>
    obtain ⟨below, lower, member⟩ := logged
    exact ⟨below, step lower, within member⟩

/-- An opened plain value has its path in the log. -/
def AryLogged (read : Plain → Option (AryOpening Leaf Digest arity)) (depth : Nat) (root : Digest)
    (plain : Plain) (log : QueryLog (AryHash Leaf Digest arity)) : Prop :=
  ∃ opening, read plain = some opening ∧ opening.position < arity ^ depth ∧
    opening.nodes.length = depth ∧
    AryPathLogged arity log opening.leaf opening.nodes opening.position root

section Runs

variable [DecidableEq Leaf] [SampleableType Digest] {Label : Type}
  {before after : State (Leaf ⊕ (Fin arity → Digest)) Digest Label}

/-- The root recomputed along a path leaves the path in the log, with one query for the leaf
and one for each node. -/
theorem aryRoot_logged {leaf : Leaf} {nodes : List (Fin arity → Digest)} {position : Nat}
    {root : Digest} (ran : Runs (aryRoot arity leaf nodes position) before root after) :
    Grows before after (nodes.length + 1) ∧
      AryPathLogged arity after.2.1 leaf nodes position root := by
  induction nodes generalizing position root after with
  | nil =>
    rw [aryRoot] at ran
    exact ran.query_logged
  | cons node rest step =>
    rw [aryRoot] at ran
    obtain ⟨below, middle, lower, top⟩ := ran.bind
    obtain ⟨grows, logged⟩ := step lower
    obtain ⟨further, member⟩ := top.query_logged
    exact ⟨grows.trans further, below, logged.mono arity further.logged, member⟩

/-- An opening that the check accepts has its path in the log, and the check asks at most one
query more than the depth. -/
theorem aryCheck_logged {read : Plain → Option (AryOpening Leaf Digest arity)} {depth : Nat}
    {root : Digest} {plain : Plain} {result : Option PUnit}
    (ran : Runs (aryCheck arity read depth root plain).run before result after) :
    Grows before after (depth + 1) ∧
      (result = some ⟨⟩ → AryLogged arity read depth root plain after.2.1) := by
  unfold aryCheck at ran
  split at ran
  · obtain ⟨rfl, rfl⟩ := Runs.pure_eq (value := none) ran
    exact ⟨Grows.refl _ _, by simp⟩
  · rename_i opening found
    split at ran
    · rename_i valid
      rcases ran.some_bind with ⟨lost, _⟩ | ⟨computed, middle, first, rest⟩
      · rw [OptionT.run_lift] at lost
        obtain ⟨_, _, _, ended⟩ := lost.bind
        cases ended.pure_eq.1
      · rw [OptionT.run_lift] at first
        obtain ⟨digest, reached, path, ended⟩ := first.bind
        obtain ⟨same, rfl⟩ := ended.pure_eq
        cases same
        obtain ⟨grows, logged⟩ := aryRoot_logged arity path
        rw [valid.2] at grows
        split at rest <;> rename_i equal
        · obtain ⟨rfl, rfl⟩ := Runs.pure_eq (value := some (PUnit.unit : PUnit.{1})) rest
          exact ⟨grows, fun _ => ⟨opening, found, valid.1, valid.2, equal ▸ logged⟩⟩
        · obtain ⟨rfl, rfl⟩ := Runs.pure_eq (value := none) rest
          exact ⟨grows, by simp⟩
    · obtain ⟨rfl, rfl⟩ := Runs.pure_eq (value := none) ran
      exact ⟨Grows.refl _ _, by simp⟩

end Runs

/-- **A path of the whole log is a path of the vector extracted at a part.** Where the answers
of the log are apart, at a part of the log that is closed under children and holds every entry
that answers the root, the leaf extracted at the position of a path in the whole log is the leaf
of the path. -/
theorem aryExtract_of_logged [Inhabited Leaf] {full part : QueryLog (AryHash Leaf Digest arity)}
    (apart : Apart full) (within : part ⊆ full) (closed : Closed (aryChildren arity) full part)
    {leaf : Leaf} {nodes : List (Fin arity → Digest)} {position : Nat} {root : Digest}
    (inside : position < arity ^ nodes.length)
    (logged : AryPathLogged arity full leaf nodes position root) (rooted : Rooted root full part) :
    aryExtract arity part nodes.length root position = leaf := by
  induction nodes generalizing position root with
  | nil =>
    have member := rooted _ (show ⟨.inl leaf, root⟩ ∈ full from logged) rfl
    simp only [List.length_nil, aryExtract, preimage_of_apart apart within member]
  | cons node rest step =>
    obtain ⟨below, lower, member⟩ := logged
    have inPart := rooted _ member rfl
    have positive : 0 < arity := by
      rcases Nat.eq_zero_or_pos arity with zero | positive
      · subst zero
        simp at inside
      · exact positive
    have digit : position / arity ^ rest.length < arity := by
      apply Nat.div_lt_of_lt_mul
      simpa [Nat.pow_succ] using inside
    have lowerInside : position % arity ^ rest.length < arity ^ rest.length :=
      Nat.mod_lt _ (pow_pos positive _)
    simp only [List.length_cons]
    rw [aryExtract, preimage_of_apart apart within inPart]
    simp only [digit, ↓reduceDIte, place, ↓reduceIte]
    refine step lowerInside lower fun entry inFull same => closed _ inPart entry inFull ?_
    exact List.mem_ofFn.mpr ⟨⟨_, digit⟩, by simp [place, same]⟩

variable {Label : Type} {Position Reply : Label → Type}
  (read : Plain → Option (AryOpening Leaf Digest arity))
  (layout : AryLayout Label Position Reply Leaf arity)

/-- The verifier side of a hash tree of an arity. -/
def aryChecking [Inhabited Leaf] : Checking (Leaf ⊕ (Fin arity → Digest)) Digest Plain Label
    Position Reply (fun label => Fin (arity ^ layout.depth label) → Leaf) where
  Leaf := Leaf
  index := fun label position => (layout.index label position).val
  reply := layout.reply
  verify := fun label root plain => aryCheck arity read (layout.depth label) root plain
  claimed := fun plain position => (read plain).bind fun opening =>
    if opening.position = position then some opening.leaf else none
  read := fun label leaves position =>
    layout.reply label position (leaves (layout.index label position))
  extract := fun label root log index => aryExtract arity log (layout.depth label) root index.val

/-- **A hash tree of an arity: its share of soundness.** -/
def arySound [Inhabited Leaf] [DecidableEq Leaf] [SampleableType Digest] :
    (aryChecking arity read layout).Sound where
  children := aryChildren arity
  weight := arity + 1
  children_le := fun asked => by cases asked <;> simp [aryChildren]
  cost := fun label => layout.depth label + 1
  Logged := fun label root plain log => AryLogged arity read (layout.depth label) root plain log
  logged_mono := fun logged within => by
    obtain ⟨opening, found, below, length, path⟩ := logged
    exact ⟨opening, found, below, length, path.mono arity within⟩
  verify_logged := fun ran => aryCheck_logged arity ran
  agrees := by
    intro full part label root plain position (leaf : Leaf) apart within closed rooted logged
      claimed
    obtain ⟨opening, found, below, length, path⟩ := logged
    change ((read plain).bind fun opening =>
      if opening.position = (layout.index label position).val then some opening.leaf
      else none) = some leaf at claimed
    rw [found, Option.bind_some, Option.ite_none_right_eq_some, Option.some.injEq] at claimed
    obtain ⟨atPosition, rfl⟩ := claimed
    have extracted := aryExtract_of_logged arity apart within closed
      (by rw [length]; exact below) path rooted
    rw [length] at extracted
    change layout.reply label position opening.leaf = layout.reply label position
      (aryExtract arity part (layout.depth label) root (layout.index label position).val)
    rw [← atPosition, extracted]

/-- The class of the queries of the hash of trees of an arity. -/
def aryHashed : Key := key% "hash"

/-- The loss of a hash tree of an arity: the loss of a provider over a hash at the weight `arity + 1`, with
`height + 1` queries of one check at depth at most `height`. -/
noncomputable def aryLoss (Digest : Type) [Fintype Digest] (arity messages width height : Nat) :
    Budget → ENNReal :=
  loss Digest aryHashed (arity + 1) messages width (height + 1)

/-- **The bound of a hash tree of an arity**, from the bound of a provider over a hash, for any
prover's side. -/
theorem ary_bounded [Inhabited Leaf] [DecidableEq Leaf] [DecidableEq Plain] [DecidableEq Label]
    [Fintype Digest] [SampleableType Digest] {CoinType : Type} {Coin : CoinType → Type}
    [∀ type, SampleableType (Coin type)]
    (prover : Prover (Leaf ⊕ (Fin arity → Digest)) Digest Plain Label Position
      (fun label => Fin (arity ^ layout.depth label) → Leaf) Coin)
    (Context : Type) [DecidableEq Context] (most : Label → Nat) (messages : Nat)
    (drawing : Drawing CoinType Coin) (width height : Nat)
    (narrow : ∀ label, most label ≤ width)
    (shallow : ∀ label, 0 < most label → layout.depth label ≤ height) :
    (((aryChecking arity read layout).provider prover).game Context most messages 1 drawing
      (AryHash Leaf Digest arity).randomOracle ∅ (classes _ aryHashed)).bounded
      (aryLoss Digest arity messages width height) :=
  (aryChecking arity read layout).bounded (arySound arity read layout) prover aryHashed Context
    most messages drawing width (height + 1) narrow
    fun label opened => Nat.succ_le_succ (shallow label opened)

end Ary

/--
info: 'DemonstrandumTests.Theory.Provider.ArityTree.ary_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ary_bounded

end

end DemonstrandumTests.Theory.Provider.ArityTree
