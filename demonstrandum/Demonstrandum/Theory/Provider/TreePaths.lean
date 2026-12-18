module

public import Demonstrandum.Theory.Provider.Tree

/-!
# Paths of the log of the tree's hash

What the binary hash tree shows of the log of its hash, for the soundness of its provider.

A path in the log (`PathLogged`): the log holds the query of the leaf and the query of every
node above it, up to a root. Where the answers of a log are apart (`Hashed.Apart`), the
extraction finds exactly these queries; and a part of the log that is closed under the children
of its nodes, and holds every entry that answers the root, holds the whole path, so the leaf
extracted at the position is the leaf of the path (`extractLeaves_of_logged`).

A run of the check under the hash that logs its queries (`Hashed.Runs`) adds queries to the log
and notes nothing (`Hashed.Grows`), one query for the leaf and one for each sibling of a path
(`pathRoot_logged`). An opening that the check accepts has its path in the log afterwards
(`checkOpening_logged`).

SKELETON: real.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

variable {Leaf Digest Plain Label : Type} {Position Reply : Label → Type}

/-! ## A path in the log -/

/-- The log holds the path of a leaf at a position with the digests of its siblings, from the
root down, up to a root: the query of the leaf, and the query of each node above it. An entry
of the log may be of any time: the order of the log is not read. -/
def PathLogged (log : QueryLog (TreeHash Leaf Digest)) (leaf : Leaf) :
    List Digest → Nat → Digest → Prop
  | [], _, root => ⟨.inl leaf, root⟩ ∈ log
  | sibling :: rest, position, root =>
    if position < 2 ^ rest.length then
      ∃ below, PathLogged log leaf rest position below ∧ ⟨.inr (below, sibling), root⟩ ∈ log
    else
      ∃ below, PathLogged log leaf rest (position - 2 ^ rest.length) below ∧
        ⟨.inr (sibling, below), root⟩ ∈ log

/-- A path in a log is a path in a log that holds it. -/
theorem PathLogged.mono {log wider : QueryLog (TreeHash Leaf Digest)} {leaf : Leaf}
    {siblings : List Digest} {position : Nat} {root : Digest}
    (logged : PathLogged log leaf siblings position root) (within : log ⊆ wider) :
    PathLogged wider leaf siblings position root := by
  induction siblings generalizing position root with
  | nil => exact within logged
  | cons sibling rest step =>
    rw [PathLogged] at logged ⊢
    split <;> rename_i below
    · rw [ite_eq_left below] at logged
      obtain ⟨digest, lower, member⟩ := logged
      exact ⟨digest, step lower, within member⟩
    · rw [ite_eq_right below] at logged
      obtain ⟨digest, lower, member⟩ := logged
      exact ⟨digest, step lower, within member⟩

/-- Where the answers of a log are apart, a leaf that a part of the log hashed to a digest is
the leaf that the part gives for the digest. -/
theorem leafOf_of_logged [DecidableEq Digest] {full log : QueryLog (TreeHash Leaf Digest)}
    (apart : Hashed.Apart full) (within : log ⊆ full)
    {leaf : Leaf} {digest : Digest} (member : ⟨.inl leaf, digest⟩ ∈ log) :
    leafOf digest log = some leaf := by
  refine findSome?_of_agree _ _ _ _ member (by simp) ?_
  rintro ⟨asked, reply⟩ inLog
  by_cases same : (reply : Digest) = digest
  · have here : asked = .inl leaf := apart _ (within inLog) _ (within member) same
    subst asked
    simp [same]
  · cases asked <;> simp [same]

/-- Where the answers of a log are apart, two digests that a part of the log hashed to a digest
are the children that the part gives for the digest. -/
theorem nodeOf_of_logged [DecidableEq Digest] {full log : QueryLog (TreeHash Leaf Digest)}
    (apart : Hashed.Apart full) (within : log ⊆ full)
    {left right digest : Digest} (member : ⟨.inr (left, right), digest⟩ ∈ log) :
    nodeOf digest log = some (left, right) := by
  refine findSome?_of_agree _ _ _ _ member (by simp) ?_
  rintro ⟨asked, reply⟩ inLog
  by_cases same : (reply : Digest) = digest
  · have here : asked = .inr (left, right) := apart _ (within inLog) _ (within member) same
    subst asked
    simp [same]
  · cases asked <;> simp [same]

/-- **A path of the whole log is a path of the vector extracted at a part.** Where the answers
of the log are apart, at a part of the log that is closed under the children of its nodes and
holds every entry that answers the root, the leaf extracted at the position of a path in the
whole log up to the root is the leaf of the path. The part need not be a prefix of the log. -/
theorem extractLeaves_of_logged [DecidableEq Digest] [Inhabited Leaf]
    {full : QueryLog (TreeHash Leaf Digest)} (apart : Hashed.Apart full)
    (log : QueryLog (TreeHash Leaf Digest)) (within : log ⊆ full)
    (closed : ∀ left right digest, ⟨.inr (left, right), digest⟩ ∈ log →
      ∀ entry ∈ full, entry.2 = left ∨ entry.2 = right → entry ∈ log)
    {leaf : Leaf} {siblings : List Digest} {position : Nat} {root : Digest}
    (inside : position < 2 ^ siblings.length)
    (logged : PathLogged full leaf siblings position root)
    (rooted : ∀ entry ∈ full, entry.2 = root → entry ∈ log) :
    extractLeaves log siblings.length root ⟨position, inside⟩ = leaf := by
  induction siblings generalizing position root with
  | nil =>
    rw [PathLogged] at logged
    simp only [List.length_nil, extractLeaves,
      leafOf_of_logged apart within (rooted _ logged rfl), Option.getD_some]
  | cons sibling rest step =>
    rw [PathLogged] at logged
    simp only [List.length_cons] at inside ⊢
    rw [extractLeaves]
    split at logged
    · rename_i below
      obtain ⟨digest, lower, member⟩ := logged
      have inLog := rooted _ member rfl
      rw [nodeOf_of_logged apart within inLog]
      simpa only [joinHalves, dite_eq_left below] using step below lower
        (fun entry inFull same => closed digest sibling root inLog entry inFull (Or.inl same))
    · rename_i above
      obtain ⟨digest, lower, member⟩ := logged
      have inLog := rooted _ member rfl
      rw [nodeOf_of_logged apart within inLog]
      rw [Nat.pow_succ] at inside
      have upper : position - 2 ^ rest.length < 2 ^ rest.length := by omega
      simpa only [joinHalves, dite_eq_right above] using step upper lower
        (fun entry inFull same => closed sibling digest root inLog entry inFull (Or.inr same))

/-- An opened plain value has its path in the log: it reads as an opening of a position below
`2 ^ depth`, with `depth` siblings, whose path up to the root the log holds. -/
def OpeningLogged (format : OpeningFormat Plain Leaf Digest) (depth : Nat) (root : Digest)
    (plain : Plain) (log : QueryLog (TreeHash Leaf Digest)) : Prop :=
  ∃ opening, format.read plain = some opening ∧ opening.position < 2 ^ depth ∧
    opening.siblings.length = depth ∧
    PathLogged log opening.leaf opening.siblings opening.position root

/-- An opening with its path in a log has its path in a log that holds it. -/
theorem OpeningLogged.mono {format : OpeningFormat Plain Leaf Digest} {depth : Nat}
    {root : Digest} {plain : Plain} {log wider : QueryLog (TreeHash Leaf Digest)}
    (logged : OpeningLogged format depth root plain log) (within : log ⊆ wider) :
    OpeningLogged format depth root plain wider := by
  obtain ⟨opening, read, below, length, path⟩ := logged
  exact ⟨opening, read, below, length, path.mono within⟩

/-! ## The check under the hash that logs its queries -/

section Runs

variable [DecidableEq Leaf] [DecidableEq Digest] [SampleableType Digest]
  {before after : Hashed.State (Leaf ⊕ Digest × Digest) Digest Label}

/-- **The root recomputed along a path leaves the path in the log**, with one query for the
leaf and one for each sibling. -/
theorem pathRoot_logged {leaf : Leaf} {siblings : List Digest} {position : Nat}
    {root : Digest} (ran : Hashed.Runs (pathRoot leaf siblings position) before root after) :
    Hashed.Grows before after (siblings.length + 1) ∧
      PathLogged after.2.1 leaf siblings position root := by
  induction siblings generalizing position root after with
  | nil =>
    rw [pathRoot] at ran
    rw [PathLogged]
    exact ran.query_logged
  | cons sibling rest step =>
    rw [pathRoot] at ran
    rw [PathLogged, List.length_cons]
    split at ran <;> rename_i below
    · obtain ⟨digest, middle, lower, top⟩ := ran.bind
      obtain ⟨grows, logged⟩ := step lower
      obtain ⟨further, member⟩ := top.query_logged
      rw [ite_eq_left below]
      exact ⟨grows.trans further, digest, logged.mono further.logged, member⟩
    · obtain ⟨digest, middle, lower, top⟩ := ran.bind
      obtain ⟨grows, logged⟩ := step lower
      obtain ⟨further, member⟩ := top.query_logged
      rw [ite_eq_right below]
      exact ⟨grows.trans further, digest, logged.mono further.logged, member⟩

/-- **An opening that the check accepts has its path in the log**, and the check asks at most
one query more than the depth, whether it accepts or not. -/
theorem checkOpening_logged {format : OpeningFormat Plain Leaf Digest} {depth : Nat}
    {root : Digest} {plain : Plain} {result : Option PUnit}
    (ran : Hashed.Runs (checkOpening format depth root plain).run before result after) :
    Hashed.Grows before after (depth + 1) ∧
      (result = some ⟨⟩ → OpeningLogged format depth root plain after.2.1) := by
  unfold checkOpening at ran
  split at ran
  · obtain ⟨rfl, rfl⟩ := Hashed.Runs.pure_eq (value := none) ran
    exact ⟨Hashed.Grows.refl _ _, by simp⟩
  · rename_i opening read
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
        obtain ⟨grows, logged⟩ := pathRoot_logged path
        rw [valid.2] at grows
        split at rest <;> rename_i equal
        · obtain ⟨rfl, rfl⟩ := Hashed.Runs.pure_eq (value := some (PUnit.unit : PUnit.{1})) rest
          exact ⟨grows, fun _ => ⟨opening, read, valid.1, valid.2, equal ▸ logged⟩⟩
        · obtain ⟨rfl, rfl⟩ := Hashed.Runs.pure_eq (value := none) rest
          exact ⟨grows, by simp⟩
    · obtain ⟨rfl, rfl⟩ := Hashed.Runs.pure_eq (value := none) ran
      exact ⟨Hashed.Grows.refl _ _, by simp⟩

end Runs

end

end Demonstrandum
