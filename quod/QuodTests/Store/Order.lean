module

import Quod.Store.Tag

/-!
The tag hashes an ordered list of names. This reference is the original search by first
match and the original depth-first walk with an explicit step count. Whenever the current
walk succeeds, the reference has enough steps and gives the same list. This includes
shared subgraphs and even cycles in the raw walk. The converse would be false for stores
with duplicate reachable keys.
-/

namespace QuodTests.Store.Order

open Quod.Datum

private def first (store : Store) (name : Digest) : Option Item :=
  (store.items.find? (·.1 == name)).map (·.2)

private def steps (store : Store) : Nat :=
  store.items.foldl (fun count entry => count + entry.2.names.length) 1

private def fromNames (store : Store) : Nat → List Digest → List Digest → Option (List Digest)
  | _, [], reached => some reached.reverse
  | 0, _ :: _, _ => none
  | count + 1, next :: pending, reached =>
    if reached.contains next then fromNames store count pending reached
    else
      match first store next with
      | none => none
      | some item => fromNames store count (item.names ++ pending) (next :: reached)

private def reference (store : Store) (entry : Digest) :=
  fromNames store (steps store) [entry] []

variable {store : Store} {name : Digest} {item : Item}

private theorem unambiguous (found : store.find name = some item) :
    first store name = some item ∧ (name, item) ∈ store.items := by
  rw [Store.find_eq_iff] at found
  unfold Store.occurrences at found
  unfold first
  revert found
  induction store.items with
  | nil => simp
  | cons head rest ih =>
    intro found
    obtain ⟨key, value⟩ := head
    by_cases same : key = name
    · subst key
      simp at found
      simp [found.1]
    · simp [same] at found
      obtain ⟨lookup, member⟩ := ih found
      simp [same, lookup, member]

/-- Charge the outgoing edges once, on the first visit to their source. -/
private def unused (seen : List Digest) : List (Digest × Item) → Nat
  | [] => 0
  | (key, value) :: rest =>
    (if seen.contains key then 0 else value.names.length) + unused seen rest

private theorem fewer (items : List (Digest × Item)) (seen : List Digest) :
    unused (name :: seen) items ≤ unused seen items := by
  induction items with
  | nil => exact Nat.le_refl _
  | cons head rest ih =>
    obtain ⟨key, value⟩ := head
    apply Nat.add_le_add _ ih
    simp only [List.contains_cons]
    split <;> simp_all

private theorem release (items : List (Digest × Item)) (seen : List Digest)
    (listed : (name, item) ∈ items) (fresh : name ∉ seen) :
    item.names.length + unused (name :: seen) items ≤ unused seen items := by
  induction items with
  | nil => contradiction
  | cons head rest ih =>
    rcases List.mem_cons.mp listed with rfl | later
    · simpa [unused, fresh] using Nat.add_le_add_left (fewer (name := name) rest seen)
        item.names.length
    · obtain ⟨key, value⟩ := head
      have reduced := ih later
      have portion := fewer (name := name) [(key, value)] seen
      simp only [unused, Nat.add_zero] at portion ⊢
      omega

private theorem available (items : List (Digest × Item)) (start : Nat) :
    items.foldl (fun count entry => count + entry.2.names.length) start =
      start + unused [] items := by
  induction items generalizing start with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨key, item⟩ := head
    simp [ih, unused, Nat.add_assoc]

private theorem enough {pending seen output : List Digest}
    (order : store.FirstVisits pending seen output) (count : Nat)
    (budget : pending.length + unused seen store.items ≤ count) :
    fromNames store count pending seen = some output := by
  induction order generalizing count with
  | done => rw [fromNames]
  | @repeatName key rest previous _ visited _ ih =>
    cases count with
    | zero => simp at budget
    | succ count =>
      rw [fromNames, ite_eq_left (List.contains_iff_mem.mpr visited)]
      exact ih count (by simp only [List.length_cons] at budget; omega)
  | @newName key value rest previous _ fresh found _ ih =>
    cases count with
    | zero => simp at budget
    | succ count =>
      obtain ⟨lookup, listed⟩ := unambiguous found
      have paid := release store.items previous listed fresh
      simp only [List.length_cons] at budget
      rw [fromNames, ite_eq_right (fun h => fresh (List.contains_iff_mem.mp h)), lookup]
      exact ih count (by rw [List.length_append]; omega)

theorem same_order {entry : Digest} {names : List Digest}
    (success : store.reach entry = some names) : reference store entry = some names := by
  unfold reference steps
  apply enough (Store.first_visits success)
  rw [available]
  exact Nat.le_refl _

/-- A consumer can ship just the completed items. Every reached entry links with
the same definition, first visits or error in either mode. -/
theorem link_finished {entry child : Digest} {walk : Walk}
    (success : store.walk entry = .ok walk) (used : child ∈ walk.reached)
    (v : Vocabulary) (statement : Bool) :
    store.link v child statement = (Store.mk walk.finished).link v child statement := by
  have all := Store.coverage success
  exact Store.link_eq (all.agrees.below ((all.exactNames child).mp used))

/-- For every accepted verifier, both orders and both input lists to the hash agree. -/
theorem same_tag {v : Vocabulary} {scheme : Scheme Digest} {result : Resolution v false}
    (linked : store.link v scheme.verify = .ok result) :
    scheme.tag store v = (reference store scheme.verify).map fun reached =>
      .of "scheme.tag" (Bytes.encode
        (fun out => Bytes.writeList Bytes.writeNat (Bytes.writeList Digest.write out reached))
        scheme.naturals) := by
  have order := Store.reach_of_link linked
  rw [Scheme.tag_of_link linked, same_order order, order]
  rfl

/-- A finite, checked verifier has its old tag without assuming that either algorithm
succeeds. Both occurrences of a shared definition may supply their own arguments. -/
theorem checked_verifier {v : Vocabulary} {scheme : Scheme Digest} {code : Resolved}
    (valid : v.check = .ok ()) (bound : store.Defines scheme.verify code)
    (checked : code.checked v false = true) :
    ∃ names, reference store scheme.verify = some names ∧
      store.resolve v scheme.verify = some code ∧
      scheme.tag store v = some (.of "scheme.tag" (Bytes.encode
        (fun out => Bytes.writeList Bytes.writeNat (Bytes.writeList Digest.write out names))
        scheme.naturals)) := by
  obtain ⟨result, linked, _⟩ := Store.link_complete valid bound checked
  have reach := Store.reach_of_link linked
  exact ⟨result.reached, same_order reach,
    Store.resolve_eq_some_iff.mpr ⟨valid, bound, checked⟩,
    Scheme.tag_eq_some_iff.mpr ⟨valid, ⟨_, bound, checked⟩, _, Store.first_visits reach, rfl⟩⟩

/-- In one store, reusing a tag for different verifier code, arguments or entry would
require two different actual inputs to the final hash. -/
theorem same_store {v : Vocabulary} {a b : Digest} {left right : Resolution v false}
    {xs ys : List Nat} (one : store.link v a = .ok left)
    (two : store.link v b = .ok right) (same : left.tag xs = right.tag ys)
    (changed : a ≠ b ∨ xs ≠ ys ∨ left.code ≠ right.code) :
    verifierBytes left.reached xs ≠ verifierBytes right.reached ys ∧
      Digest.of "scheme.tag" (verifierBytes left.reached xs) =
        Digest.of "scheme.tag" (verifierBytes right.reached ys) := by
  rcases Resolution.eq_or_conflict_of_tag_eq one two same with
      ⟨rfl, rfl, rfl⟩ | collision | ⟨_, _, _, _, _, found, other, different⟩
  · simp at changed
  · exact collision
  · exact (different (Option.some.inj (found.symm.trans other))).elim

end QuodTests.Store.Order
