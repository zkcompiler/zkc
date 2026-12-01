module

@[expose] public section

/-!
Finite maps from naturals, represented as binary tries on the digits of the key.
-/

namespace Zkc.Core

/-- A finite map from naturals, as a binary trie. -/
inductive NatMap (α : Type) where
  | leaf
  | node (here : Option α) (zero one : NatMap α)

namespace NatMap
variable {α : Type}

/-- The value at a key. -/
def find : NatMap α → Nat → Option α
  | leaf, _ => none
  | node here _ _, 0 => here
  | node _ zero one, k + 1 => cond (Nat.beq (k % 2) 0) (find zero (k / 2)) (find one (k / 2))

/-- Insertion with a bound on the depth (the key plus one always suffices). -/
def insertAux (v : α) : Nat → NatMap α → Nat → NatMap α
  | 0, t, _ => t
  | _ + 1, leaf, 0 => node (some v) leaf leaf
  | _ + 1, node _ zero one, 0 => node (some v) zero one
  | fuel + 1, leaf, k + 1 =>
      cond (Nat.beq (k % 2) 0) (node none (insertAux v fuel leaf (k / 2)) leaf)
        (node none leaf (insertAux v fuel leaf (k / 2)))
  | fuel + 1, node here zero one, k + 1 =>
      cond (Nat.beq (k % 2) 0) (node here (insertAux v fuel zero (k / 2)) one)
        (node here zero (insertAux v fuel one (k / 2)))

/-- The map with the value `v` at the key `k`. -/
def insert (t : NatMap α) (k : Nat) (v : α) : NatMap α := insertAux v (k + 1) t k

theorem find_leaf (k : Nat) : (leaf : NatMap α).find k = none := rfl

/-- The test of a parity, as its decision. -/
theorem beq_parity (k : Nat) : Nat.beq (k % 2) 0 = decide (k % 2 = 0) := by
  cases test : Nat.beq (k % 2) 0
  · have odd : k % 2 ≠ 0 := Nat.ne_of_beq_eq_false test
    simp [odd]
  · have even : k % 2 = 0 := Nat.eq_of_beq_eq_true test
    simp [even]

theorem find_insertAux (v : α) :
    ∀ (fuel : Nat) (t : NatMap α) (k k' : Nat), k < fuel →
      (insertAux v fuel t k).find k' = if k' = k then some v else t.find k'
  | 0, _, _, _, bound => absurd bound (Nat.not_lt_zero _)
  | _ + 1, leaf, 0, 0, _ => rfl
  | _ + 1, leaf, 0, k' + 1, _ => by
      cases parity : Nat.beq (k' % 2) 0 <;> simp [insertAux, find, parity]
  | _ + 1, node .., 0, 0, _ => rfl
  | _ + 1, node .., 0, k' + 1, _ => by simp [insertAux, find]
  | fuel + 1, leaf, k + 1, 0, _ => by
      rw [ite_eq_right (fun same => Nat.succ_ne_zero k same.symm)]
      cases parity : Nat.beq (k % 2) 0 <;>
        simp only [insertAux, find, parity, Bool.cond_true, Bool.cond_false]
  | fuel + 1, node .., k + 1, 0, _ => by
      rw [ite_eq_right (fun same => Nat.succ_ne_zero k same.symm)]
      cases parity : Nat.beq (k % 2) 0 <;>
        simp only [insertAux, find, parity, Bool.cond_true, Bool.cond_false]
  | fuel + 1, leaf, k + 1, k' + 1, bound => by
      have inner := find_insertAux v fuel leaf (k / 2) (k' / 2) (by omega)
      simp only [insertAux, find, beq_parity]
      by_cases even : k % 2 = 0 <;> by_cases even' : k' % 2 = 0 <;>
        simp only [even, even', decide_true, decide_false, Bool.cond_true, Bool.cond_false, find,
          beq_parity, inner] <;>
        first
          | (have same : (k' / 2 = k / 2) ↔ (k' = k) := ⟨fun _ => by omega, fun _ => by omega⟩
             simp [same])
          | (have differ : ¬ (k' = k) := by omega
             simp [differ])
  | fuel + 1, node here zero one, k + 1, k' + 1, bound => by
      have inZero := find_insertAux v fuel zero (k / 2) (k' / 2) (by omega)
      have inOne := find_insertAux v fuel one (k / 2) (k' / 2) (by omega)
      simp only [insertAux, find, beq_parity]
      by_cases even : k % 2 = 0 <;> by_cases even' : k' % 2 = 0 <;>
        simp only [even, even', decide_true, decide_false, Bool.cond_true, Bool.cond_false, find,
          beq_parity, inZero, inOne] <;>
        first
          | (have same : (k' / 2 = k / 2) ↔ (k' = k) := ⟨fun _ => by omega, fun _ => by omega⟩
             simp [same])
          | (have differ : ¬ (k' = k) := by omega
             simp [differ])

/-- What a key gives after an insertion. -/
theorem find_insert (t : NatMap α) (k : Nat) (v : α) (k' : Nat) :
    (t.insert k v).find k' = if k' = k then some v else t.find k' :=
  find_insertAux v (k + 1) t k k' (Nat.lt_succ_self k)

end NatMap

end Zkc.Core
