module

public import Zkc.Core.Program.Requirement

@[expose] public section

/-!
Positional lookup (`atPositions`) and lemmas on lifted requirements.

Separated from the requirement data types in `Program/Requirement.lean`.
-/

namespace Zkc.Core

/-- The values that a lifted requirement names are those that it names, lifted. -/
theorem Requirement.operands_lift {Raw : Type} (requirement : Requirement Empty) :
    (requirement.lift (Raw := Raw)).operands = requirement.operands.map Operand.lift := by
  cases requirement <;> rfl

/-- A lifted requirement names operands by their positions only. -/
theorem Requirement.lift_positions {Raw : Type} (requirement : Requirement Empty) :
    ∀ operand, operand ∈ (requirement.lift (Raw := Raw)).operands →
      ∃ position, operand = .arg position := by
  intro operand listed
  rw [Requirement.operands_lift] at listed
  obtain ⟨original, -, rfl⟩ := List.mem_map.mp listed
  cases original with
  | arg position => exact ⟨position, rfl⟩
  | apply written _ => exact nomatch written

/-! ## The items at positions -/

/-- The items at the positions, when every one is there: the operands of a written operation
that an operand of a requirement applies (`Operand.apply`). -/
def atPositions {α : Type} (xs : List α) : List Nat → Option (List α)
  | [] => some []
  | p :: ps =>
      match xs[p]?, atPositions xs ps with
      | some x, some rest => some (x :: rest)
      | _, _ => none

theorem atPositions_length {α : Type} {xs : List α} :
    ∀ {ps : List Nat} {ys : List α}, atPositions xs ps = some ys → ys.length = ps.length
  | [], ys, h => by simp only [atPositions, Option.some.injEq] at h; subst h; rfl
  | p :: ps, ys, h => by
      simp only [atPositions] at h
      split at h
      · next x rest e1 e2 =>
          cases h
          simp [atPositions_length e2]
      · cases h

theorem atPositions_mem {α : Type} {xs : List α} :
    ∀ {ps : List Nat} {ys : List α}, atPositions xs ps = some ys → ∀ y, y ∈ ys → y ∈ xs
  | [], ys, h, y, m => by simp only [atPositions, Option.some.injEq] at h; subst h; cases m
  | p :: ps, ys, h, y, m => by
      simp only [atPositions] at h
      split at h
      · next x rest e1 e2 =>
          cases h
          rcases List.mem_cons.mp m with rfl | m
          · exact List.mem_of_getElem? e1
          · exact atPositions_mem e2 y m
      · cases h

theorem atPositions_getElem {α : Type} {xs : List α} :
    ∀ {ps : List Nat} {ys : List α}, atPositions xs ps = some ys →
      ∀ (i p : Nat), ps[i]? = some p → ys[i]? = xs[p]?
  | [], ys, h, i, p, e => by simp at e
  | q :: ps, ys, h, i, p, e => by
      simp only [atPositions] at h
      split at h
      · next x rest e1 e2 =>
          cases h
          cases i with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at e
              subst e
              simpa using e1.symm
          | succ i =>
              simp only [List.getElem?_cons_succ] at e ⊢
              exact atPositions_getElem e2 i p e
      · cases h

theorem atPositions_append {α : Type} (xs : List α) :
    ∀ (ps qs : List Nat), atPositions xs (ps ++ qs) =
      (atPositions xs ps).bind fun as => (atPositions xs qs).map fun bs => as ++ bs
  | [], qs => by simp [atPositions]
  | p :: ps, qs => by
      simp only [List.cons_append, atPositions, atPositions_append xs ps qs]
      cases xs[p]? <;> cases atPositions xs ps <;> simp
      cases atPositions xs qs <;> simp

theorem atPositions_range {α : Type} (xs : List α) :
    ∀ n, n ≤ xs.length → atPositions xs (List.range n) = some (xs.take n)
  | 0, _ => by simp [atPositions]
  | n + 1, le => by
      rw [List.range_succ, atPositions_append, atPositions_range xs n (by omega)]
      simp only [atPositions, List.getElem?_eq_getElem (by omega : n < xs.length),
        Option.bind_some, Option.map_some, Option.some.injEq]
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega : n < xs.length)]
      rfl

end Zkc.Core
