module

public import QuodLibrary.HashTree.Served

/-!
# What the tree keeps, at the type of the code

The prover of the theory keeps a tree; the code keeps its rows, every level but the root, the
leaves' first, as a value of one type: a sequence of the levels, each a sequence of digests
(`Rows`). Rows that are complete at a depth are the rows of exactly one such value (`keptRows`,
`listed`, `listed_rows`), which is written as the rows are (`written_listed`). The siblings of a
place, as many as the depth, are a value of the type of the evidence (`siblingsAt`,
`written_siblings`).

SKELETON: real.
-/

@[expose] public section

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment

variable {α : Type}

/-- Rows are complete at a depth exactly where they are as many as the depth and the row at each
level has two to the levels from it up to the root. -/
theorem complete_iff {depth : Nat} {rows : List (List α)} :
    Complete depth rows ↔ rows.length = depth ∧
      ∀ level (inside : level < rows.length), rows[level].length = 2 ^ (depth - level) := by
  induction depth generalizing rows with
  | zero =>
    rw [Complete]
    constructor
    · rintro rfl
      exact ⟨rfl, fun level inside => absurd inside (Nat.not_lt_zero level)⟩
    · rintro ⟨long, _⟩
      exact List.length_eq_zero_iff.mp long
  | succ depth ih =>
    cases rows with
    | nil =>
      rw [Complete]
      exact iff_of_false id fun both => Nat.succ_ne_zero depth both.1.symm
    | cons row rest =>
      rw [Complete, ih]
      constructor
      · rintro ⟨first, long, others⟩
        refine ⟨congrArg (· + 1) long, fun level inside => ?_⟩
        cases level with
        | zero => exact first
        | succ level =>
          rw [List.getElem_cons_succ, Nat.succ_sub_succ]
          exact others level (Nat.lt_of_succ_lt_succ inside)
      · rintro ⟨long, each⟩
        refine ⟨each 0 (Nat.zero_lt_succ _), Nat.succ.inj long, fun level inside => ?_⟩
        have next := each (level + 1) (Nat.succ_lt_succ inside)
        rwa [List.getElem_cons_succ, Nat.succ_sub_succ] at next

/-- A list is the list of its items by place, whatever stands past its end. -/
theorem ofFn_getD (other : α) (items : List α) {count : Nat} (long : items.length = count) :
    List.ofFn (fun place : Fin count => items[place.val]?.getD other) = items := by
  subst long
  refine List.ext_getElem List.length_ofFn fun place _ inside => ?_
  rw [List.getElem_ofFn, List.getElem?_eq_getElem inside, Option.getD_some]

variable {v : Vocabulary} (I : Interpretation v) (width : Nat)

/-- The ground type of the rows that are kept of a tree of a depth. -/
abbrev rowsType (depth : Nat) : GroundTy :=
  .sequence depth fun level => .sequence (2 ^ (depth - level.val - 1 + 1)) fun _ => digestType width

/-- The rows that are kept of a tree of a depth, as a value of their type. -/
abbrev Rows (depth : Nat) : Type := El I.carrier (rowsType width depth)

variable {I width} {depth : Nat}

/-- Rows as what is kept, the digest of zeros where a row has no item. -/
def keptRows (rows : List (List (D I width))) : Rows I width depth :=
  fun level place => (rows[level.val]?.getD [])[place.val]?.getD (fallback I width)

/-- The digests of a level of what is kept. -/
def rowOf (kept : Rows I width depth) (level : Fin depth) :
    Fin (2 ^ (depth - level.val - 1 + 1)) → D I width :=
  kept level

/-- What is kept, as the list of its rows. -/
def listed (kept : Rows I width depth) : List (List (D I width)) :=
  List.ofFn fun level => List.ofFn (rowOf kept level)

/-- The rows of what is kept are complete at the depth. -/
theorem listed_complete (kept : Rows I width depth) : Complete depth (listed kept) := by
  refine complete_iff.mpr ⟨List.length_ofFn, fun level inside => ?_⟩
  have below : level < depth := inside.trans_eq List.length_ofFn
  simp only [listed, List.getElem_ofFn, List.length_ofFn]
  exact congrArg (2 ^ ·) (by omega)

/-- Complete rows are kept whole. -/
theorem listed_rows {rows : List (List (D I width))} (complete : Complete depth rows) :
    listed (keptRows (depth := depth) rows) = rows := by
  obtain ⟨long, each⟩ := complete_iff.mp complete
  subst long
  refine List.ext_getElem List.length_ofFn fun level _ inside => ?_
  simp only [listed, List.getElem_ofFn]
  have row : rows[level]?.getD [] = rows[level] := by
    rw [List.getElem?_eq_getElem inside, Option.getD_some]
  change (List.ofFn fun place : Fin (2 ^ (rows.length - level - 1 + 1)) =>
    (rows[level]?.getD [])[place.val]?.getD (fallback I width)) = _
  rw [row]
  exact ofFn_getD (fallback I width) _ ((each level inside).trans (congrArg (2 ^ ·) (by omega)))

/-- What is kept is written as its rows are. -/
theorem written_listed (kept : Rows I width depth) :
    writtenRows I (listed kept) = encode I.carrier (rowsType width depth) kept := by
  simp only [writtenRows, listed, encode, ← List.toArray_ofFn, List.map_ofFn]
  refine congrArg (fun rows : List (Val I.carrier) => Val.sequence rows.toArray) ?_
  refine congrArg List.ofFn (funext fun level => ?_)
  simp only [Function.comp_apply, sequence, List.map_ofFn]
  rfl

/-- The siblings of a place, the leaf's first, as a value of the type of the evidence at a depth:
the digest of zeros where the list has no item. -/
def siblingsAt (siblings : List (D I width)) :
    El I.carrier (.sequence depth fun _ => digestType width) :=
  fun level => siblings[level.val]?.getD (fallback I width)

/-- Siblings as many as the depth are written as the list of them is. -/
theorem written_siblings {siblings : List (D I width)} (long : siblings.length = depth) :
    sequence I siblings =
      encode I.carrier (.sequence depth fun _ => digestType width) (siblingsAt siblings) := by
  have listedAs := ofFn_getD (fallback I width) siblings long
  simp only [sequence, siblingsAt, encode, ← List.toArray_ofFn]
  exact congrArg (fun items : List (Val I.carrier) => Val.sequence items.toArray)
    ((congrArg (List.map _) listedAs.symm).trans List.map_ofFn)

end QuodLibrary.HashTree
