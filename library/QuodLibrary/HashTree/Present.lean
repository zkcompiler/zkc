module

public import QuodLibrary.HashTree.Loops
public import QuodLibrary.Commitment.Interfaces
import Quod.Bytes.Natural.Laws

/-!
# The tree's present is the siblings of the theory's tree

**The meaning of the tree's present at the rows of a tree is the tree's siblings, turned round**
(`presentMeaning`), at a kind that the tree serves and an index below the length, and it asks
nothing. The rows kept of a tree of the theory (`rowsOf`) are complete (`Complete`, `complete`): as
many as the depth, of lengths two to the depth down to two. Along a position, the item at the other
position of each pair (`opposite`), row by row from the leaves (`select`), is the tree's siblings
from the leaf up (`selects`), by the rows of two subtrees side by side (`joined`, `selected_left`,
`selected_right`). Both are as many as the depth (`select_length`, `siblings_length`).

A round of the present's loop (`siblingRound`) at a row and a position gives half the position and
the digest at the other position of its pair (`follow_one`), so the rounds over complete rows give
the siblings selected (`follows_rows`), and so do the run of the present's code (`presentRun`) and
its body (`presentBody`).

A digest is read back from its bytes followed by any bytes, under every formats
(`digest_readsBefore`).

SKELETON: real.
-/

@[expose] public section

/-! ## What a pair of adjacent columns contributes at each height -/

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment

variable {α : Type}

/-- Rows complete at a depth: as many rows as the depth, of lengths two to the depth down to two,
the leaves first. -/
def Complete : Nat → List (List α) → Prop
  | 0, rows => rows = []
  | _ + 1, [] => False
  | d + 1, row :: rest => row.length = 2 ^ (d + 1) ∧ Complete d rest

/-- Rows complete at a depth are as many as the depth. -/
theorem Complete.length {d : Nat} {rows : List (List α)} (h : Complete d rows) :
    rows.length = d := by
  induction d generalizing rows with
  | zero => rw [Complete] at h; simp [h]
  | succ d ih =>
    cases rows with
    | nil => contradiction
    | cons row rows => rw [Complete] at h; simp [ih h.2]

/-- The rows of two trees side by side: each row of the left joined to the row of the right at its
height, and the two roots as the last row. -/
def joined (xs ys : List (List α)) (a b : α) :=
  List.zipWith (· ++ ·) xs ys ++ [[a, b]]

/-- The rows of two trees complete at a depth, side by side, are complete one level deeper. -/
theorem joined_complete {d : Nat} {xs ys : List (List α)}
    (left : Complete d xs) (right : Complete d ys) (a b : α) :
    Complete (d+1) (joined xs ys a b) := by
  induction d generalizing xs ys with
  | zero =>
    rw [Complete] at left right
    subst xs ys
    exact ⟨rfl, rfl⟩
  | succ d ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        rw [Complete] at left right
        exact ⟨by rw [List.length_append, left.1, right.1, Nat.pow_succ _ (d+1), Nat.mul_two],
          ih left.2 right.2⟩

/-- The rows kept of a tree of the theory are complete at its depth. -/
theorem complete {d : Nat} (tree : DigestTree α d) : Complete d (rowsOf tree) := by
  induction tree with
  | leaf => rfl
  | node _ _ _ hl hr => exact joined_complete hl hr _ _

/-- The other position of a position's pair: the same pair, the other side. -/
def opposite (p : Nat) := p / 2 * 2 + (2 - 1 - p % 2)

/-- The siblings along a position, from the first row up: at each row the item at the other position
of the position's pair, or `zero` where the row has none, then half the position at the next row. -/
def select (zero : α) : List (List α) → Nat → List α
  | [], _ => []
  | row :: rest, p => row[opposite p]?.getD zero :: select zero rest (p / 2)

/-- The siblings along a position are as many as the rows. -/
theorem select_length (zero : α) (rows : List (List α)) (p : Nat) :
    (select zero rows p).length = rows.length := by
  induction rows generalizing p with
  | nil => rfl
  | cons row rest ih => rw [select, List.length_cons, ih, List.length_cons]

/-- The other position of a pair is below a bound of pairs where the position is. -/
theorem opposite_lt {p m : Nat} (ok : p < m * 2) : opposite p < m * 2 := by
  unfold opposite
  omega

/-- Along a position in the left half, the siblings in the rows of two complete trees side by side
are those of the left, then the right root. -/
theorem selected_left (zero : α) {d : Nat} {xs ys : List (List α)}
    (left : Complete d xs) (right : Complete d ys) (a b : α) (p : Nat) (lt : p < 2 ^ d) :
    select zero (joined xs ys a b) p = select zero xs p ++ [b] := by
  induction d generalizing xs ys p with
  | zero =>
    rw [Complete] at left right
    subst xs ys
    have : p = 0 := by simpa using lt
    subst p
    rfl
  | succ d ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        rw [Complete] at left right
        change select zero ((x ++ y) :: joined xs ys a b) p = _
        rw [select, select, List.cons_append]
        have inX : opposite p < x.length := by
          rw [left.1, Nat.pow_succ]
          exact opposite_lt (by rwa [← Nat.pow_succ])
        rw [List.getElem?_append_left inX, ih left.2 right.2 (p / 2)
          (by rw [Nat.pow_succ] at lt; omega)]

/-- Along a position in the right half, the siblings in the rows of two complete trees side by side
are those of the right, then the left root. -/
theorem selected_right (zero : α) {d : Nat} {xs ys : List (List α)}
    (left : Complete d xs) (right : Complete d ys) (a b : α) (p : Nat) (lt : p < 2 ^ d) :
    select zero (joined xs ys a b) (2 ^ d + p) = select zero ys p ++ [a] := by
  induction d generalizing xs ys p with
  | zero =>
    rw [Complete] at left right
    subst xs ys
    have : p = 0 := by simpa using lt
    subst p
    rfl
  | succ d ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        rw [Complete] at left right
        change select zero ((x ++ y) :: joined xs ys a b) _ = _
        rw [select, select, List.cons_append]
        have index : opposite (2 ^ (d + 1) + p) = x.length + opposite p := by
          rw [left.1, Nat.pow_succ]
          unfold opposite
          omega
        rw [index, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          show (2 ^ (d+1) + p) / 2 = 2 ^ d + p / 2 by rw [Nat.pow_succ]; omega,
          ih left.2 right.2 (p / 2) (by rw [Nat.pow_succ] at lt; omega)]

/-- **The siblings selected in the rows of a tree are the tree's siblings, turned round**, at a
position below two to the depth. -/
theorem selects (zero : α) {d : Nat} (tree : DigestTree α d) (p : Nat) (lt : p < 2 ^ d) :
    select zero (rowsOf tree) p = (tree.siblings p).reverse := by
  induction tree generalizing p with
  | leaf => rfl
  | @node d digest left right ihl ihr =>
    rw [DigestTree.siblings]
    split
    · rename_i low
      rw [List.reverse_cons, ← ihl p low]
      exact selected_left zero (complete left) (complete right) _ _ p low
    · rename_i high
      have ok : p - 2 ^ d < 2 ^ d := by rw [Nat.pow_succ] at lt; omega
      rw [List.reverse_cons, ← ihr _ ok]
      simpa only [joined, Commitment.rowsOf, Nat.add_sub_of_le (Nat.le_of_not_lt high)] using
        selected_right zero (complete left) (complete right) left.digest right.digest (p - 2 ^ d) ok

/-- The siblings of a tree at a position are as many as its depth. -/
theorem siblings_length {d : Nat} (tree : DigestTree α d) (p : Nat) :
    (tree.siblings p).length = d := by
  induction tree generalizing p with
  | leaf => rfl
  | node _ _ _ hl hr =>
    rw [DigestTree.siblings]
    split
    · rw [List.length_cons, hl]
    · rw [List.length_cons, hr]

/-! ## The chunk of a digest -/

/-- A digest is read back from its bytes, followed by any bytes, under every formats: it is a
sequence of bounded naturals, which no format of a primitive type reads. -/
theorem digest_readsBefore {carrier : Carriers} (formats : Formats carrier)
    (profile width : Nat) :
    ∀ (value : El carrier (digestType width)) (rest : List UInt8),
      readValue formats profile (digestType width)
        (writeValue formats profile (digestType width) value ++ rest) = some (value, rest) := by
  simp only [digestType, digest, Ty.eval]
  refine readValue_writeValue_sequence formats profile fun _ byte rest => ?_
  simp only [writeValue, readValue, Quod.Datum.Bytes.readNatural_writeNatural, byte.isLt,
    dite_true]
  rfl

end QuodLibrary.HashTree

/-! ## The loop over retained rows -/

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open Quod.Datum.Binders

variable {v : Vocabulary} {I : Interpretation v} {ns : List Nat} {use : Key} {width : Nat}

/-- Rows of digests as a sequence of sequences in the universal form. -/
def writtenRows (I : Interpretation v) (rows : List (List (D I width))) : Value I :=
  .sequence (rows.map (sequence I)).toArray

/-- A round of the present's loop at a position and a row: the position split into the position
above and the side, the sibling read in the row at the position above and the other side, and the
position above carried. -/
def siblingRound (I : Interpretation v) (width : Nat) : Action I :=
  let half := Size.two (.index 1)
  let whole := Size.two ((Size.index 1).add (.literal 1))
  (fun place => .item fun row => .code (
      .compute (.tuple [.bounded half, .bounded (.literal 2)])
        (.function Core.boundedSplit.key ⟨[half, .literal 2], []⟩ [place]) fun parts =>
      .compute (.bounded half) (.project parts 0) fun above =>
      .compute (.bounded (.literal 2)) (.project parts 1) fun side =>
      .compute (.bounded (.literal 2)) (.function Core.boundedReverse.key ⟨[.literal 2], []⟩ [side])
        fun other =>
      .compute (.bounded whole)
        (.function Core.boundedPair.key ⟨[half, .literal 2], []⟩ [above, other]) fun beside =>
      .compute (digest width) (.function Core.sequenceItem.key ⟨[whole], [digest width]⟩
        [row, beside]) fun sibling =>
      .compute (.tuple [.bounded half, digest width]) (.tuple [above, sibling]) .ret))

/-- A round of the present's loop as a step over rows given as lists of digests. -/
abbrev follow (I : Interpretation v) (ns : List Nat) (n width : Nat) :=
  pairStep I (emptyEnv I) ns [] n (siblingRound I width)
    (fun xs : List (D I width) => [sequence I xs])

/-- The core's item of the sequence of a list, at a position below its length, is the list's item
there. -/
theorem item_read {type : GroundTy} (xs : List (El I.carrier type)) (zero : El I.carrier type)
    {n p : Nat} (len : xs.length = n) (lt : p < n) :
    I.apply Core.sequenceItem.key ⟨[n], [fun _ => type]⟩ [sequence I xs, .nat p] =
      .ok (encode I.carrier type (xs[p]?.getD zero)) := by
  subst n
  rw [List.getElem?_eq_getElem lt, Option.getD_some]
  unfold sequence
  rw [← written xs]
  exact apply_sequenceItem_typed I type xs.length (fun i => xs[i]) ⟨p, lt⟩

/-- A round of the present's loop, with `after` rounds after it, at a row of `2 ^ (after + 1)`
digests and a position below that length, gives half the position and the digest at the other
position of its pair. -/
theorem follow_one (ns : List Nat) (zero : D I width) (xs : List (D I width))
    (n i after p : Nat) (high : n - i - 1 = after) (length : xs.length = 2 ^ (after+1))
    (lt : p < 2 ^ (after+1)) :
    follow I ns n width i xs (.nat p) =
      pure (.nat (p / 2), encode I.carrier _ (xs[opposite p]?.getD zero)) := by
  have small : p < 2 ^ after * 2 := by rwa [← Nat.pow_succ]
  have split := I.apply_boundedSplit (2 ^ after) 2 ⟨p, small⟩
  have turn := I.apply_boundedReverse 2 ⟨p % 2, by omega⟩
  have pair := I.apply_boundedPair (2 ^ after) 2 ⟨p/2, by omega⟩ ⟨2-1-p%2, by omega⟩
  have read := item_read (I := I) xs zero (p := opposite p) length
    (by rw [Nat.pow_succ]; exact opposite_lt small)
  unfold opposite at read ⊢
  simp only [follow, pairStep, high, siblingRound, Round.run_item, Round.run_code,
    Code.run_ret, Code.run_compute, Expression.value, projectAt, inScope, orEnd, List.mapM_cons,
    List.mapM_nil, List.map_nil, List.map_cons, size_at, size_above, sized_literal,
    except_bind_ok, exceptBind_ok, except_pure_ok, pure_bind, split, turn, pair,
    List.getElem?_cons_zero, List.getElem?_cons_succ, digest_family, read]

/-- The rounds of the present's loop over complete rows, at a position below two to their number,
give the position zero and the siblings selected along the position. -/
theorem follows_rows (ns : List Nat) (zero : D I width) (n : Nat)
    (rows : List (List (D I width))) (i d p : Nat)
    (count : i + d = n) (complete : Complete d rows) (lt : p < 2^d) :
    roundsOver (follow I ns n width) i rows (.nat p) =
      pure (.nat 0, (select zero rows p).map (encode I.carrier _)) := by
  induction d generalizing rows i p with
  | zero =>
    rw [Complete] at complete
    have nil : p = 0 := by simpa using lt
    subst p rows
    rfl
  | succ d ih =>
    cases rows with
    | nil => contradiction
    | cons xs rest =>
      rw [Complete] at complete
      rw [roundsOver, follow_one ns zero xs n i d p (by omega) complete.1 lt, pure_bind]
      rw [ih rest (i+1) (p/2) (by omega) complete.2 (by rw [Nat.pow_succ] at lt; omega)]
      simp only [map_pure, select, List.map_cons]

variable {s : Layout} {kind : KindDecl} {types : List TypeDecl}

/-- The run of the present's code at complete rows written and an index below the length is the
siblings selected along the index, at sizes in scope and a kind that the tree serves. -/
theorem presentRun (scope : Scoped s ns) (shaped : shape? kind = some s)
    (zero : D I width) (rows : List (List (D I width)))
    (h : Complete (s.depth.eval ns []) rows)
    (index : Nat) (inside : index < s.length.eval ns []) :
    (presentCode width s (writtenRows I rows) (.nat index)).run I (emptyEnv I) ns [] =
      pure (sequence I (select zero rows index)) := by
  obtain ⟨length, depth, pad⟩ := scope.sizes
  have leaf := I.apply_boundedLeft _ (s.pad.eval ns []) ⟨index, inside⟩
  have below : index < 2 ^ s.depth.eval ns [] := by rw [← sum shaped ns]; omega
  unfold presentCode
  simp only [Code.run_compute, Expression.value, orEnd, List.mapM_cons, List.mapM_nil,
    List.map_nil, length, pad, except_bind_ok, exceptBind_ok, except_pure_ok, pure_bind, leaf]
  refine (unroll (emptyEnv I) ns _ _ _ _ _ _ (siblingRound I width) _ [] _ depth
    rows h.length (fun xs => [sequence I xs]) (items_mapped rows (sequence I))).trans ?_
  rw [follows_rows ns zero _ rows 0 _ index (Nat.zero_add _) h below, pure_bind]
  rfl

/-- The present's body, evaluated at the setup, a payload, complete rows written and an index below
the length, is the siblings selected along the index. -/
theorem presentBody (scope : Scoped s ns) (shaped : shape? kind = some s)
    (zero : D I width) (payload : Value I) (rows : List (List (D I width)))
    (h : Complete (s.depth.eval ns []) rows) (index : Nat) (inside : index < s.length.eval ns []) :
    evalBody I (emptyEnv I) ns ((presentCode width s (V := Nat) 2 3).body 4) []
      [.nat index, writtenRows I rows, payload, .tuple []] =
      pure (sequence I (select zero rows index)) := by
  refine (Code.adequate_body I (emptyEnv I) ns
    (values := [.nat index, writtenRows I rows, payload, .tuple []]) ?_ []).trans
      (presentRun scope shaped zero rows h index inside)
  repeat (first | intro _ | exact rfl | constructor)

/-- **The meaning of the tree's present at the rows of a tree is the tree's siblings, turned
round**, at a kind that the tree serves, sizes in scope and an index below the length. -/
theorem presentMeaning (scope : Scoped s ns) (shaped : shape? kind = some s)
    (holds : v.holds (space use width types) = true) (counted : ns.length = kind.statics.naturals)
    (profile : Nat) (payload : Value I) (tree : DigestTree (D I width) (s.depth.eval ns []))
    (index : Nat) (inside : index < s.length.eval ns []) :
    meaning I (code use profile width types kind s).present ns
      [.tuple [], payload, writtenRows I (rowsOf tree), .nat index] =
      pure (sequence I (tree.siblings index).reverse) := by
  have below : index < 2 ^ s.depth.eval ns [] := by rw [← sum shaped ns]; omega
  dsimp only [code]
  rw [interpret holds counted _ rfl, ← selects tree.digest tree index below]
  exact presentBody scope shaped tree.digest payload _ (complete tree) index inside

end QuodLibrary.HashTree

end
