module

public import QuodLibrary.HashTree.Present

/-!
# The tree's commit is the levels of a row

**The meaning of the tree's commit at items as many as the length is its path under the unit's
operations** (`commitMeaning`): the leaves of the items and one empty leaf asked, then the levels of
the row of the items' leaves and of the empty leaf at each place past the length (`commitPath`),
output as the root, as it is said, and the rows kept (`commitOutput`). The levels of a row
(`levels`) are, one level at a time, the nodes of its consecutive pairs asked (`askNode`), the row
kept first, and the root is the item of the last row of one. The rows kept are complete, so what
follows the levels or the commit is had at complete rows alone (`after_levels`, `after_commit`).

The code of a level at a row of `2 ^ (d + 1)` digests is the nodes of its pairs, with the row kept
(`levelRun`), and the rounds of the loop over the levels are the levels of the row (`loopLevels`).
The levels of a row under a function of pairs (`collapse`) at two halves joined are the node of the
two roots and the rows of the two side by side (`halves`).

SKELETON: real.
-/

@[expose] public section

/-! ## Pairing a complete row, then taking one node per pair -/

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibrary.Digest (D digest_family noStatics)
open Quod.Datum.Binders

variable {v : Vocabulary} {I : Interpretation v} {ns : List Nat} {use : Key} {width : Nat}

/-- The core's first item of a pair is the pair's first value. -/
theorem pair_left (I : Interpretation v) {t : GroundTy} (p : El I.carrier t × El I.carrier t) :
    I.apply Core.sequenceGet.key ⟨[0,1], [fun _ => t]⟩ [pair I p] =
      .ok (encode I.carrier t p.1) := by
  unfold pair sequence
  rw [← encode_list [p.1,p.2]]
  exact apply_sequenceGet I t (0 : Fin 2) (fun i => [p.1,p.2][i.val]'(by exact i.isLt))

/-- The core's second item of a pair is the pair's second value. -/
theorem pair_right (I : Interpretation v) {t : GroundTy} (p : El I.carrier t × El I.carrier t) :
    I.apply Core.sequenceGet.key ⟨[1,0], [fun _ => t]⟩ [pair I p] =
      .ok (encode I.carrier t p.2) := by
  unfold pair sequence
  rw [← encode_list [p.1,p.2]]
  exact apply_sequenceGet I t (1 : Fin 2) (fun i => [p.1,p.2][i.val]'(by exact i.isLt))

/-- The core's only item of a sequence of one is its value. -/
theorem last_one (I : Interpretation v) {t : GroundTy} (x : El I.carrier t) :
    I.apply Core.sequenceGet.key ⟨[0,0], [fun _ => t]⟩ [sequence I [x]] =
      .ok (encode I.carrier t x) := by
  unfold sequence
  rw [← encode_list [x]]
  exact apply_sequenceGet I t (0 : Fin 1) (fun i => [x][i.val]'(by exact i.isLt))

/-- The hash of a node, asked at a pair of digests, the left first. -/
def askNode (install : TreeInstallation I use width) (p : D I width × D I width) :
    Process I (D I width) :=
  perform (QuodLibrary.HashTree.nodeAt I install.nodeAdmitted p.1 p.2)

/-- The run of the code of a level, at a row of `2 ^ (d + 1)` digests, is the nodes of its
consecutive pairs asked, with the row kept. -/
theorem levelRun (install : TreeInstallation I use width) (ns : List Nat) (i d : Nat)
    (row : List (D I width)) (long : row.length = 2 ^ (d+1)) :
    (levelCode use width (sequence I row)).run I (emptyEnv I) ns [i,d] =
      (fun level => Val.tuple [sequence I level, sequence I row]) <$>
        (pairs row).mapM (askNode install) := by
  have size : row.length = 2 ^ d * 2 := long.trans (Nat.pow_succ _ _)
  have count : (pairs row).length = 2 ^ d := by rw [pairs_length, size]; omega
  have chunk := asPairs I row size
  unfold levelCode
  simp only [Code.run_compute, Expression.value, orEnd, List.mapM_cons, List.mapM_nil,
    List.map_cons, List.map_nil, size_at, sized_literal, except_bind_ok, exceptBind_ok,
    except_pure_ok, pure_bind, digest_family, chunk]
  refine (mapped (emptyEnv I) ns _ _ _ _ _ _ _ [i,d] _ (size_at ns i d [])
    (pairs row) count (fun p => [pair I p]) (askNode install) (encode I.carrier _)
    (items_mapped (pairs row) (pair I)) ?_).trans ?_
  · intro j p
    simp only [Round.run_item, Round.run_code, Code.run_compute, Code.run_op, Code.run_ret,
      Expression.value, orEnd, List.mapM_cons, List.mapM_nil, List.map_cons, List.map_nil,
      sized_literal, except_bind_ok, exceptBind_ok, except_pure_ok, pure_bind, noStatics,
      digest_family, pair_left, pair_right, performAt_noStatics (emptyEnv I) ns _ _ _ _
        (ofValues_node install _ _), askNode, bind_pure_comp, Functor.map_map]
    rfl
  · rw [map_eq_bind_pure_comp]
    refine bind_congr fun _ => ?_
    rfl

end QuodLibrary.HashTree

/-! ## All levels of the commitment and the rows that the keeper saves -/

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibrary.Digest (D Packs digest_family digest_values noStatics)
open Quod.Datum.Binders

variable {v : Vocabulary} {I : Interpretation v} {ns : List Nat} {use : Key} {width : Nat}
  {types : List TypeDecl} {kind : KindDecl} {s : Layout}

/-- The digest whose bytes are all zero. -/
def fallback (I : Interpretation v) (width : Nat) : D I width :=
  cast (digest_values I.carrier width [] []) (fun _ => 0)

/-- The levels of a row, asked: at depth zero the head of the row as the root, or `fallback` at an
empty row, and no row kept; one level more, the nodes of the row's consecutive pairs asked, then
their levels, the row kept first. -/
def levels (install : TreeInstallation I use width) :
    Nat → List (D I width) → Process I (D I width × List (List (D I width)))
  | 0, row => pure (row.headD (fallback I width), [])
  | d+1, row => do
    let next ← (pairs row).mapM (askNode install)
    let result ← levels install d next
    pure (result.1, row :: result.2)

/-- A round of the commit's loop over the levels as a step over the levels, with no input. -/
abbrev advance (I : Interpretation v) (ns : List Nat) (use : Key) (n width : Nat) :=
  pairStep I (emptyEnv I) ns [] n (fun row => .code (levelCode use width row))
    (fun _ : Unit => [])

/-- A round of the commit's loop over the levels, with `d` rounds after it, at a row of
`2 ^ (d + 1)` digests, is the nodes of its pairs asked, with the row kept. -/
theorem stepLevel (install : TreeInstallation I use width) (ns : List Nat)
    (n i d : Nat) (count : i + (d+1) = n)
    (row : List (D I width)) (long : row.length = 2 ^ (d+1)) :
    advance I ns use n width i () (sequence I row) =
      (fun next => (sequence I next, sequence I row)) <$> (pairs row).mapM (askNode install) := by
  simp only [advance, pairStep, show n - i - 1 = d by omega, Round.run_code, levelRun install ns
    i d row long, bind_map_left, bind_pure_comp]

/-- The rounds of the commit's loop over `d` levels, at a row of `2 ^ d` digests, are the levels of
the row: its root as a sequence of one, and its rows kept written. -/
theorem loopLevels (install : TreeInstallation I use width) (ns : List Nat)
    (n i d : Nat) (count : i + d = n)
    (row : List (D I width)) (long : row.length = 2 ^ d) :
    roundsOver (advance I ns use n width) i (List.replicate d ()) (sequence I row) =
      (fun r => (sequence I [r.1], r.2.map (sequence I))) <$> levels install d row := by
  induction d generalizing i row with
  | zero =>
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp long
    simp [roundsOver, levels]
  | succ d ih =>
    simp only [List.replicate_succ, roundsOver, stepLevel install ns n i d count row long,
      bind_map_left, levels, map_bind, map_pure]
    refine after_map _ (askNode install) fun next len => ?_
    have size : next.length = 2 ^ d := by rw [len, pairs_length, long, Nat.pow_succ]; omega
    rw [ih (i+1) (by omega) next size]
    simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind, List.map_cons]

/-- The commit under the unit's operations: the leaves of the items and one empty leaf asked, then
the levels of the row of the items' leaves and of the empty leaf at each place past the length. -/
def commitPath (install : TreeInstallation I use width) (profile : Nat) (s : Layout) (ns : List Nat)
    {t : GroundTy} (xs : List (El I.carrier t)) : Process I (D I width × List (List (D I width)))
      := do
  let own ← xs.mapM (askItem install profile _)
  let blank ← askLeaf install ByteArray.empty
  levels install (s.depth.eval ns []) (own ++ List.replicate (s.pad.eval ns []) blank)

/-- What follows the levels of a row of `2 ^ d` digests is the same at two continuations that agree
wherever the rows are complete at the depth `d`. -/
theorem after_levels {α : Type} (install : TreeInstallation I use width)
    {f g : D I width × List (List (D I width)) → Process I α} (d : Nat) (row : List (D I width))
    (long : row.length = 2 ^ d) (same : ∀ made, Complete d made.2 → f made = g made) :
    (levels install d row >>= f) = levels install d row >>= g := by
  induction d generalizing row f g with
  | zero => exact same _ rfl
  | succ d ih =>
    rw [levels, bind_assoc, bind_assoc]
    refine after_map _ (askNode install) fun next size => ?_
    rw [bind_assoc, bind_assoc]
    refine ih next (by rw [size, pairs_length, long, Nat.pow_succ]; omega) fun made complete => ?_
    rw [pure_bind, pure_bind]
    exact same _ ⟨long, complete⟩

/-- **What follows the commit under the unit's operations is the same at two continuations that
agree wherever the rows kept are complete**, at a kind that the tree serves and items as many as the
length. -/
theorem after_commit {α : Type} (install : TreeInstallation I use width) (profile : Nat)
    (shaped : shape? kind = some s) (ns : List Nat) {item : GroundTy}
    (xs : List (El I.carrier item)) (long : xs.length = s.length.eval ns [])
    {f g : D I width × List (List (D I width)) → Process I α}
    (same : ∀ made, Complete (s.depth.eval ns []) made.2 → f made = g made) :
    (commitPath install profile s ns xs >>= f) = commitPath install profile s ns xs >>= g := by
  unfold commitPath
  rw [bind_assoc, bind_assoc]
  refine after_map xs (askItem install profile _) fun own size => ?_
  rw [bind_assoc, bind_assoc]
  refine bind_congr fun blank => after_levels install _ _ ?_ same
  rw [List.length_append, size, long, List.length_replicate, sum shaped]

/-- The root, as it is said, and the rows kept, as the commit's output in the universal form. -/
def commitOutput (packs : Packs I (names use) width) (r : D I width × List (List (D I width))) :
    Value I :=
  .tuple [packs.written r.1, writtenRows I r.2]

/-- The run of the commit's code at items as many as the length is its path under the unit's
operations, output, at sizes in scope and a kind that the tree serves. -/
theorem commitRun (scope : Scoped s ns) (shaped : shape? kind = some s)
    (install : TreeInstallation I use width) (packs : Packs I (names use) width) (profile : Nat)
    (xs : List (El I.carrier (kind.answer.eval ns [] [])))
    (long : xs.length = s.length.eval ns []) :
    (commitCode use profile width kind.answer s (sequence I xs)).run I (emptyEnv I) ns [] =
      commitOutput packs <$> commitPath install profile s ns xs := by
  unfold commitCode commitPath
  rw [leavesRun install scope profile kind.answer xs long, map_bind]
  refine after_map xs (askItem install profile _) fun own len => ?_
  rw [map_bind]
  refine bind_congr fun blank => ?_
  let row := own ++ List.replicate (s.pad.eval ns []) blank
  have full : row.length = 2 ^ s.depth.eval ns [] := by
    rw [List.length_append, len, long, List.length_replicate, sum shaped]
  refine (unroll (emptyEnv I) ns _ _ _ _ _ _ _ _ [] _ scope.sizes.2.1
    (List.replicate _ ()) List.length_replicate (fun _ => []) (fun _ _ => rfl)).trans ?_
  rw [loopLevels install ns _ 0 _ (Nat.zero_add _) row full, bind_map_left, map_eq_bind_pure_comp]
  refine bind_congr fun r => ?_
  simp only [Code.run_compute, Code.run_ret, Expression.value, projectAt, orEnd, inScope,
    List.getElem?_cons_succ, List.getElem?_cons_zero, List.mapM_cons, List.mapM_nil,
    List.map_cons, List.map_nil, sized_literal, except_bind_ok, exceptBind_ok, except_pure_ok,
    pure_bind, digest_family, last_one, noStatics, packs.packed]
  rfl

/-- The commit's body, evaluated at the setup and the items as many as the length, is its path under
the unit's operations, output. -/
theorem commitBody (scope : Scoped s ns) (shaped : shape? kind = some s)
    (install : TreeInstallation I use width) (packs : Packs I (names use) width) (profile : Nat)
    (xs : List (El I.carrier (kind.answer.eval ns [] [])))
    (long : xs.length = s.length.eval ns []) :
    evalBody I (emptyEnv I) ns ((commitCode use profile width kind.answer s (V := Nat) 1).body 2)
      [] [sequence I xs, .tuple []] =
      commitOutput packs <$> commitPath install profile s ns xs := by
  refine (Code.adequate_body I (emptyEnv I) ns
    (values := [sequence I xs,
      .tuple []]) ?_ []).trans (commitRun scope shaped install packs profile xs long)
  repeat (first | intro _ | exact rfl | constructor)

/-- **The meaning of the tree's commit is its path under the unit's operations, output**, at a kind
that the tree serves, sizes in scope and items as many as the length. -/
theorem commitMeaning (scope : Scoped s ns) (shaped : shape? kind = some s)
    (holds : v.holds (space use width types) = true) (packs : Packs I (names use) width)
    (counted : ns.length = kind.statics.naturals)
    (profile : Nat) (xs : List (El I.carrier (kind.answer.eval ns [] [])))
    (long : xs.length = s.length.eval ns []) :
    meaning I (committing use profile width types kind s).commit ns [.tuple [], sequence I xs] =
      commitOutput packs <$> commitPath (installed holds) profile s ns xs := by
  dsimp only [committing]
  rw [interpret holds counted _ rfl]
  exact commitBody scope shaped (installed holds) packs profile xs long

end QuodLibrary.HashTree

/-! ## Rebuilding both halves of a complete tree from adjacent pairs -/

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment

variable {α β : Type}

/-- The levels of a row under a function of pairs: at depth zero the head of the row, or `zero`, and
no row kept; one level more, the levels of the images of the row's pairs, the row kept first. -/
def collapse (f : α × α → α) (zero : α) :
    Nat → List α → α × List (List α)
  | 0, row => (row.headD zero,[])
  | d+1, row =>
    let next := collapse f zero d ((pairs row).map f)
    (next.1, row :: next.2)

/-- The levels of two halves of `2 ^ d` items joined, one level deeper, are the image of the two
roots and the rows of the two halves side by side, the two roots as the last row. -/
theorem halves (f : α × α → α) (zero : α) (d : Nat) (xs ys : List α)
    (left : xs.length = 2^d) (right : ys.length = 2^d) :
    collapse f zero (d+1) (xs ++ ys) =
      let a := collapse f zero d xs
      let b := collapse f zero d ys
      (f (a.1,b.1),joined a.2 b.2 a.1 b.1) := by
  induction d generalizing xs ys with
  | zero =>
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp left
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp right
    rfl
  | succ d ih =>
    rw [Nat.pow_succ] at left right
    have step := ih ((pairs xs).map f) ((pairs ys).map f)
      (by rw [List.length_map,pairs_length,left]; omega)
      (by rw [List.length_map,pairs_length,right]; omega)
    rw [collapse, pairs_append xs ys (by omega), List.map_append, step]
    rfl

/-- The list of a vector of `2 ^ (d + 1)` items is the list of its lower half, then that of its
upper half. -/
theorem ofFn_halves {d : Nat} (x : Fin (2^(d+1)) → α) :
    List.ofFn x = List.ofFn (lowerHalf x) ++ List.ofFn (upperHalf x) := by
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_append, List.length_ofFn, List.length_ofFn, Nat.pow_succ,
      Nat.mul_two]
  intro i a b
  by_cases h : i < 2^d
  · rw [List.getElem_append_left (by simpa using h)]
    simp [lowerHalf]
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt h)]
    simp only [List.getElem_ofFn,upperHalf,List.length_ofFn]
    congr 2
    omega


end QuodLibrary.HashTree

end
