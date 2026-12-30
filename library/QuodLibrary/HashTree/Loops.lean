module

public import QuodLibrary.HashTree.Check
public import QuodLibrary.HashTree.Prover.Datum
public import Demonstrandum.Semantics.Types.Instantiate

/-!
# The loops of the tree's code as rounds over lists

**A loop over aligned inputs is the rounds of its body over them** (`unroll`): the run of a loop
whose inputs at each round are those of an item of a list is the rounds of its body as a step
(`pairStep`), then the rest at the last state and the sequence of the rounds' items. **A loop with
no state and one output per input is a map of an action over the inputs** (`mapped`). Each round
runs at its own indices: the round and the number of rounds after it, at which the sizes of a level
are read (`size_at`, `size_above`).

The core's functions on sequences are read on lists: joining two (`append`) and cutting one into
consecutive pairs (`pairs`, `asPairs`). **The run of the leaves' code is the hashes of the items and
of one empty leaf** (`leavesRun`): the leaf of each item asked at its bytes in the format of the
profile (`askItem`), one empty leaf asked (`askLeaf`), and the rest at the items' hashes followed by
the empty leaf's past the length.

SKELETON: real.
-/

@[expose] public section

/-! ## Reading loops whose state changes size at each round -/

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open Quod.Datum.Binders

variable {v : Vocabulary} {I : Interpretation v} {α : Type}

/-- A value of the interpretation, in the universal form. -/
abbrev Value (I : Interpretation v) := Val I.carrier
/-- Code over values of the interpretation. -/
abbrev Program (I : Interpretation v) := Code (Value I)
/-- The body of a loop: a round at the state carried. -/
abbrev Action (I : Interpretation v) := Value I → Round (Value I)

/-- One round of a loop as a step over the items of a list: the body's round at the state, at the
inputs of the item and at the indices of the round and of the rounds after it, read as the next
state and the round's item. Any other result faults. -/
def pairStep (I : Interpretation v) (env : Environment I)
    (ns indices : List Nat) (count : Nat) (body : Action I) (inputs : α → List (Value I))
    (i : Nat) (x : α) (state : Value I) : Process I (Value I × Value I) :=
  (body state).run I env ns (inputs x) (i :: (count - i - 1) :: indices) >>= fun
    | .tuple [next, item] => pure (next, item)
    | _ => exit .fault

/-- **A loop over aligned inputs is the rounds of its body over them**, then the rest at the last
state and the sequence of the rounds' items: where the bound is the length of a list and the inputs
of the loop at each position are those of its item. -/
theorem unroll (env : Environment I) (ns : List Nat)
    (type : Ty) (bound : Size) (state : Ty) (initial : Value I) (over : List (Value I)) (item : Ty)
    (body : Action I) (rest : Value I → Program I) (indices : List Nat) (count : Nat)
    (counted : sized ns indices bound = .ok count) (xs : List α) (long : xs.length = count)
    (inputs : α → List (Value I))
    (aligned : ∀ (i : Nat) (lt : i < xs.length), itemsAt over i = some (inputs xs[i])) :
    (Code.loop type bound state initial over item body rest).run I env ns indices =
      roundsOver (pairStep I env ns indices count body inputs) 0 xs initial >>= fun result =>
        (rest (.tuple [result.1, .sequence result.2.toArray])).run I env ns indices := by
  simp only [Code.run, loopMeaning, loopRounds, List.getElem?_cons_zero, inScope, counted,
    valuesAt_tail, except_bind_ok, except_pure_ok]
  rw [bind_map_left]
  simp only [← List.toArray_ofFn]
  refine (rounds_over id id xs (pairStep I env ns indices count body inputs)
    (fun i carried =>
      match itemsAt over i with
      | some found =>
        (body carried).run I env ns found (i :: (count - i - 1) :: indices) >>= fun
          | .tuple [next, item] => pure (next, item)
          | _ => exit .fault
      | none => exit .fault) ?_ count long initial
    (fun out => (rest (.tuple [out.1, .sequence out.2.toArray])).run I env ns indices)).trans ?_
  · intro i lt carried
    rw [aligned i lt]
    simp [pairStep]
    rfl
  · simp only [List.map_id_fun, id_eq]

/-- A list of values as a sequence in the universal form. -/
def sequence (I : Interpretation v) {type : GroundTy} (xs : List (El I.carrier type)) : Value I :=
  .sequence (xs.map (encode I.carrier type)).toArray

/-- Over one sequence of the images of a list, the inputs at a position below the list's length are
the image of its item there. -/
theorem items_mapped (xs : List α) (f : α → Value I) (i : Nat) (lt : i < xs.length) :
    itemsAt [.sequence (xs.map f).toArray] i = some [f xs[i]] := by
  unfold itemsAt
  simp [lt]

/-- At the indices of a round, two to the second index is two to the number of rounds after it. -/
theorem size_at (ns : List Nat) (done after : Nat) (indices : List Nat) :
    sized ns (done :: after :: indices) (Size.two (.index 1)) = .ok (2 ^ after) := by
  rw [sized_eq, ite_eq_left (by rfl), Size.eval_two, Size.eval_index]
  rfl

/-- At the indices of a round, two to one more than the second index is two to one more than the
number of rounds after it. -/
theorem size_above (ns : List Nat) (done after : Nat) (indices : List Nat) :
    sized ns (done :: after :: indices) (Size.two ((Size.index 1).add (.literal 1))) =
      .ok (2 ^ (after + 1)) := by
  rw [sized_eq, ite_eq_left (by rfl), Size.eval_two, Size.eval_add, Size.eval_index,
    Size.eval_literal]
  rfl

end QuodLibrary.HashTree

/-! ## Joining consecutive vectors and cutting pairs of digests -/

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment

variable {α : Type}

/-- The consecutive pairs of a list, from the first item; an odd last item is dropped. -/
def pairs : List α → List (α × α)
  | [] | [_] => []
  | a :: b :: rest => (a,b) :: pairs rest

/-- A list has half its length of consecutive pairs, rounded down. -/
theorem pairs_length (xs : List α) : (pairs xs).length = xs.length / 2 := by
  induction xs using pairs.induct with
  | case1 | case2 => simp [pairs]
  | case3 a b rest ih => simp only [pairs, List.length_cons, ih]; omega

/-- The pairs of a list of even length joined to another are the pairs of each, joined. -/
theorem pairs_append (xs ys : List α) (even : xs.length % 2 = 0) :
    pairs (xs ++ ys) = pairs xs ++ pairs ys := by
  induction xs using pairs.induct with
  | case1 => rfl
  | case2 => contradiction
  | case3 a b rest ih =>
    simp only [List.length_cons] at even
    simp [pairs, ih (by omega)]

/-- The pair at a position holds the items at twice the position and at the one after it. -/
theorem pairs_at (xs : List α) (i : Nat) (lt : i < (pairs xs).length) :
    xs[i * 2]? = some (pairs xs)[i].1 ∧ xs[i * 2 + 1]? = some (pairs xs)[i].2 := by
  induction xs using pairs.induct generalizing i with
  | case1 | case2 => simp [pairs] at lt
  | case3 a b rest ih =>
    cases i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i =>
      simp only [pairs, List.length_cons, Nat.add_lt_add_iff_right] at lt
      simp only [pairs, Nat.succ_mul, List.getElem?_cons_succ, List.getElem_cons_succ]
      exact ih i lt

variable {v : Vocabulary} (I : Interpretation v) {type : GroundTy}

/-- A list of values of a length as a vector of that length. -/
def asEl (xs : List (El I.carrier type)) {n : Nat} (len : xs.length = n) :
    El I.carrier (.sequence n (fun _ => type)) :=
  fun i => xs[i.val]'(by rw [len]; exact i.isLt)

/-- A list as a vector is written as the list's sequence. -/
theorem encode_asEl (xs : List (El I.carrier type)) {n : Nat} (len : xs.length = n) :
    encode I.carrier (.sequence n (fun _ => type)) (asEl I xs len) = sequence I xs := by
  subst n
  exact encode_list xs

/-- The core's join of two sequences, at the sequences of two lists, is the sequence of the lists
joined. -/
theorem append (xs ys : List (El I.carrier type)) {m n : Nat}
    (first : xs.length = m) (second : ys.length = n) :
    I.apply Core.sequenceAppend.key ⟨[m,n], [fun _ => type]⟩ [sequence I xs, sequence I ys] =
      .ok (sequence I (xs ++ ys)) := by
  subst m n
  let ns := [xs.length, ys.length]
  let m := (Size.parameter 0).eval ns []
  let n := (Size.parameter 1).eval ns []
  let total := ((Size.parameter 0).add (.parameter 1)).eval ns []
  have left : xs.length = m := by simp [m, ns, Size.eval_parameter]
  have right : ys.length = n := by simp [n, ns, Size.eval_parameter]
  have count : total = xs.length + ys.length :=
    (sum_bound ns []).trans (congrArg₂ Nat.add left.symm right.symm)
  let a := asEl I xs left
  let b := asEl I ys right
  have applied := I.apply_encodeAll Core.sequenceAppend.key Core.sequenceAppend
    (sequenceAppend I.carrier) rfl ⟨ns, [fun _ => type]⟩ rfl (a, b, ())
  rw [← encode_asEl I xs left, ← encode_asEl I ys right]
  refine applied.trans ?_
  change Except.ok (Val.sequence (Array.ofFn fun i : Fin total => encode I.carrier type
    (if h : i.val < m then xs[i.val]'(by omega)
      else ys[i.val - m]'(by have := i.isLt; omega)))) = _
  congr 2
  apply Array.ext
  · simp [count]
  · intro i _ _
    simp only [Array.getElem_ofFn, List.getElem_toArray, List.getElem_map]
    split
    · rw [List.getElem_append_left (by omega)]
    · rw [List.getElem_append_right (by omega)]
      simp only [left]

/-- A pair of values as a sequence of two. -/
def pair (p : El I.carrier type × El I.carrier type) : Value I :=
  sequence I [p.1, p.2]

/-- The core's cut into rows of two, at the sequence of a list of `k * 2` values, is the sequence of
its consecutive pairs. -/
theorem asPairs (xs : List (El I.carrier type)) {k : Nat} (size : xs.length = k * 2) :
    I.apply Core.sequenceChunks.key ⟨[k,2], [fun _ => type]⟩ [sequence I xs] =
      .ok (.sequence ((pairs xs).map (pair I)).toArray) := by
  let ns := [k, 2]
  let m := (Size.parameter 0).eval ns []
  let n := (Size.parameter 1).eval ns []
  let total := ((Size.parameter 0).mul (.parameter 1)).eval ns []
  have rows : m = k := by simp [m, ns, Size.eval_parameter]
  have two : n = 2 := by simp [n, ns, Size.eval_parameter]
  have count : xs.length = total :=
    size.trans ((congrArg₂ Nat.mul rows.symm two.symm).trans (product_bound ns []).symm)
  have len : (pairs xs).length = k := by rw [pairs_length, size]; omega
  let a := asEl I xs count
  have applied := I.apply_encodeAll Core.sequenceChunks.key Core.sequenceChunks
    (sequenceChunks I.carrier) rfl ⟨ns, [fun _ => type]⟩ rfl (a, ())
  rw [← encode_asEl I xs count]
  refine applied.trans ?_
  change Except.ok (Val.sequence (Array.ofFn fun i : Fin m => Val.sequence
    (Array.ofFn fun j : Fin n => encode I.carrier type
      (xs[i.val * n + j.val]'(by
        rw [count, show total = m * n from product_bound ns []]
        exact pair_below i.isLt j.isLt))))) = _
  congr 2
  apply Array.ext
  · simp [rows, len]
  · intro i hi he
    simp only [Array.getElem_ofFn, List.getElem_toArray, List.getElem_map, pair, sequence]
    simp only [Array.size_ofFn] at hi
    have at_i := pairs_at xs i (by omega)
    congr 1
    apply Array.ext
    · simp [two]
    · intro j hj _
      simp only [Array.size_ofFn] at hj
      simp only [Array.getElem_ofFn, List.getElem_toArray, List.getElem_map]
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · have one := at_i.1
        rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at one
        simpa only [two, Nat.add_zero, List.getElem_cons_zero] using
          congrArg (encode I.carrier type) one
      · have second := at_i.2
        rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at second
        simpa only [two, List.getElem_cons_succ, List.getElem_cons_zero] using
          congrArg (encode I.carrier type) second

end QuodLibrary.HashTree

/-! ## A loop with one output per input, including the length seen by its continuation -/

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open Quod.Datum.Binders

variable {v : Vocabulary} {I : Interpretation v} {α β γ : Type}

/-- What follows a map over a list is the same at two continuations that agree on every list of
results as long as the list. -/
theorem after_map (xs : List α) (act : α → Process I β) {f g : List β → Process I γ}
    (same : ∀ ys,
      ys.length = xs.length → f ys = g ys) : (xs.mapM act >>= f) = xs.mapM act >>= g := by
  induction xs generalizing f g with
  | nil => simpa using same [] rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, bind_assoc, pure_bind]
    refine bind_congr fun y => ih ?_
    exact fun ys length => same (y :: ys) (by simp [length])

/-- The rounds with no state of an action that gives one value at each item are the map of the
action over the list. -/
theorem map_steps (f : α → Process I β) (xs : List α) (i : Nat) :
    roundsOver (fun _ x (_ : Unit) => (fun y => ((), y)) <$> f x) i xs () =
      (fun ys => ((), ys)) <$> xs.mapM f := by
  induction xs generalizing i with
  | nil => simp [roundsOver]
  | cons x xs ih =>
    simp only [roundsOver, bind_map_left, ih, List.mapM_cons, map_bind, Functor.map_map]
    simp only [map_eq_bind_pure_comp, Function.comp_apply, pure_bind]
    rfl

/-- **A loop with no state and one output per input is the map of an action over the inputs**, then
the rest at the sequence of the outputs: where the bound is the length of a list, the inputs at each
position are those of its item, and the body's round at an item is the action's output at it. -/
theorem mapped (env : Environment I) (ns : List Nat)
    (type : Ty) (bound : Size) (state : Ty) (over : List (Value I)) (item : Ty)
    (body : Action I) (rest : Value I → Program I) (indices : List Nat) (count : Nat)
    (counted : sized ns indices bound = .ok count) (xs : List α) (long : xs.length = count)
    (inputs : α → List (Value I)) (act : α → Process I β) (emit : β → Value I)
    (aligned : ∀ (i : Nat) (lt : i < xs.length), itemsAt over i = some (inputs xs[i]))
    (each : ∀ (i : Nat) (x : α),
      (body (.tuple [])).run I env ns (inputs x) (i :: (count - i - 1) :: indices) =
        (fun y => Val.tuple [.tuple [], emit y]) <$> act x) :
    (Code.loop type bound state (.tuple []) over item body rest).run I env ns indices =
      xs.mapM act >>= fun ys =>
        (rest (.tuple [.tuple [], .sequence (ys.map emit).toArray])).run I env ns indices := by
  refine (Code.run_loop env ns (fun _ : Unit => Val.tuple []) emit type bound state over item body
    rest indices count counted xs long (fun i => if h : i < xs.length then inputs xs[i] else [])
    (fun i lt => by rw [dite_eq_left (show i < xs.length by omega)]; exact aligned _ _)
    (fun _ x _ => (fun y => ((),y)) <$> act x) ?_ ()).trans ?_
  · intro i lt _
    simp only [lt, ↓reduceDIte, each, bind_pure_comp, Functor.map_map]
  · rw [map_steps, bind_map_left]

/-- A map of a pure value over `count` items gives `count` copies of the value. -/
theorem padded (count : Nat) (x : α) :
    (List.replicate count ()).mapM (fun _ => (pure x : Process I α)) =
      pure (List.replicate count x) := by
  induction count with
  | zero => simp
  | succ n ih => simp only [List.replicate_succ, List.mapM_cons, ih, pure_bind]

end QuodLibrary.HashTree

/-! ## The ordered leaf calls, the empty leaf and the padding loop -/

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibrary.Digest (D digestType digest_family noStatics)
open Quod.Datum.Binders

variable {v : Vocabulary} {I : Interpretation v} {ns : List Nat} {use : Key} {width : Nat} {s :
  Layout}

/-- The hash of a leaf, asked at bytes. -/
def askLeaf (install : TreeInstallation I use width) (bytes : ByteArray) : Process I (D I width) :=
  perform (QuodLibrary.HashTree.leafAt I install.leafAdmitted bytes)

/-- The hash of the leaf of an item, asked at the bytes of the item in the format of the profile. -/
def askItem (install : TreeInstallation I use width) (profile : Nat) (type : GroundTy)
    (x : El I.carrier type) := askLeaf install ⟨(writeValue I.formats profile type x).toArray⟩

/-- The core's write in the format of a profile, at an item type lifted over two indices, is the
bytes of the value in that format. -/
theorem write_lifted (I : Interpretation v) (ns : List Nat) (profile : Nat) (item : Ty)
    (i j : Nat) (x : El I.carrier (item.eval ns [] [])) :
    I.apply Core.formatWrite.key ⟨[profile], [Ty.family ns [] [i,j] (item.lift 2 0)]⟩
      [encode I.carrier _ x] =
      .ok (.bytes ⟨(writeValue I.formats profile _ x).toArray⟩) := by
  let f := Ty.family ns [] [i,j] (item.lift 2 0)
  have eq : f [] = item.eval ns [] [] := Ty.eval_lift ns [] 2 [i,j] [] rfl item 0 [] rfl
  have general (t : GroundTy) (same : f [] = t) (y : El I.carrier t) :
      I.apply Core.formatWrite.key ⟨[profile], [f]⟩ [encode I.carrier _ y] =
        .ok (.bytes ⟨(writeValue I.formats profile _ y).toArray⟩) := by
    subst t
    exact I.apply_formatWrite profile f y
  exact general _ eq x

/-- **The run of the leaves' code is the hashes of the items and of one empty leaf**, then the rest
at the items' hashes followed by the empty leaf's hash once at each place past the length: at sizes
in scope and items as many as the length. -/
theorem leavesRun (install : TreeInstallation I use width) (scope : Scoped s ns)
    (profile : Nat) (item : Ty) (xs : List (El I.carrier (item.eval ns [] [])))
    (long : xs.length = s.length.eval ns []) (rest : Value I → Program I) :
    (leavesCode use profile width item s (sequence I xs) rest).run I (emptyEnv I) ns [] =
      (do
        let own ← xs.mapM (askItem install profile _)
        let blank ← askLeaf install ByteArray.empty
        (rest (sequence I (own ++ List.replicate (s.pad.eval ns []) blank))).run I (emptyEnv I)
          ns []) := by
  obtain ⟨length, _, pad⟩ := scope.sizes
  unfold leavesCode
  simp only [Code.run_compute, Expression.value, orEnd, pure_bind]
  refine (mapped (emptyEnv I) ns _ _ _ _ _ _ _ [] _ length xs long
    (fun x => [encode I.carrier _ x]) (askItem install profile _) (encode I.carrier _)
    (items_mapped xs (encode I.carrier _)) ?_).trans ?_
  · intro i x
    simp only [Round.run_item, Round.run_code, Code.run_compute, Code.run_op, Code.run_ret,
      Expression.value, orEnd, List.mapM_cons, List.mapM_nil, List.map_cons, List.map_nil,
      sized_literal, except_bind_ok, exceptBind_ok, except_pure_ok, pure_bind, noStatics,
      show (emptyEnv I).families = [] from rfl, write_lifted, performAt_noStatics (emptyEnv I)
        ns _ _ _ _ (ofValues_leaf install _), askItem, askLeaf, bind_pure_comp, Functor.map_map]
    rfl
  refine after_map xs (askItem install profile _) fun own h => ?_
  simp only [Code.run_compute, Expression.value, orEnd, projectAt, inScope,
    List.getElem?_cons_succ, List.getElem?_cons_zero, pure_bind,
    Code.run_op, noStatics, performAt_noStatics (emptyEnv I) ns _ _ _ _ (ofValues_leaf install _),
    bind_map_left, askLeaf]
  refine bind_congr fun (blank : D I width) => ?_
  refine (mapped (emptyEnv I) ns _ _ _ _ _ _ _ [] _ pad
    (List.replicate _ ()) List.length_replicate (fun _ => []) (fun _ => pure blank)
    (encode I.carrier (digestType width)) (fun _ _ => rfl) ?_).trans ?_
  · intro i x
    simp only [Round.run_code, Code.run_compute, Code.run_ret, Expression.value, orEnd,
      pure_bind, map_pure]
    rfl
  rw [padded, pure_bind]
  have join := append I own (List.replicate (s.pad.eval ns []) blank)
    (h.trans long) List.length_replicate
  unfold sequence at join
  simp only [Code.run_compute, Expression.value, projectAt, inScope, orEnd, List.getElem?_cons_succ,
    List.getElem?_cons_zero, List.mapM_cons, List.mapM_nil, List.map_cons, List.map_nil,
    length, pad, except_bind_ok, exceptBind_ok, except_pure_ok, pure_bind, digest_family]
  erw [join, pure_bind]
  rfl

end QuodLibrary.HashTree

end
