module

public import QuodLibrary.Provider.Runs
public import Demonstrandum.Semantics.Bounded
import Demonstrandum.Semantics.Types.Size

/-!
# The laws of the store: a value put at a natural of the run, and the slot read at one

A provider keeps what it has made in sequences of a bound, a slot for each handle, and its
packages write and read them through two pieces of code (`putCode`, `readCode` of
`QuodLibrary.Provider.Datum`). This module is the law of each at every bound, a literal or a
natural parameter alike, over what follows the code.

**The put** (`putCode_run`): at a typed sequence, a natural below the bound and a typed fresh
value, what follows runs at the pair of the natural after the one asked and the sequence with
the fresh value there and every other item kept; at a natural that is not below the bound the
run rejects. The loop is read by the rule of a loop over a typed sequence, as the rounds of a
step that sets one item and carries out the natural after it (`roundsOver_put`).

**The read** (`readCode_run`): at a typed sequence and a natural below the bound, what follows
runs at the item there, by the equation of `sequence.item` at typed values
(`apply_sequenceItem_typed`); at a natural that is not below the bound the run rejects.

SKELETON: real.
-/

namespace QuodLibrary.Provider

open Quod.Datum Quod.Datum.Binders Demonstrandum

public section

/-- The rounds of a step that emits the fresh value at one round and the item elsewhere, and
carries the round after that one from it on, from a round on: the natural after the target where
a round reaches it and the carried natural where none does, and the items with the fresh value
set at the target, counted from that round. -/
theorem roundsOver_put {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} (target : Nat)
    (fresh : α) : ∀ (items : List α) (start carried : Nat),
    roundsOver (fun round item (state : Nat) =>
        (pure (if round = target then round + 1 else state,
          if round = target then fresh else item) : m (Nat × α))) start items carried =
      pure (if start ≤ target ∧ target < start + items.length then target + 1 else carried,
        if start ≤ target then items.set (target - start) fresh else items)
  | [], start, carried => by
    have never : ¬ (start ≤ target ∧ target < start) := by omega
    simp [roundsOver, never]
  | item :: rest, start, carried => by
    rw [roundsOver, pure_bind, roundsOver_put target fresh rest (start + 1), map_pure]
    congr 1
    by_cases here : start = target
    · subst here
      simp
    · by_cases before : start < target
      · have split : target - start = (target - (start + 1)) + 1 := by omega
        have later : start + 1 + rest.length = start + (rest.length + 1) := by omega
        simp [here, Nat.le_of_lt before, split, show start + 1 ≤ target by omega, later]
      · simp [here, show ¬ start ≤ target by omega, show ¬ start + 1 ≤ target by omega]

section Law

variable {v : Vocabulary} {I : Interpretation v} (environment : Environment I)
  (naturals : List Nat)

/-- **A round of the put** at the rounds done, the position asked, the fresh value, the carried
natural and the old item: the natural after the rounds done and the fresh value where the
rounds done are the position, and the carried natural and the old item elsewhere. The bound is
read at the round's naturals, where it has the value it has outside. -/
theorem putRound_run (slot : Ty) (bound : Size) (count : Nat)
    (counted : ∀ indices, sized naturals indices bound = .ok count) (position : Fin count)
    (fresh old : Val I.carrier) (carried round after : Nat) (indices : List Nat) :
    (putRound slot bound (.nat position.val) fresh (.nat carried) old).run I environment
        naturals (round :: after :: indices) =
      pure (.tuple [.nat (if round = position.val then round + 1 else carried),
        if round = position.val then fresh else old]) := by
  have next : strict naturals (round :: after :: indices) (.add (.index 0) (.literal 1)) =
      .ok (round + 1) := by
    simp [strict, NatExpr.eval?]
  unfold putRound
  simp only [Code.run_compute, Expression.value, orEnd,
    strict_index naturals (round :: after :: indices) 0 round rfl, except_map_ok, pure_bind,
    List.mapM_cons, List.mapM_nil, counted, except_bind_ok, exceptBind_ok, except_pure_ok,
    List.map_nil, Interpretation.apply_boundedIs, Code.run_branch, decide_eq_true_eq,
    Code.run_ret, next]
  by_cases here : round = position.val <;> simp [here]

/-- The items of a typed sequence with a fresh value set at a natural, written, are the typed
sequence with the fresh value at the natural and each other item kept, written. -/
theorem set_written {itemType : GroundTy} (count : Nat)
    (sequence : El I.carrier (.sequence count fun _ => itemType)) (target : Nat)
    (fresh : El I.carrier itemType) :
    Val.sequence (((List.ofFn (itemAt sequence)).set target fresh).map
        (encode I.carrier itemType)).toArray =
      encode I.carrier (.sequence count fun _ => itemType)
        (fun position => if position.val = target then fresh else itemAt sequence position) := by
  show _ = Val.sequence (Array.ofFn fun position : Fin count =>
    encode I.carrier itemType (if position.val = target then fresh else itemAt sequence position))
  congr 1
  apply Array.ext
  · simp
  · intro position inList inArray
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_set, List.getElem_ofFn,
      Array.getElem_ofFn]
    by_cases here : target = position
    · simp [here]
    · simp [here, Ne.symm here]

/-- **The law of the put at every length**: at a bound that has the value `count` wherever it
is read, at a typed sequence of `count` items of one ground type, a natural and a typed fresh
value, the run of the code is the run of what follows at the natural after the one asked and
the sequence with the fresh value there and each other item kept; a rejection where the natural
is not below the length. -/
theorem putCode_run (slot : Ty) (bound : Size) {itemType : GroundTy} (count : Nat)
    (counted : ∀ indices, sized naturals indices bound = .ok count) (indices : List Nat)
    (sequence : El I.carrier (.sequence count fun _ => itemType)) (target : Nat)
    (fresh : El I.carrier itemType) (rest : Val I.carrier → Code (Val I.carrier)) :
    (putCode slot bound (encode I.carrier _ sequence) (.nat target)
        (encode I.carrier itemType fresh) rest).run I environment naturals indices =
      if target < count then
        (rest (.tuple [.nat (target + 1), encode I.carrier (.sequence count fun _ => itemType)
          (fun position => if position.val = target then fresh
            else itemAt sequence position)])).run I environment naturals indices
      else exit .reject := by
  unfold putCode
  simp only [Code.run_compute, Expression.value, orEnd, List.mapM_cons, List.mapM_nil, counted,
    except_bind_ok, exceptBind_ok, except_pure_ok, List.map_nil,
    Interpretation.apply_boundedOf, pure_bind]
  by_cases below : target < count
  · simp only [below, ↓reduceIte]
    rw [Code.run_cases_second]
    rw [Code.run_loop_over environment naturals (fun carried : Nat => Val.nat carried)
      (encode I.carrier itemType) _ bound _ _ _ _ indices count (counted indices) sequence
      (fun round item state => pure (if round = target then round + 1 else state,
        if round = target then fresh else item))
      (fun index carried => by
        simp only [Round.run_item, Round.run_code,
          putRound_run environment naturals slot bound count counted ⟨target, below⟩,
          pure_bind]
        by_cases here : index.val = target <;> simp [here])
      target, roundsOver_put target fresh _ 0 target, pure_bind]
    simp only [Nat.zero_le, true_and, Nat.zero_add, List.length_ofFn, below, ↓reduceIte,
      Nat.sub_zero, Code.run_ret, pure_bind, set_written]
  · simp only [below, ↓reduceIte]
    rw [Code.run_cases_first]
    simp only [rejected_run, exit_bind]

/-- **The law of the read at every length**: at a slot type whose ground type is `itemType`
wherever it is evaluated, at a bound that has the value `count`, a typed sequence of `count`
items and a natural, the run of the code is the run of what follows at the item at the natural,
written; a rejection where the natural is not below the length. -/
theorem readCode_run (slot : Ty) (bound : Size) {itemType : GroundTy} (count : Nat)
    (evaluated : ∀ naturals families indices, slot.eval naturals families indices = itemType)
    (counted : ∀ indices, sized naturals indices bound = .ok count) (indices : List Nat)
    (sequence : El I.carrier (.sequence count fun _ => itemType)) (target : Nat)
    (rest : Val I.carrier → Code (Val I.carrier)) :
    (readCode slot bound (encode I.carrier _ sequence) (.nat target) rest).run I environment
        naturals indices =
      if below : target < count then
        (rest (encode I.carrier itemType (itemAt sequence ⟨target, below⟩))).run I environment
          naturals indices
      else exit .reject := by
  have family : Ty.family naturals environment.families indices slot = fun _ => itemType := by
    funext arguments
    simp only [Ty.family, evaluated]
  unfold readCode
  simp only [Code.run_compute, Expression.value, orEnd, List.mapM_cons, List.mapM_nil, counted,
    except_bind_ok, exceptBind_ok, except_pure_ok, List.map_nil,
    Interpretation.apply_boundedOf, pure_bind]
  by_cases below : target < count
  · simp only [below, ↓reduceIte, ↓reduceDIte]
    rw [Code.run_cases_second]
    simp only [Code.run_compute, Expression.value, List.mapM_cons, List.mapM_nil, counted,
      except_pure_ok, except_bind_ok, exceptBind_ok, List.map_cons, List.map_nil, family]
    rw [apply_sequenceItem_typed I itemType count sequence ⟨target, below⟩]
    simp only [orEnd, Code.run_ret, pure_bind]
  · simp only [below, ↓reduceIte, ↓reduceDIte]
    rw [Code.run_cases_first]
    simp only [rejected_run, exit_bind]

end Law

end

end QuodLibrary.Provider
