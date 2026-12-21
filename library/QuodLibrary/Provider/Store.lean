module

public import QuodLibrary.Provider.Runs
public import Demonstrandum.Semantics.Bounded
import Demonstrandum.Semantics.Plain
import Demonstrandum.Semantics.Sequences
import Demonstrandum.Semantics.Types.Size

/-!
# The laws of the store: a value put at a natural of the run, and the slot read at one

A provider keeps what it has made in sequences of a bound, a slot for each handle, and its
packages write and read them through two pieces of code (`putCode`, `readCode` of
`QuodLibrary.Provider.Datum`). This module is the law of each at every bound, a literal or a
natural parameter alike, over what follows the code.

**The put** (`putCode_run`): at a typed sequence, a natural below the bound and a typed fresh
value, what follows runs at the pair of the natural after the one asked and the sequence with
the fresh value there and every other item kept, by the equations of `sequence.update` at typed
values (`apply_sequenceUpdate_typed`) and of `nat.add`; at a natural that is not below the
bound the run rejects.

**The read** (`readCode_run`): at a typed sequence and a natural below the bound, what follows
runs at the item there, by the equation of `sequence.item` at typed values
(`apply_sequenceItem_typed`); at a natural that is not below the bound the run rejects.

SKELETON: real.
-/

namespace QuodLibrary.Provider

open Quod.Datum Quod.Datum.Binders Demonstrandum

public section

section Law

variable {v : Vocabulary} {I : Interpretation v} (environment : Environment I)
  (naturals : List Nat)

/-- **The law of the put at every length**: at a slot type whose ground type is `itemType`
wherever it is evaluated, at a bound that has the value `count` wherever it is read, at a typed
sequence of `count` items, a natural and a typed fresh value, the run of the code is the run of
what follows at the natural after the one asked and the sequence with the fresh value there and
each other item kept; a rejection where the natural is not below the length. -/
theorem putCode_run (slot : Ty) (bound : Size) {itemType : GroundTy} (count : Nat)
    (evaluated : ∀ naturals families indices, slot.eval naturals families indices = itemType)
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
  have family : Ty.family naturals environment.families indices slot = fun _ => itemType := by
    funext arguments
    simp only [Ty.family, evaluated]
  unfold putCode
  simp only [Code.run_compute, Expression.value, orEnd, List.mapM_cons, List.mapM_nil, counted,
    except_bind_ok, exceptBind_ok, except_pure_ok, List.map_nil,
    Interpretation.apply_boundedOf, pure_bind]
  by_cases below : target < count
  · simp only [below, ↓reduceIte]
    rw [Code.run_cases_second]
    simp only [Code.run_ret, Code.run_compute, Expression.value, List.mapM_cons,
      List.mapM_nil, counted, except_pure_ok, except_bind_ok, exceptBind_ok, List.map_cons,
      List.map_nil, family, pure_bind]
    rw [apply_sequenceUpdate_typed I itemType count sequence ⟨target, below⟩ fresh]
    simp only [orEnd, pure_bind, strict_literal, except_map_ok,
      Interpretation.apply_natAdd]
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
