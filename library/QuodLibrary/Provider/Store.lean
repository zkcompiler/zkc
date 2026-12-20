module

public import QuodLibrary.Provider.Runs
public import Demonstrandum.Semantics.Bounded
import Demonstrandum.Semantics.Types.Size

/-!
# A store of slots: one slot replaced, one slot read, at a position known at run time

A provider keeps what it has made in sequences of a bound: a slot for each handle. This module is
the code that replaces one slot of such a sequence and the code that reads one, at a position
that is a natural of the run, each with its law at every bound.

**The replacement** (`replaceCode`) is one loop over the sequence: the natural asked is converted
once to a position below the bound (`Core.boundedOf`), and each round compares the rounds done
with it (`Core.boundedIs`) and emits the fresh value there and the old item elsewhere. Where the
natural asked is not below the bound the code gives the sequence as it was. Its law
(`replaceCode_run`, `replaceBody_law`): the run is the sequence with the fresh value set at the
natural (`List.set`), at every bound, a literal or a natural parameter alike. The code is nine
statements whatever the bound.

**The read** (`readCode`) converts the natural the same way and reads the item at the position
with the core function `sequence.item`; where the natural is not below the bound it rejects. Its
law (`readCode_run`, `readBody_law`): the run is the item at the natural where there is one and
a rejection where there is none, by the equation of `sequence.item` at typed values
(`apply_sequenceItem_typed`). The code is five statements whatever the bound.

SKELETON: real. No package of the provider is written over the store yet.
-/

namespace QuodLibrary.Provider

open Quod.Datum Quod.Datum.Binders Demonstrandum

public section

/-! ## The code -/

/-- A round of the replacement, over the position asked, the fresh value, the carried unit and
the item of the round: the rounds done as a natural, whether they are the position asked, and
the pair of the unit and the fresh value there or the old item elsewhere. -/
@[expose] def replaceRound (slot : Ty) (bound : Size) {V : Type} (position fresh carried old : V) :
    Code V :=
  .compute .nat (.natural (.index 0)) fun round =>
  .compute .bool (.function Core.boundedIs.key ⟨[bound], []⟩ [round, position]) fun here =>
  .branch slot here (.ret old) (.ret fresh) fun chosen =>
  .compute (.tuple [Core.unit, slot]) (.tuple [carried, chosen]) .ret

/-- The replacement of the slot at a natural, over the sequence, the natural and the fresh
value: the natural as a position below the bound, and where it is one, the loop over the
sequence that emits each item or the fresh value; where it is none, the sequence. -/
@[expose] def replaceCode (slot : Ty) (bound : Size) {V : Type} (sequence index fresh : V) :
    Code V :=
  .compute (.variant [Core.unit, .bounded bound])
    (.function Core.boundedOf.key ⟨[bound], []⟩ [index]) fun found =>
  .cases (.sequence slot bound) found [
    fun _ => .ret sequence,
    fun position =>
      .compute Core.unit (.tuple []) fun nothing =>
      .loop (.tuple [Core.unit, .sequence slot bound]) bound Core.unit nothing [sequence] slot
        (fun carried => .item fun old =>
          .code (replaceRound slot bound position fresh carried old))
        fun looped =>
      .compute (.sequence slot bound) (.project looped 1) .ret] .ret

/-- The body of the replacement: in scope are the fresh value, the natural and the sequence. -/
@[expose] def replaceBody (slot : Ty) (bound : Size) : Body :=
  (replaceCode slot bound (V := Nat) 0 1 2).body 3

/-- The replacement as a definition over a vocabulary, with `naturals` natural parameters. -/
@[expose] def replaceDef (vocabulary : Vocabulary) (naturals : Nat) (slot : Ty) (bound : Size) :
    Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨naturals, [.sequence slot bound, .nat, slot], .sequence slot bound, ⟨[], []⟩⟩
  body := replaceBody slot bound

/-! ## The law -/

section Law

variable {v : Vocabulary} {I : Interpretation v} (environment : Environment I)
  (naturals : List Nat)

/-- **A round of the replacement** at the rounds done, the position asked, the fresh value and
the old item: the unit and the fresh value where the rounds done are the position, and the old
item elsewhere. The bound is read at the round's naturals, where it has the value it has
outside. -/
theorem replaceRound_run (slot : Ty) (bound : Size) (count : Nat)
    (counted : ∀ indices, sized naturals indices bound = .ok count) (position : Fin count)
    (fresh old : Val I.carrier) (round after : Nat) (indices : List Nat) :
    (replaceRound slot bound (.nat position.val) fresh (.tuple []) old).run I environment
        naturals (round :: after :: indices) =
      pure (.tuple [.tuple [], if round = position.val then fresh else old]) := by
  unfold replaceRound
  simp only [Code.run_compute, Expression.value, orEnd,
    strict_index naturals (round :: after :: indices) 0 round rfl, except_map_ok, pure_bind,
    List.mapM_cons, List.mapM_nil, counted, except_bind_ok, exceptBind_ok, except_pure_ok,
    List.map_nil, Interpretation.apply_boundedIs, Code.run_branch, decide_eq_true_eq,
    Code.run_ret]
  by_cases here : round = position.val <;> simp [here]

/-- The rounds of a step that keeps a unit and emits the fresh value at one round and the item
elsewhere, from a round on: the items with the fresh value set at the target, counted from that
round. -/
theorem roundsOver_set {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} (target : Nat)
    (fresh : α) : ∀ (items : List α) (start : Nat),
    roundsOver (fun round item (state : PUnit) =>
        (pure (state, if round = target then fresh else item) : m (PUnit × α))) start items
        PUnit.unit =
      pure (PUnit.unit, if start ≤ target then items.set (target - start) fresh else items)
  | [], start => by simp [roundsOver]
  | item :: rest, start => by
    rw [roundsOver, pure_bind, roundsOver_set target fresh rest (start + 1), map_pure]
    congr 2
    by_cases here : start = target
    · subst here
      simp
    · by_cases before : start < target
      · have split : target - start = (target - (start + 1)) + 1 := by omega
        simp [here, Nat.le_of_lt before, split, show start + 1 ≤ target by omega]
      · simp [here, show ¬ start ≤ target by omega, show ¬ start + 1 ≤ target by omega]

/-- **The law of the replacement at every length**: at a bound that has the value `count`
wherever it is read, at a typed sequence of `count` items of one ground type, any natural and a
typed fresh value, the run of the code gives the sequence of the items with the fresh value set
at the natural (`List.set`), written. Past the length that is the sequence as it was. -/
theorem replaceCode_run (slot : Ty) (bound : Size) {itemType : GroundTy} (count : Nat)
    (counted : ∀ indices, sized naturals indices bound = .ok count) (indices : List Nat)
    (sequence : El I.carrier (.sequence count fun _ => itemType)) (target : Nat)
    (fresh : El I.carrier itemType) :
    (replaceCode slot bound (encode I.carrier _ sequence) (.nat target)
        (encode I.carrier itemType fresh)).run I environment naturals indices =
      pure (.sequence (((List.ofFn (itemAt sequence)).set target fresh).map
        (encode I.carrier itemType)).toArray) := by
  unfold replaceCode
  simp only [Code.run_compute, Expression.value, orEnd, List.mapM_cons, List.mapM_nil, counted,
    except_bind_ok, exceptBind_ok, except_pure_ok, List.map_nil,
    Interpretation.apply_boundedOf, pure_bind]
  by_cases below : target < count
  · simp only [below, ↓reduceIte]
    rw [Code.run_cases_second]
    simp only [Code.run_compute, Expression.value, orEnd, pure_bind]
    rw [Code.run_loop_over environment naturals (fun _ : PUnit => Val.tuple [])
      (encode I.carrier itemType) _ bound _ _ _ _ indices count (counted indices) sequence
      (fun round item state => pure (state, if round = target then fresh else item))
      (fun index carried => by
        simp only [Round.run_item, Round.run_code,
          replaceRound_run environment naturals slot bound count counted ⟨target, below⟩,
          pure_bind]
        by_cases here : index.val = target <;> simp [here])
      PUnit.unit, roundsOver_set target fresh _ 0, pure_bind]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Code.run_compute, Expression.value,
      projectAt, inScope, List.getElem?_cons_succ, List.getElem?_cons_zero, orEnd, Code.run_ret,
      bind_pure]
  · simp only [below, ↓reduceIte]
    rw [Code.run_cases_first]
    simp only [Code.run_ret, pure_bind]
    rw [List.set_eq_of_length_le (by simp; omega), List.map_ofFn, List.toArray_ofFn]
    rfl

/-- **The same law at typed values**: the run gives the sequence with the fresh value at the
natural and each other item kept, as the receipt's `storedAt` writes a slot. -/
theorem replaceCode_run_typed (slot : Ty) (bound : Size) {itemType : GroundTy} (count : Nat)
    (counted : ∀ indices, sized naturals indices bound = .ok count) (indices : List Nat)
    (sequence : El I.carrier (.sequence count fun _ => itemType)) (target : Nat)
    (fresh : El I.carrier itemType) :
    (replaceCode slot bound (encode I.carrier _ sequence) (.nat target)
        (encode I.carrier itemType fresh)).run I environment naturals indices =
      pure (encode I.carrier (.sequence count fun _ => itemType)
        (fun position => if position.val = target then fresh else itemAt sequence position)) := by
  rw [replaceCode_run environment naturals slot bound count counted indices sequence target fresh]
  show _ = pure (Val.sequence (Array.ofFn fun position : Fin count =>
    encode I.carrier itemType (if position.val = target then fresh else itemAt sequence position)))
  congr 2
  apply Array.ext
  · simp
  · intro position inList inArray
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_set, List.getElem_ofFn,
      Array.getElem_ofFn]
    by_cases here : target = position
    · simp [here]
    · simp [here, Ne.symm here]

end Law

/-! ## The body is the run of the code -/

/-- The two readings of the replacement are related, at every bound. -/
theorem replaceCode_related {α : Type} (slot : Ty) (bound : Size) (sequence index fresh : α) :
    Code.Related [fresh, index, sequence] (replaceCode slot bound 0 1 2)
      (replaceCode slot bound sequence index fresh) := by
  repeat (first | intro _ | exact rfl | constructor)

section Body

variable {v : Vocabulary} {I : Interpretation v} (environment : Environment I)
  (naturals : List Nat)

/-- **The law of the replacement at the interpreter**: the interpreter at the body, at the
sequence, the natural and the fresh value, gives the sequence with the fresh value set at the
natural, at every length. -/
theorem replaceBody_law (slot : Ty) (bound : Size) {itemType : GroundTy} (count : Nat)
    (counted : ∀ indices, sized naturals indices bound = .ok count) (indices : List Nat)
    (sequence : El I.carrier (.sequence count fun _ => itemType)) (target : Nat)
    (fresh : El I.carrier itemType) :
    evalBody I environment naturals (replaceBody slot bound) indices
        [encode I.carrier itemType fresh, .nat target, encode I.carrier _ sequence] =
      pure (.sequence (((List.ofFn (itemAt sequence)).set target fresh).map
        (encode I.carrier itemType)).toArray) :=
  (Code.adequate_body I environment naturals (replaceCode_related slot bound _ _ _) indices).trans
    (replaceCode_run environment naturals slot bound count counted indices sequence target fresh)

end Body

/-! ## The read at a position known at run time -/

/-- The read of the slot at a natural, over the sequence and the natural: the natural as a
position below the bound, and the core's item of the sequence there (`Core.sequenceItem`); a
rejection where the natural is not below the bound. -/
@[expose] def readCode (slot : Ty) (bound : Size) {V : Type} (sequence index : V) : Code V :=
  .compute (.variant [Core.unit, .bounded bound])
    (.function Core.boundedOf.key ⟨[bound], []⟩ [index]) fun found =>
  .cases slot found [
    fun _ => rejected slot,
    fun position =>
      .compute slot (.function Core.sequenceItem.key ⟨[bound], [slot]⟩ [sequence, position])
        .ret] .ret

/-- The body of the read: in scope are the natural and the sequence. -/
@[expose] def readBody (slot : Ty) (bound : Size) : Body :=
  (readCode slot bound (V := Nat) 0 1).body 2

/-- The read as a definition over a vocabulary, with `naturals` natural parameters. -/
@[expose] def readDef (vocabulary : Vocabulary) (naturals : Nat) (slot : Ty) (bound : Size) :
    Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨naturals, [.sequence slot bound, .nat], slot, ⟨[], []⟩⟩
  body := readBody slot bound

/-- The two readings of the read's code are related, at the values of its parameters. -/
theorem readCode_related {α : Type} (slot : Ty) (bound : Size) (sequence index : α) :
    Code.Related [index, sequence] (readCode slot bound 0 1)
      (readCode slot bound sequence index) := by
  repeat (first | intro _ | exact rfl | exact rejected_related _ _ |
    constructor)

section Read

variable {v : Vocabulary} {I : Interpretation v} (environment : Environment I)
  (naturals : List Nat)

/-- **The law of the read at every length**: at a slot type whose ground type is `itemType`
wherever it is evaluated, at a bound that has the value `count`, a typed sequence of `count`
items and any natural, the run of the read gives the item at the natural, written, and rejects
where there is none. -/
theorem readCode_run (slot : Ty) (bound : Size) {itemType : GroundTy} (count : Nat)
    (evaluated : ∀ naturals families indices, slot.eval naturals families indices = itemType)
    (counted : ∀ indices, sized naturals indices bound = .ok count) (indices : List Nat)
    (sequence : El I.carrier (.sequence count fun _ => itemType)) (target : Nat) :
    (readCode slot bound (encode I.carrier _ sequence) (.nat target)).run I environment naturals
        indices =
      match (List.ofFn (itemAt sequence))[target]? with
      | some item => pure (encode I.carrier itemType item)
      | none => exit .reject := by
  have family : Ty.family naturals environment.families indices slot = fun _ => itemType := by
    funext arguments
    simp only [Ty.family, evaluated]
  unfold readCode
  simp only [Code.run_compute, Expression.value, orEnd, List.mapM_cons, List.mapM_nil, counted,
    except_bind_ok, exceptBind_ok, except_pure_ok, List.map_nil,
    Interpretation.apply_boundedOf, pure_bind]
  by_cases below : target < count
  · simp only [below, ↓reduceIte, List.getElem?_ofFn, ↓reduceDIte]
    rw [Code.run_cases_second]
    simp only [Code.run_compute, Expression.value, List.mapM_cons, List.mapM_nil, counted,
      except_pure_ok, except_bind_ok, exceptBind_ok, List.map_cons, List.map_nil, family]
    rw [apply_sequenceItem_typed I itemType count sequence ⟨target, below⟩]
    simp only [orEnd, Code.run_ret, bind_pure]
  · simp only [below, ↓reduceIte, List.getElem?_ofFn, ↓reduceDIte]
    rw [Code.run_cases_first]
    simp only [rejected_run, exit_bind]

/-- The law of the read at the interpreter. -/
theorem readBody_law (slot : Ty) (bound : Size) {itemType : GroundTy} (count : Nat)
    (evaluated : ∀ naturals families indices, slot.eval naturals families indices = itemType)
    (counted : ∀ indices, sized naturals indices bound = .ok count) (indices : List Nat)
    (sequence : El I.carrier (.sequence count fun _ => itemType)) (target : Nat) :
    evalBody I environment naturals (readBody slot bound) indices
        [.nat target, encode I.carrier _ sequence] =
      match (List.ofFn (itemAt sequence))[target]? with
      | some item => pure (encode I.carrier itemType item)
      | none => exit .reject :=
  (Code.adequate_body I environment naturals (readCode_related slot bound _ _) indices).trans
    (readCode_run environment naturals slot bound count evaluated counted indices sequence target)

end Read

end

end QuodLibrary.Provider
