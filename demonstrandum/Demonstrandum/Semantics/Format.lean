module

public import Demonstrandum.Semantics.Spec.Signature
import Quod.Bytes.Natural.Laws
import Demonstrandum.Semantics.Value

/-!
# The laws of the formats

Where the formats of the primitive types at a profile read back what they write
(`Formats.readsBack`), so does the format of every ground type that is data: the read of the
bytes of a value, followed by any bytes, is the value and those bytes
(`readValue_writeValue`). So it is for the typed meanings of the core functions
(`formatRead_formatWrite`), and two values with the same bytes are the same value
(`formatWrite_injective`).

The converse holds at every ground type, data or not. Where the formats of the primitive
types at a profile accept nothing but what they write (`Formats.canonical`), so does the read
of every ground type: bytes from which a value is read are the bytes of that value, followed
by the bytes that are left (`readValue_canonical`). So a value has one sequence of bytes
(`readValue_injective`), and with both laws the read of a type of data is the inverse of its
write (`readValue_eq_some_iff`).

A natural is read back as it is written, by the one writer and reader of a natural, which
the canonical bytes of the datum use too; that law is a law of bytes
(`Quod.Bytes.Natural.Laws`). A read of a
sequence, which goes through its positions in order, takes every item where each item is
read from the bytes that the one before it leaves (`collect_reads`), and only there
(`collect_eq_some_iff`), so a read of one more item is the read of the first and then of the
rest (`collect_succ`); and where each item's
read takes only the bytes of its item, a read of the whole has read the bytes of its items
(`collect_canonical`).

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum
open Quod.Datum.Bytes (writeNaturalWithin writeNatural readNatural readNatural_writeNatural
  readNatural_canonical)

public section

/-! ## A read through the positions of a sequence -/

/-- The positions from `length - remaining` on, read in order from the state before the
first of them, where each position's read takes its value from the state before it and
leaves the state before the next: the whole takes every value, after the values of the
positions before. -/
theorem collectFrom_reads {σ : Type} {length : Nat} {β : Fin length → Type}
    (each : (position : Fin length) → StateT σ Option (β position))
    (value : (position : Fin length) → β position) (state : Nat → σ)
    (reads : ∀ position : Fin length,
      each position (state position.val) = some (value position, state (position.val + 1))) :
    (remaining : Nat) → (collected : Array ((position : Fin length) × β position)) →
    (within : remaining ≤ length) → (size : collected.size = length - remaining) →
    (inOrder : ∀ (index : Nat) (below : index < collected.size),
      (collected[index]'below).1.val = index) →
    (held : ∀ (index : Nat) (below : index < collected.size) (inside : index < length),
      collected[index]'below = ⟨⟨index, inside⟩, value ⟨index, inside⟩⟩) →
    collectFrom each collected remaining within size inOrder (state (length - remaining)) =
      some (value, state length)
  | 0, collected, within, size, inOrder, held => by
    simp only [collectFrom, Nat.sub_zero]
    show some (_, state length) = some (value, state length)
    congr 2
    funext position
    exact second_of_eq _ position (value position) (held position.val (by omega) position.isLt) _
  | remaining + 1, collected, within, size, inOrder, held => by
    simp only [collectFrom]
    have step := reads ⟨length - (remaining + 1), by omega⟩
    have after : length - (remaining + 1) + 1 = length - remaining := by omega
    show (each _ (state (length - (remaining + 1)))).bind _ = _
    rw [step, Option.bind_some, after]
    apply collectFrom_reads each value state reads remaining
    intro index below inside
    rw [Array.getElem_push]
    split
    · exact held index _ inside
    · have last : index = length - (remaining + 1) := by simp at below; omega
      subst last
      rfl

/-- Where each position's read takes its value from the state before it and leaves the state
before the next, the read of the whole sequence takes every value and leaves the state after
the last position. -/
theorem collect_reads {σ : Type} {length : Nat} {β : Fin length → Type}
    (each : (position : Fin length) → StateT σ Option (β position))
    (value : (position : Fin length) → β position) (state : Nat → σ)
    (reads : ∀ position : Fin length,
      each position (state position.val) = some (value position, state (position.val + 1))) :
    collect (m := StateT σ Option) length each (state 0) = some (value, state length) := by
  have whole := collectFrom_reads each value state reads length (Array.mkEmpty length)
    (Nat.le_refl _) (by simp) (fun index below => by simp at below)
    (fun index below => by simp at below)
  have start : state (length - length) = state 0 := by rw [Nat.sub_self]
  rw [start] at whole
  exact whole

/-- The converse of `collectFrom_reads`: where the positions from `length - remaining` on, read
in order from a state, give values and leave a state, the values agree with those collected
before, and there is a state at every position from `length - remaining` on, the first the
state read from and the last the state left, such that each position's read takes its value
from the state before it and leaves the state before the next. -/
theorem collectFrom_states {σ : Type} {length : Nat} {β : Fin length → Type}
    (each : (position : Fin length) → StateT σ Option (β position)) :
    (remaining : Nat) → (collected : Array ((position : Fin length) × β position)) →
    (within : remaining ≤ length) → (size : collected.size = length - remaining) →
    (inOrder : ∀ (index : Nat) (below : index < collected.size),
      (collected[index]'below).1.val = index) →
    (start : σ) → (value : (position : Fin length) → β position) → (final : σ) →
    collectFrom each collected remaining within size inOrder start = some (value, final) →
      (∀ (index : Nat) (below : index < collected.size),
        value (collected[index]'below).1 = (collected[index]'below).2) ∧
      ∃ state : Nat → σ, state (length - remaining) = start ∧ state length = final ∧
        ∀ position : Fin length, length - remaining ≤ position.val →
          each position (state position.val) = some (value position, state (position.val + 1))
  | 0, collected, _, size, inOrder, start, value, final, read => by
    simp only [collectFrom] at read
    change some (_, start) = some (value, final) at read
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj read)
    refine ⟨fun index below => ?_, fun _ => _, rfl, rfl, fun position past => by omega⟩
    have same : collected[(collected[index]'below).1.val]'(by
        rw [inOrder index below]; exact below) = collected[index]'below := by
      simp only [inOrder index below]
    exact second_of_eq _ _ _ same _
  | remaining + 1, collected, within, size, inOrder, start, value, final, read => by
    simp only [collectFrom] at read
    change (each _ start).bind _ = _ at read
    obtain ⟨⟨first, middle⟩, step, rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨held, state, begins, ends, steps⟩ :=
      collectFrom_states each remaining _ _ _ _ middle value final rest
    have new := held collected.size (by simp)
    rw [Array.getElem_push_eq] at new
    change value ⟨length - (remaining + 1), _⟩ = first at new
    refine ⟨?_, (fun index => if index = length - (remaining + 1) then start else state index),
      ite_eq_left rfl, ?_, ?_⟩
    · intro index below
      have kept := held index (by simp; omega)
      rw [Array.getElem_push_lt below] at kept
      exact kept
    · dsimp only
      rw [ite_eq_right (show length ≠ length - (remaining + 1) by omega), ends]
    · intro position past
      dsimp only
      rw [ite_eq_right (show position.val + 1 ≠ length - (remaining + 1) by omega)]
      by_cases here : position.val = length - (remaining + 1)
      · have named : position = ⟨length - (remaining + 1), by omega⟩ := Fin.ext here
        rw [ite_eq_left here, show position.val + 1 = length - remaining by omega, begins, named,
          new]
        exact step
      · rw [ite_eq_right here]
        exact steps position (by omega)

/-- A read of a whole sequence gives values and leaves a state exactly where there is a state at
every position, the first the state read from and the last the state left, such that each
position's read takes its value from the state before it and leaves the state before the
next. -/
theorem collect_eq_some_iff {σ : Type} {length : Nat} {β : Fin length → Type}
    (each : (position : Fin length) → StateT σ Option (β position))
    (start : σ) (value : (position : Fin length) → β position) (final : σ) :
    collect (m := StateT σ Option) length each start = some (value, final) ↔
      ∃ state : Nat → σ, state 0 = start ∧ state length = final ∧
        ∀ position : Fin length,
          each position (state position.val) = some (value position, state (position.val + 1)) := by
  constructor
  · intro read
    obtain ⟨_, state, begins, ends, steps⟩ := collectFrom_states each length
      (Array.mkEmpty length) le_rfl (by simp) (fun index below => by simp at below) start value
      final read
    rw [Nat.sub_self] at begins steps
    exact ⟨state, begins, ends, fun position => steps position (Nat.zero_le _)⟩
  · rintro ⟨state, rfl, rfl, steps⟩
    exact collect_reads each value state steps

/-- A read of a sequence of one more position is the read of the first position and then the
read of the rest, from the state that the first leaves. -/
theorem collect_succ {σ : Type} {length : Nat} {β : Fin (length + 1) → Type}
    (each : (position : Fin (length + 1)) → StateT σ Option (β position)) (start : σ) :
    collect (m := StateT σ Option) (length + 1) each start =
      (each 0 start).bind fun first =>
        (collect (m := StateT σ Option) length (β := fun position => β position.succ)
          (fun position => each position.succ) first.2).map
            fun rest => (Fin.cons first.1 rest.1, rest.2) := by
  apply Option.ext
  rintro ⟨value, final⟩
  rw [collect_eq_some_iff]
  constructor
  · rintro ⟨state, rfl, rfl, steps⟩
    have rest := (collect_eq_some_iff (β := fun position => β position.succ)
      (fun position => each position.succ) (state 1) (fun position => value position.succ)
      (state (length + 1))).mpr
      ⟨fun index => state (index + 1), rfl, rfl, fun position => steps position.succ⟩
    have first := steps 0
    simp only [Fin.val_zero, Nat.zero_add] at first
    rw [first, Option.bind_some, rest, Option.map_some]
    exact congrArg (fun whole => some (whole, state (length + 1)))
      (Fin.cons_self_tail value)
  · intro read
    obtain ⟨⟨first, middle⟩, head, mapped⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨⟨others, last⟩, rest, joined⟩ := Option.map_eq_some_iff.mp mapped
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj joined
    obtain ⟨state, rfl, rfl, steps⟩ := (collect_eq_some_iff _ _ _ _).mp rest
    refine ⟨(fun | 0 => start | index + 1 => state index), rfl, rfl, ?_⟩
    intro position
    exact Fin.cases head (fun later => steps later) position

/-- The positions from `length - remaining` on, read in order from `start`, where each
position's read takes the bytes of the value it gives and nothing else: where the whole gives
values and leaves `final`, the values agree with those collected before, and `start` is the
bytes of the values from `length - remaining` on, followed by `final`. -/
theorem collectFrom_canonical {α : Type} {length : Nat} {β : Fin length → Type}
    (each : (position : Fin length) → StateT (List α) Option (β position))
    (written : (position : Fin length) → β position → List α)
    (canonical : ∀ (position : Fin length) (before : List α) (value : β position)
      (after : List α), each position before = some (value, after) →
        before = written position value ++ after) :
    (remaining : Nat) → (collected : Array ((position : Fin length) × β position)) →
    (within : remaining ≤ length) → (size : collected.size = length - remaining) →
    (inOrder : ∀ (index : Nat) (below : index < collected.size),
      (collected[index]'below).1.val = index) →
    (start : List α) → (value : (position : Fin length) → β position) → (final : List α) →
    collectFrom each collected remaining within size inOrder start = some (value, final) →
    (∀ (index : Nat) (below : index < collected.size),
      value (collected[index]'below).1 = (collected[index]'below).2) ∧
    start = ((List.ofFn fun position => written position (value position)).drop
      (length - remaining)).flatten ++ final
  | 0, collected, _, _, inOrder, start, value, final, read => by
    simp only [collectFrom] at read
    change some (_, start) = some (value, final) at read
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj read)
    refine ⟨fun index below => ?_, ?_⟩
    · have same : collected[(collected[index]'below).1.val]'(by
          rw [inOrder index below]; exact below) = collected[index]'below := by
        simp only [inOrder index below]
      exact second_of_eq _ _ _ same _
    · rw [List.drop_eq_nil_of_le (by simp), List.flatten_nil, List.nil_append]
  | remaining + 1, collected, within, _, _, start, value, final, read => by
    simp only [collectFrom] at read
    change (each _ start).bind _ = _ at read
    cases first : each ⟨length - (remaining + 1), by omega⟩ start with
    | none => rw [first] at read; cases read
    | some pair =>
      obtain ⟨item, after⟩ := pair
      rw [first, Option.bind_some] at read
      obtain ⟨agrees, rest⟩ := collectFrom_canonical each written canonical remaining _ _ _ _
        after value final read
      have last := agrees collected.size (by simp)
      rw [Array.getElem_push_eq] at last
      change value ⟨length - (remaining + 1), _⟩ = item at last
      refine ⟨fun index below => ?_, ?_⟩
      · have kept := agrees index (by simp; omega)
        rw [Array.getElem_push_lt below] at kept
        exact kept
      · rw [canonical _ start item after first, ← last, rest]
        have split : (List.ofFn fun position => written position (value position)).drop
            (length - (remaining + 1)) =
            written ⟨length - (remaining + 1), by omega⟩
                (value ⟨length - (remaining + 1), by omega⟩) ::
              (List.ofFn fun position => written position (value position)).drop
                (length - remaining) := by
          rw [List.drop_eq_getElem_cons (by simp; omega)]
          simp only [List.getElem_ofFn]
          congr 2
          omega
        rw [split, List.flatten_cons, List.append_assoc]

/-- Where each position's read takes the bytes of the value it gives and nothing else, a read
of the whole sequence that gives values has read the bytes of those values, in order. -/
theorem collect_canonical {α : Type} {length : Nat} {β : Fin length → Type}
    (each : (position : Fin length) → StateT (List α) Option (β position))
    (written : (position : Fin length) → β position → List α)
    (canonical : ∀ (position : Fin length) (before : List α) (value : β position)
      (after : List α), each position before = some (value, after) →
        before = written position value ++ after)
    (start : List α) (value : (position : Fin length) → β position) (final : List α)
    (read : collect (m := StateT (List α) Option) length each start = some (value, final)) :
    start = (List.ofFn fun position => written position (value position)).flatten ++ final := by
  have whole := (collectFrom_canonical each written canonical length (Array.mkEmpty length)
    (Nat.le_refl _) (by simp) (fun index below => by simp at below) start value final read).2
  rw [Nat.sub_self, List.drop_zero] at whole
  exact whole

/-! ## The format of a value -/

variable {carrier : Carriers}

/-- The bytes of a primitive value followed by more bytes, as one array. -/
theorem bytes_append_toArray (written : ByteArray) (rest : List UInt8) :
    (⟨(written.data.toList ++ rest).toArray⟩ : ByteArray) = written ++ ⟨rest.toArray⟩ := by
  apply ByteArray.ext
  simp [ByteArray.data_append]

/-- A sequence is read back from its bytes, followed by any bytes, where each of its items
is, under every formats. -/
theorem readValue_writeValue_sequence (formats : Formats carrier) (profile : Nat)
    {length : Nat} {item : Fin length → GroundTy}
    (each : ∀ position (value : El carrier (item position)) (rest : List UInt8),
      readValue formats profile (item position)
        (writeValue formats profile (item position) value ++ rest) = some (value, rest)) :
    ∀ (value : El carrier (.sequence length item)) (rest : List UInt8),
      readValue formats profile (.sequence length item)
        (writeValue formats profile (.sequence length item) value ++ rest) =
          some (value, rest) := by
  intro value rest
  let written := List.ofFn fun position =>
    writeValue formats profile (item position) (value position)
  have whole := collect_reads (fun position => readValue formats profile (item position))
    value (fun index => (written.drop index).flatten ++ rest) (fun position => by
      have split : written.drop position.val =
          writeValue formats profile (item position) (value position) ::
            written.drop (position.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [written])]
        simp [written]
      simp only [split, List.flatten_cons, List.append_assoc]
      exact each position (value position) _)
  simp only [List.drop_zero, written] at whole
  rw [List.drop_eq_nil_of_le (by simp)] at whole
  rw [writeValue, readValue]
  exact whole

mutual

/-- Where the formats of the primitive types at a profile read back what they write, a value
of a type of data is read back from its bytes, followed by any bytes. -/
theorem readValue_writeValue (formats : Formats carrier) (profile : Nat)
    (lawful : formats.readsBack profile) :
    (type : GroundTy) → type.isData = true → (value : El carrier type) → (rest : List UInt8) →
      readValue formats profile type (writeValue formats profile type value ++ rest) =
        some (value, rest)
  | .bool, _, value, _ => by
    cases value <;> rfl
  | .nat, _, value, rest => readNatural_writeNatural value rest
  | .bounded _, _, value, rest => by
    simp only [writeValue, readValue, readNatural_writeNatural, value.isLt, dite_true]
    rfl
  | .bytes, _, value, rest => by
    have length : value.size = value.data.toList.length := rfl
    simp only [writeValue, readValue, List.append_assoc, readNatural_writeNatural]
    rw [length]
    simp only [List.length_append, Nat.le_add_right, ite_true, List.take_left, List.drop_left]
    rfl
  | .primitive key, _, value, rest => by
    have step := lawful key value ⟨rest.toArray⟩
    rw [writeValue, readValue, bytes_append_toArray, step]
    rfl
  | .sequence length item, data, value, rest => by
    have each : ∀ position, GroundTy.isData (item position) = true := by
      rw [GroundTy.isData] at data
      exact everyPosition_eq_true.mp data
    exact readValue_writeValue_sequence formats profile
      (fun position => readValue_writeValue formats profile lawful (item position)
        (each position)) value rest
  | .tuple items, data, value, rest => by
    rw [GroundTy.isData] at data
    simp only [writeValue, readValue]
    exact readAll_writeAll formats profile lawful items data value rest
  | .variant cases, data, value, rest => by
    rw [GroundTy.isData] at data
    simp only [writeValue, readValue, List.append_assoc, readNatural_writeNatural]
    exact readAny_writeAny formats profile lawful cases data value rest
  | .handle _ _ _, data, _, _ => absurd data (by simp [GroundTy.isData])
termination_by structural type => type

/-- The values of a tuple of types of data are read back from their bytes, followed by any
bytes. -/
theorem readAll_writeAll (formats : Formats carrier) (profile : Nat)
    (lawful : formats.readsBack profile) :
    (types : List GroundTy) → GroundTy.isDataAll types = true → (values : ElAll carrier types) →
    (rest : List UInt8) →
      readAll formats profile types (writeAll formats profile types values ++ rest) =
        some (values, rest)
  | [], _, _, _ => rfl
  | type :: others, data, (first, remaining), rest => by
    rw [GroundTy.isDataAll, Bool.and_eq_true] at data
    simp only [writeAll, readAll, List.append_assoc,
      readValue_writeValue formats profile lawful type data.1 first,
      readAll_writeAll formats profile lawful others data.2 remaining rest]
termination_by structural types => types

/-- A value of a variant of types of data is read back at the position of its case from the
bytes of its payload, followed by any bytes. -/
theorem readAny_writeAny (formats : Formats carrier) (profile : Nat)
    (lawful : formats.readsBack profile) :
    (types : List GroundTy) → GroundTy.isDataAll types = true → (value : ElAny carrier types) →
    (rest : List UInt8) →
      readAny formats profile types (writeAny formats profile types value).1
          ((writeAny formats profile types value).2 ++ rest) = some (value, rest)
  | [], _, value, _ => nomatch value
  | type :: _, data, .inl value, rest => by
    rw [GroundTy.isDataAll, Bool.and_eq_true] at data
    simp only [writeAny, readAny,
      readValue_writeValue formats profile lawful type data.1 value rest]
    rfl
  | _ :: others, data, .inr value, rest => by
    rw [GroundTy.isDataAll, Bool.and_eq_true] at data
    simp only [writeAny, readAny, readAny_writeAny formats profile lawful others data.2 value rest]
    rfl
termination_by structural types => types

end

/-- Where the formats of the primitive types at a profile read back what they write, two
values of a type of data with the same bytes are the same value. -/
theorem writeValue_injective (formats : Formats carrier) (profile : Nat)
    (lawful : formats.readsBack profile) (type : GroundTy) (data : type.isData = true) :
    Function.Injective (writeValue formats profile type) := by
  intro first second same
  have read := readValue_writeValue formats profile lawful type data first []
  rw [same, readValue_writeValue formats profile lawful type data second []] at read
  exact ((Prod.mk.inj (Option.some.inj read)).1).symm

/-! ## What a read accepts -/

mutual

/-- Where the formats of the primitive types at a profile accept nothing but what they write,
so does the read of a value of every ground type: bytes from which a value is read are the
bytes of that value, followed by the bytes that are left. A handle is never read, so the law
holds at every type, data or not. -/
theorem readValue_canonical (formats : Formats carrier) (profile : Nat)
    (canonical : formats.canonical profile) :
    (type : GroundTy) → (bytes : List UInt8) → (value : El carrier type) → (rest : List UInt8) →
      readValue formats profile type bytes = some (value, rest) →
        bytes = writeValue formats profile type value ++ rest
  | .bool, _, _, _, read => by
    simp only [readValue] at read
    split at read
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj read)
      rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj read)
      rfl
    · cases read
  | .nat, bytes, value, rest, read => readNatural_canonical bytes value rest read
  | .bounded _, bytes, _, _, read => by
    simp only [readValue] at read
    split at read
    · rename_i natural after reads
      split at read
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj read)
        exact readNatural_canonical bytes natural after reads
      · cases read
    · cases read
  | .bytes, bytes, _, _, read => by
    simp only [readValue] at read
    split at read
    · rename_i length after reads
      split at read
      · rename_i enough
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj read)
        have size : (⟨(after.take length).toArray⟩ : ByteArray).size = length := by
          simp [ByteArray.size, enough]
        rw [readNatural_canonical bytes length after reads]
        simp only [writeValue, size, List.append_assoc]
        simp
      · cases read
    · cases read
  | .primitive key, bytes, value, rest, read => by
    simp only [readValue] at read
    cases reads : formats.read profile key ⟨bytes.toArray⟩ with
    | none => rw [reads] at read; cases read
    | some pair =>
      obtain ⟨found, after⟩ := pair
      simp only [reads, Option.map_some, Option.some.injEq] at read
      obtain ⟨sameValue, sameRest⟩ := Prod.mk.inj read
      subst value rest
      have whole := congrArg (fun array : ByteArray => array.data.toList)
        (canonical key _ found after reads)
      simp only [ByteArray.data_append, Array.toList_append] at whole
      exact whole
  | .sequence _ item, bytes, value, rest, read => by
    rw [writeValue]
    exact collect_canonical (fun position => readValue formats profile (item position))
      (fun position => writeValue formats profile (item position))
      (fun position => readValue_canonical formats profile canonical (item position))
      bytes value rest read
  | .tuple items, bytes, values, rest, read =>
    readAll_canonical formats profile canonical items bytes values rest read
  | .variant cases, bytes, value, rest, read => by
    simp only [readValue] at read
    split at read
    · rename_i position after reads
      obtain ⟨same, payload⟩ :=
        readAny_canonical formats profile canonical cases position after value rest read
      rw [readNatural_canonical bytes position after reads, payload, same, writeValue,
        List.append_assoc]
    · cases read
  | .handle _ _ _, _, _, _, read => nomatch read
termination_by structural type => type

/-- Bytes from which the values of a tuple are read are the bytes of those values, followed by
the bytes that are left. -/
theorem readAll_canonical (formats : Formats carrier) (profile : Nat)
    (canonical : formats.canonical profile) :
    (types : List GroundTy) → (bytes : List UInt8) → (values : ElAll carrier types) →
    (rest : List UInt8) → readAll formats profile types bytes = some (values, rest) →
      bytes = writeAll formats profile types values ++ rest
  | [], bytes, _, _, read => by
    change some ((), bytes) = some _ at read
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj read)
    rfl
  | type :: others, bytes, _, _, read => by
    simp only [readAll] at read
    split at read
    · rename_i first after reads
      split at read
      · rename_i remaining left readsRest
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj read)
        rw [readValue_canonical formats profile canonical type bytes first after reads,
          readAll_canonical formats profile canonical others after remaining left readsRest,
          writeAll, List.append_assoc]
      · cases read
    · cases read
termination_by structural types => types

/-- Bytes from which a value of a variant is read at a position are the bytes of its payload,
followed by the bytes that are left, and the position is the position of its case. -/
theorem readAny_canonical (formats : Formats carrier) (profile : Nat)
    (canonical : formats.canonical profile) :
    (types : List GroundTy) → (position : Nat) → (bytes : List UInt8) →
    (value : ElAny carrier types) → (rest : List UInt8) →
    readAny formats profile types position bytes = some (value, rest) →
      position = (writeAny formats profile types value).1 ∧
        bytes = (writeAny formats profile types value).2 ++ rest
  | [], _, _, _, _, read => nomatch read
  | type :: _, 0, bytes, value, rest, read => by
    rw [readAny] at read
    cases reads : readValue formats profile type bytes with
    | none => rw [reads] at read; cases read
    | some pair =>
      obtain ⟨found, after⟩ := pair
      simp only [reads, Option.map_some, Option.some.injEq] at read
      obtain ⟨sameValue, sameRest⟩ := Prod.mk.inj read
      subst value rest
      exact ⟨rfl, readValue_canonical formats profile canonical type bytes found after reads⟩
  | _ :: others, position + 1, bytes, value, rest, read => by
    rw [readAny] at read
    cases reads : readAny formats profile others position bytes with
    | none => rw [reads] at read; cases read
    | some pair =>
      obtain ⟨found, after⟩ := pair
      simp only [reads, Option.map_some, Option.some.injEq] at read
      obtain ⟨sameValue, sameRest⟩ := Prod.mk.inj read
      subst value rest
      obtain ⟨same, payload⟩ :=
        readAny_canonical formats profile canonical others position bytes found after reads
      exact ⟨congrArg (· + 1) same, payload⟩
termination_by structural types => types

end

/-- Where the formats of the primitive types at a profile accept nothing but what they write,
a value has one sequence of bytes: two byte strings from which the same value is read, with
the same bytes after it, are the same. -/
theorem readValue_injective (formats : Formats carrier) (profile : Nat)
    (canonical : formats.canonical profile) (type : GroundTy) (first second : List UInt8)
    (value : El carrier type) (rest : List UInt8)
    (readFirst : readValue formats profile type first = some (value, rest))
    (readSecond : readValue formats profile type second = some (value, rest)) :
    first = second :=
  (readValue_canonical formats profile canonical type first value rest readFirst).trans
    (readValue_canonical formats profile canonical type second value rest readSecond).symm

/-- Where the formats of the primitive types at a profile read back what they write and accept
nothing else, the read of a value of a type of data is the inverse of its write: it gives a
value and the bytes after it exactly where the bytes are the bytes of that value followed by
those bytes. -/
theorem readValue_eq_some_iff (formats : Formats carrier) (profile : Nat)
    (lawful : formats.readsBack profile) (canonical : formats.canonical profile)
    (type : GroundTy) (data : GroundTy.isData type = true) (bytes : List UInt8)
    (value : El carrier type) (rest : List UInt8) :
    readValue formats profile type bytes = some (value, rest) ↔
      bytes = writeValue formats profile type value ++ rest :=
  ⟨readValue_canonical formats profile canonical type bytes value rest, fun written =>
    written ▸ readValue_writeValue formats profile lawful type data value rest⟩

/-! ## The core functions of the formats -/

/-- Where the formats of the primitive types at the profile read back what they write, the
read of the bytes of a value of a type of data, followed by any bytes, is that value and
those bytes: the second case of the read. -/
theorem formatRead_formatWrite (formats : Formats carrier) (statics : Statics)
    (lawful : formats.readsBack statics.profile) (data : (statics.ground Core.T).isData = true)
    (value : El carrier (statics.ground Core.T)) (rest : ByteArray) :
    let written : ByteArray := formatWrite carrier formats statics (value, ())
    formatRead carrier formats statics (written ++ rest, ()) =
      (Sum.inr (Sum.inl (value, rest, ())) : Result carrier statics Core.formatRead.result) := by
  intro written
  have joined : (written ++ rest).data.toList =
      writeValue formats statics.profile (statics.ground Core.T) value ++ rest.data.toList := by
    simp [written, formatWrite, ByteArray.data_append]
  unfold formatRead
  rw [joined, readValue_writeValue formats statics.profile lawful _ data value]

/-- Where the formats of the primitive types at the profile read back what they write, two
values of a type of data that are written as the same bytes are the same value. -/
theorem formatWrite_injective (formats : Formats carrier) (statics : Statics)
    (lawful : formats.readsBack statics.profile) (data : (statics.ground Core.T).isData = true)
    (first second : El carrier (statics.ground Core.T))
    (same : formatWrite carrier formats statics (first, ()) =
      formatWrite carrier formats statics (second, ())) :
    first = second := by
  have readFirst := formatRead_formatWrite formats statics lawful data first ByteArray.empty
  have readSecond := formatRead_formatWrite formats statics lawful data second ByteArray.empty
  simp only at readFirst readSecond
  rw [same, readSecond] at readFirst
  injection readFirst with readFirst
  injection readFirst with readFirst
  exact (Prod.mk.inj readFirst).1.symm

/-! ## The core's functions of formats, found

Each is found by computation, whatever keys the core lists before it. -/

/-- The core's write of a format has its typed meaning at every interpretation. -/
theorem Interpretation.typed?_formatWrite {vocabulary : Vocabulary}
    (I : Interpretation vocabulary) :
    I.typed? Core.formatWrite.key = some ⟨Core.formatWrite,
      .total fun inputs => formatWrite I.carrier I.formats inputs.values⟩ := rfl

/-- The core's read of a format has its typed meaning at every interpretation. -/
theorem Interpretation.typed?_formatRead {vocabulary : Vocabulary}
    (I : Interpretation vocabulary) :
    I.typed? Core.formatRead.key = some ⟨Core.formatRead,
      .total fun inputs => formatRead I.carrier I.formats inputs.values⟩ := rfl

/-- The core's decoder of a coin has its typed meaning at every interpretation. -/
theorem Interpretation.typed?_coinDecode {vocabulary : Vocabulary}
    (I : Interpretation vocabulary) :
    I.typed? Core.coinDecode.key = some ⟨Core.coinDecode,
      .total fun inputs => coinDecode I.carrier inputs.values⟩ := rfl

/-- The core function that writes a value in the format of its type, applied through an
interpretation at a profile and a type: the bytes of the value in that format. -/
theorem Interpretation.apply_formatWrite {vocabulary : Vocabulary} (I : Interpretation vocabulary)
    (profile : Nat) (family : List Nat → GroundTy) (value : El I.carrier (family [])) :
    I.apply Core.formatWrite.key ⟨[profile], [family]⟩ [encode I.carrier (family []) value] =
      .ok (.bytes ⟨(writeValue I.formats profile (family []) value).toArray⟩) := by
  have fits : (1 = Core.formatWrite.statics.naturals ∧
      1 = Core.formatWrite.statics.families.length) = True := eq_true (by decide +kernel)
  simp [Interpretation.apply, I.typed?_formatWrite, FunctionMeaning.call, Statics.fits]
  rw [dite_eq_left_of_eq_true fits]
  have decoded : decodeAll I.carrier [family []] [encode I.carrier (family []) value] =
      some (value, ()) := decodeAll_encodeAll I.carrier [family []] (value, ())
  change (inScope (decodeAll I.carrier [family []] [encode I.carrier (family []) value])).bind
    _ = _
  rw [decoded]
  rfl

end

end Demonstrandum
