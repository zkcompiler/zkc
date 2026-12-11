module

public import Demonstrandum.Semantics.Spec.Signature
public import Quod.Bytes.Frame

/-!
# The laws of the formats

Where the formats of the primitive types at a profile read back what they write
(`Formats.readsBack`), so does the format of every ground type that is data: the read of the
bytes of a value, followed by any bytes, is the value and those bytes
(`readValue_writeValue`). So it is for the typed meanings of the core functions
(`formatRead_formatWrite`), and two values with the same bytes are the same value
(`formatWrite_injective`).

The writer of a natural is the datum's (`data_writeNat`): the layout is written here as a
structural recursion on a list, which a proof unfolds, and it is the same function of the
natural. A natural is read back as it is written (`readNatural_writeNatural`), and a read of a
sequence, which goes through its positions in order, takes every item where each item is
read from the bytes that the one before it leaves (`collect_reads`).

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-! ## Naturals -/

/-- A natural below the fuel has all of its digits: the fuel does not matter. -/
theorem writeNaturalWithin_eq (fuel other value : Nat) (below : value < fuel)
    (belowOther : value < other) :
    writeNaturalWithin fuel value = writeNaturalWithin other value := by
  induction fuel generalizing other value with
  | zero => omega
  | succ fuel step =>
    cases other with
    | zero => omega
    | succ other =>
      unfold writeNaturalWithin
      split
      · rfl
      · rw [step other (value / 128) (by omega) (by omega)]

/-- The datum's writer of a natural writes the digits of the natural after what it was given:
the writer of a natural here is the datum's. -/
theorem data_writeNat (out : ByteArray) (value : Nat) :
    (Bytes.writeNat out value).data.toList = out.data.toList ++ writeNatural value := by
  induction value using Nat.strong_induction_on generalizing out with
  | _ value step =>
    rw [Bytes.writeNat, writeNatural, writeNaturalWithin]
    split
    · simp [ByteArray.push]
    · rw [step (value / 128) (by omega), writeNatural,
        writeNaturalWithin_eq (value / 128 + 1) value (value / 128) (by omega) (by omega)]
      simp [ByteArray.push]

/-- A natural below the fuel is read back from its digits, followed by any bytes. -/
theorem readNatural_writeNaturalWithin :
    (fuel value : Nat) → value < fuel → (rest : List UInt8) →
      readNatural (writeNaturalWithin fuel value ++ rest) = some (value, rest)
  | 0, _, below, _ => absurd below (Nat.not_lt_zero _)
  | fuel + 1, value, below, rest => by
    unfold writeNaturalWithin
    by_cases small : value < 128
    · have digit : value.toUInt8.toNat = value := by
        simp only [Nat.toUInt8, UInt8.toNat_ofNat', Nat.reducePow, Nat.mod_succ_eq_iff_lt,
          Nat.succ_eq_add_one, Nat.reduceAdd]
        omega
      simp only [small, ↓reduceIte, List.cons_append, List.nil_append, readNatural, digit]
    · have high : value / 128 < fuel := by omega
      have digit : (value % 128 + 128).toUInt8.toNat = value % 128 + 128 := by
        simp only [Nat.toUInt8, UInt8.ofNat_add, UInt8.reduceOfNat, UInt8.toNat_add,
          UInt8.toNat_ofNat', Nat.reducePow, UInt8.reduceToNat, Nat.mod_add_mod,
          Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one, Nat.reduceAdd]
        omega
      have notZero : value / 128 ≠ 0 := by omega
      have notDigit : ¬value % 128 + 128 < 128 := by omega
      simp only [small, ↓reduceIte, List.cons_append, readNatural, digit, notDigit,
        readNatural_writeNaturalWithin fuel (value / 128) high rest, notZero,
        Option.some.injEq, Prod.mk.injEq, and_true]
      omega

/-- A natural is read back from its bytes, followed by any bytes. -/
theorem readNatural_writeNatural (value : Nat) (rest : List UInt8) :
    readNatural (writeNatural value ++ rest) = some (value, rest) :=
  readNatural_writeNaturalWithin (value + 1) value (Nat.lt_succ_self value) rest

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

/-! ## The format of a value -/

variable {carrier : Carriers}

/-- The bytes of a primitive value followed by more bytes, as one array. -/
theorem bytes_append_toArray (written : ByteArray) (rest : List UInt8) :
    (⟨(written.data.toList ++ rest).toArray⟩ : ByteArray) = written ++ ⟨rest.toArray⟩ := by
  apply ByteArray.ext
  simp [ByteArray.data_append]

mutual

/-- Where the formats of the primitive types at a profile read back what they write, a value
of a type of data is read back from its bytes, followed by any bytes. -/
theorem readValue_writeValue (formats : Formats carrier) (profile : Nat)
    (lawful : formats.readsBack profile) :
    (type : GroundTy) → isData type = true → (value : El carrier type) → (rest : List UInt8) →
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
    have each : ∀ position, isData (item position) = true := by
      rw [isData] at data
      exact everyPosition_eq_true.mp data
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
        exact readValue_writeValue formats profile lawful (item position) (each position)
          (value position) _)
    simp only [List.drop_zero, written] at whole
    rw [List.drop_eq_nil_of_le (by simp)] at whole
    rw [writeValue, readValue]
    exact whole
  | .tuple items, data, value, rest => by
    rw [isData] at data
    simp only [writeValue, readValue]
    exact readAll_writeAll formats profile lawful items data value rest
  | .variant cases, data, value, rest => by
    rw [isData] at data
    simp only [writeValue, readValue, List.append_assoc, readNatural_writeNatural]
    exact readAny_writeAny formats profile lawful cases data value rest
  | .handle _ _ _, data, _, _ => absurd data (by simp [isData])
termination_by structural type => type

/-- The values of a tuple of types of data are read back from their bytes, followed by any
bytes. -/
theorem readAll_writeAll (formats : Formats carrier) (profile : Nat)
    (lawful : formats.readsBack profile) :
    (types : List GroundTy) → isDataAll types = true → (values : ElAll carrier types) →
    (rest : List UInt8) →
      readAll formats profile types (writeAll formats profile types values ++ rest) =
        some (values, rest)
  | [], _, _, _ => rfl
  | type :: others, data, (first, remaining), rest => by
    rw [isDataAll, Bool.and_eq_true] at data
    simp only [writeAll, readAll, List.append_assoc,
      readValue_writeValue formats profile lawful type data.1 first,
      readAll_writeAll formats profile lawful others data.2 remaining rest]
termination_by structural types => types

/-- A value of a variant of types of data is read back at the position of its case from the
bytes of its payload, followed by any bytes. -/
theorem readAny_writeAny (formats : Formats carrier) (profile : Nat)
    (lawful : formats.readsBack profile) :
    (types : List GroundTy) → isDataAll types = true → (value : ElAny carrier types) →
    (rest : List UInt8) →
      readAny formats profile types (writeAny formats profile types value).1
          ((writeAny formats profile types value).2 ++ rest) = some (value, rest)
  | [], _, value, _ => nomatch value
  | type :: _, data, .inl value, rest => by
    rw [isDataAll, Bool.and_eq_true] at data
    simp only [writeAny, readAny, readValue_writeValue formats profile lawful type data.1 value rest]
    rfl
  | _ :: others, data, .inr value, rest => by
    rw [isDataAll, Bool.and_eq_true] at data
    simp only [writeAny, readAny, readAny_writeAny formats profile lawful others data.2 value rest]
    rfl
termination_by structural types => types

end

/-! ## The core functions of the formats -/

/-- Where the formats of the primitive types at the profile read back what they write, the
read of the bytes of a value of a type of data, followed by any bytes, is that value and
those bytes: the second case of the read. -/
theorem formatRead_formatWrite (formats : Formats carrier) (statics : Statics)
    (lawful : formats.readsBack statics.profile) (data : isData (statics.ground Core.T) = true)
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
    (lawful : formats.readsBack statics.profile) (data : isData (statics.ground Core.T) = true)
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

end

end Demonstrandum
