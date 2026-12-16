module

public import Demonstrandum.Theory.Transport.Slots
public import Demonstrandum.Semantics.Spec.Format
import Demonstrandum.Semantics.Format
import Demonstrandum.Semantics.Value
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# A read of a fixed number of uniform bytes

A slot of a seed is a number of bytes, and a coin is read from the front of them. What a read
does to uniform bytes is stated on the read alone (`UniformRead`): it takes a fixed number of
bytes, whatever bytes follow them, a value read was read from at least that many, and uniform
bytes of that number give every value with one chance. The chance is of a value being read, so
bytes that give no value take nothing from it.

Reads of this kind compose. Two reads, the second from the bytes that the first leaves, take
the sum of their bytes and give each pair with the product of the chances
(`UniformRead.pair`), since the bytes of the two do not overlap. A read through a one-to-one
renaming of its values has the same bytes and chance (`UniformRead.map`), and a read of a
sequence takes the sum of the bytes of its positions and gives each sequence with the product of
their chances (`UniformRead.collect`).

A slot of any width gives each value with that chance where it has the bytes, and gives no value
where it has fewer (`UniformRead.slot_chance`). The chances of all values sum to at most one, so
the one chance is at most the chance of a value under a uniform draw of the type: the slot is
within the ratio one of a uniform draw (`UniformRead.slot_le`).

SKELETON: real.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

/-- The bytes of a slot, in order. -/
def slotAsBytes {width : Nat} (slot : Fin width → Fin 256) : List UInt8 :=
  List.ofFn fun byte => (slot byte).val.toUInt8

/-- A read takes a fixed number of bytes and gives every value with one chance: on a slot of
that number of bytes, followed by any bytes, it gives what a decoder of the slot gives and leaves
the bytes that follow; whatever it reads a value from has that number of bytes more than it
leaves; and a uniform slot decodes to each value with the chance. -/
def UniformRead {Value : Type} (read : Reading Value) (count : Nat) (chance : ENNReal) : Prop :=
  ∃ decode : (Fin count → Fin 256) → Option Value,
    (∀ slot rest, read (slotAsBytes slot ++ rest) = (decode slot).map (·, rest)) ∧
    (∀ bytes value rest, read bytes = some (value, rest) → bytes.length = count + rest.length) ∧
    ∀ value, Pr{let slot ← $ᵗ (Fin count → Fin 256)}[decode slot = some value] = chance

end

public section

/-- The bytes of two slots joined are the bytes of the first and then of the second. -/
theorem slotAsBytes_append {first second : Nat} (low : Fin first → Fin 256)
    (high : Fin second → Fin 256) :
    slotAsBytes (Fin.appendEquiv first second (low, high)) =
      slotAsBytes low ++ slotAsBytes high := by
  have joined : (fun byte => (Fin.appendEquiv first second (low, high) byte).val.toUInt8) =
      Fin.append (fun byte => (low byte).val.toUInt8) (fun byte => (high byte).val.toUInt8) := by
    funext byte
    refine Fin.addCases (fun inLow => ?_) (fun inHigh => ?_) byte
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  unfold slotAsBytes
  rw [joined, List.ofFn_fin_append]

variable {Value Other : Type} {read : Reading Value} {other : Reading Other}
  {count otherCount : Nat} {chance otherChance : ENNReal}

/-- Two reads, the second from the bytes that the first leaves: the bytes of the two add, and
each pair has the product of the chances, since the bytes of the two do not overlap. -/
theorem UniformRead.pair (first : UniformRead read count chance)
    (second : UniformRead other otherCount otherChance) :
    UniformRead (Value := Value × Other)
      (fun bytes => (read bytes).bind fun head =>
        (other head.2).map fun tail => ((head.1, tail.1), tail.2))
      (count + otherCount) (chance * otherChance) := by
  obtain ⟨decodeFirst, readsFirst, lengthFirst, chanceFirst⟩ := first
  obtain ⟨decodeSecond, readsSecond, lengthSecond, chanceSecond⟩ := second
  let join := Fin.appendEquiv (α := Fin 256) count otherCount
  refine ⟨fun slot => (decodeFirst (join.symm slot).1).bind fun head =>
    (decodeSecond (join.symm slot).2).map fun tail => (head, tail), ?_, ?_, ?_⟩
  · intro slot rest
    obtain ⟨⟨low, high⟩, rfl⟩ := join.surjective slot
    dsimp only
    rw [Equiv.symm_apply_apply]
    unfold join
    rw [slotAsBytes_append, List.append_assoc, readsFirst]
    cases decodeFirst low with
    | none => rfl
    | some head =>
      simp only [Option.map_some, Option.bind_some, readsSecond]
      cases decodeSecond high <;> rfl
  · intro bytes value rest found
    obtain ⟨⟨head, middle⟩, readFirst, later⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨⟨tail, last⟩, readSecond, joined⟩ := Option.map_eq_some_iff.mp later
    have same : last = rest := congrArg Prod.snd joined
    rw [lengthFirst _ _ _ readFirst, lengthSecond _ _ _ readSecond, same, Nat.add_assoc]
  · rintro ⟨head, tail⟩
    rw [← SampleableType.prEvent_uniformSample_equiv join]
    simp only [Equiv.symm_apply_apply]
    refine (prEvent_congr _ _
      (fun parts => decodeFirst parts.1 = some head ∧ decodeSecond parts.2 = some tail) ?_).trans
      ((prEvent_uniform_pair _ _).trans (congrArg₂ (· * ·) (chanceFirst head) (chanceSecond tail)))
    intro parts
    cases decodeFirst parts.1 <;> cases decodeSecond parts.2 <;> simp

/-- A read through a one-to-one renaming of its values takes the same bytes and gives every
value with the same chance. -/
theorem UniformRead.map (uniform : UniformRead read count chance) (renamed : Value ≃ Other) :
    UniformRead (Value := Other)
      (fun bytes => (read bytes).map fun found => (renamed found.1, found.2)) count chance := by
  obtain ⟨decode, reads, length, chances⟩ := uniform
  refine ⟨fun slot => (decode slot).map renamed, ?_, ?_, ?_⟩
  · intro slot rest
    dsimp only
    rw [reads]
    cases decode slot <;> rfl
  · intro bytes value rest found
    obtain ⟨⟨before, left⟩, read, joined⟩ := Option.map_eq_some_iff.mp found
    have same : left = rest := congrArg Prod.snd joined
    rw [length _ _ _ read, same]
  · intro value
    refine Eq.trans ?_ (chances (renamed.symm value))
    apply prEvent_congr
    intro slot
    cases decoded : decode slot <;> simp [decoded, ← Equiv.eq_symm_apply]

/-- A read that takes no byte and gives the one value of its type. -/
theorem UniformRead.of_subsingleton [Subsingleton Value] (value : Value) :
    UniformRead (pure value : Reading Value) 0 1 := by
  refine ⟨fun _ => some value, fun _ _ => rfl, ?_, ?_⟩
  · intro bytes found rest read
    have same : bytes = rest := congrArg Prod.snd (Option.some.inj
      (show some (value, bytes) = some (found, rest) from read))
    simp [same]
  · intro found
    simp [Subsingleton.elim value found]

/-- **The chance of a value at a slot of any width**: where the slot has the bytes that the
read takes, each value has the chance of the read, since the bytes after them are not read;
where it has fewer, no value is read. -/
theorem UniformRead.slot_chance (uniform : UniformRead read count chance) (width : Nat)
    (value : Value) :
    Pr{let slot ← $ᵗ (Fin width → Fin 256)}[(read (slotAsBytes slot)).map (·.1) = some value] =
      if count ≤ width then chance else 0 := by
  obtain ⟨decode, reads, length, chances⟩ := uniform
  split
  · rename_i fits
    obtain ⟨left, rfl⟩ := Nat.exists_eq_add_of_le fits
    rw [← SampleableType.prEvent_uniformSample_equiv
      (Fin.appendEquiv (α := Fin 256) count left)]
    have same (parts : (Fin count → Fin 256) × (Fin left → Fin 256)) :
        (read (slotAsBytes (Fin.appendEquiv count left parts))).map (·.1) = decode parts.1 := by
      rcases parts with ⟨low, high⟩
      simp only [slotAsBytes_append, reads, Option.map_map, Function.comp_def]
      cases decode low <;> rfl
    simp only [same]
    rw [SampleableType.prEvent_uniformSample_prod]
    exact (prEvent_bind_unused _ _ (fun slot => decode slot = some value)).trans (chances value)
  · rename_i short
    have none (slot : Fin width → Fin 256) : (read (slotAsBytes slot)).map (·.1) = none := by
      cases found : read (slotAsBytes slot) with
      | none => rfl
      | some pair =>
        have counted := length _ _ _ found
        simp only [slotAsBytes, List.length_ofFn] at counted
        omega
    simp [none]

/-- **A slot is within the ratio one of a uniform draw**: the chances of all values sum to at
most one, so the one chance of each is at most its chance under a uniform draw of the type. -/
theorem UniformRead.slot_le [SampleableType Value] (uniform : UniformRead read count chance)
    (width : Nat) (value : Value) :
    Pr{let slot ← $ᵗ (Fin width → Fin 256)}[(read (slotAsBytes slot)).map (·.1) = some value] ≤
      Pr{let drawn ← $ᵗ Value}[drawn = value] := by
  classical
  let := Fintype.ofFinite Value
  rw [uniform.slot_chance, SampleableType.prEvent_uniformSample_eq_singleton, ← one_div]
  apply (ENNReal.le_div_iff_mul_le (Or.inr one_ne_zero) (Or.inr ENNReal.one_ne_top)).mpr
  have whole := prEvent_decoded_sum_le_one
    (fun slot : Fin width → Fin 256 => (read (slotAsBytes slot)).map (·.1))
  simp only [uniform.slot_chance, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at whole
  rwa [mul_comm]

/-- A read of a sequence, each position from the bytes that the one before leaves: the bytes of
the positions add, and each sequence has the product of the chances of its positions. -/
theorem UniformRead.collect (length : Nat) {β : Fin length → Type}
    (each : (position : Fin length) → Reading (β position)) (counts : Fin length → Nat)
    (chances : Fin length → ENNReal)
    (item : ∀ position, UniformRead (each position) (counts position) (chances position)) :
    UniformRead (Demonstrandum.collect (m := Reading) length each) (∑ position, counts position)
      (∏ position, chances position) := by
  induction length with
  | zero =>
    let empty := fun position : Fin 0 => (Fin.elim0 position : β position)
    have none : each = fun position => pure (empty position) :=
      funext fun position => Fin.elim0 position
    rw [none, collect_pure]
    simpa using UniformRead.of_subsingleton empty
  | succ length step =>
    have rest := step (β := fun position => β position.succ) (fun position => each position.succ)
      (fun position => counts position.succ) (fun position => chances position.succ)
      (fun position => item position.succ)
    have shape : Demonstrandum.collect (m := Reading) (length + 1) each =
        fun bytes => ((each 0 bytes).bind fun head =>
          (Demonstrandum.collect (m := Reading) length (β := fun position => β position.succ)
            (fun position => each position.succ) head.2).map
              fun tail => ((head.1, tail.1), tail.2)).map
                fun found => (Fin.consEquiv β found.1, found.2) := by
      funext bytes
      rw [collect_succ]
      cases each 0 bytes with
      | none => rfl
      | some head =>
        simp only [Option.bind_some]
        cases Demonstrandum.collect (m := Reading) length (β := fun position => β position.succ)
          (fun position => each position.succ) head.2 <;> rfl
    rw [shape, Fin.sum_univ_succ, Fin.prod_univ_succ]
    exact ((item 0).pair rest).map (Fin.consEquiv β)

end

end Demonstrandum
