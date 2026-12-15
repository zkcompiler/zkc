module

public import Demonstrandum.Semantics.Checked.Safe
import Demonstrandum.Semantics.Value

/-!
# Values that read at types, by position

The values in scope of a body read at the types in scope, one by one. Code names a value by
its position, and the check names its type by the same position: so where the types at some
positions are there, the values at those positions are there and read at them.
-/

namespace Demonstrandum

open Quod.Datum

public section

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

/-- A typed value, written in the universal form, reads at its type. -/
theorem reads_encode (type : GroundTy) (value : El I.carrier type) :
    Reads I type (encode I.carrier type value) := by
  simp [Reads]

/-- Typed values, written in the universal form, read at their types. -/
theorem readsAll_encodeAll (types : List GroundTy) (values : ElAll I.carrier types) :
    ReadsAll I types (encodeAll I.carrier types values) := by
  simp [ReadsAll]

/-- No value reads at no type. -/
theorem readsAll_nil : ReadsAll I [] [] := rfl

/-- Values read at types where the first reads at the first and the others at the others. -/
theorem readsAll_cons {type : GroundTy} {types : List GroundTy} {value : Val I.carrier}
    {values : List (Val I.carrier)} :
    ReadsAll I (type :: types) (value :: values) ↔
      Reads I type value ∧ ReadsAll I types values := by
  unfold ReadsAll Reads
  rw [decodeAll]
  cases decode I.carrier type value <;> cases decodeAll I.carrier types values <;> simp
  rfl

/-- Values that read at types are as many as the types. -/
theorem ReadsAll.length_eq : {types : List GroundTy} → {values : List (Val I.carrier)} →
    ReadsAll I types values → values.length = types.length
  | [], [], _ => rfl
  | [], _ :: _, reads => by simp [ReadsAll, decodeAll] at reads
  | _ :: _, [], reads => by simp [ReadsAll, decodeAll] at reads
  | _ :: _, _ :: _, reads => by
    simpa using ((readsAll_cons I).mp reads).2.length_eq

/-- The value at a position where the type at that position is: it is there, and reads. -/
theorem ReadsAll.at : {types : List GroundTy} → {values : List (Val I.carrier)} →
    ReadsAll I types values → (position : Nat) → (type : GroundTy) →
    types[position]? = some type → ∃ value, values[position]? = some value ∧ Reads I type value
  | [], _, _, _, _, found => by simp at found
  | _ :: _, [], reads, _, _, _ => by simp [ReadsAll, decodeAll] at reads
  | _ :: _, value :: _, reads, 0, type, found => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at found
    exact ⟨value, rfl, found ▸ ((readsAll_cons I).mp reads).1⟩
  | _ :: _, _ :: _, reads, position + 1, type, found => by
    simpa using ((readsAll_cons I).mp reads).2.at position type (by simpa using found)

/-- The values at positions where the types at those positions are: they are there, in order,
and read at them. -/
theorem ReadsAll.valuesAt {naturals : List Nat} {families : List (List Nat → GroundTy)}
    {indices : List Nat} {context : List Ty} {values : List (Val I.carrier)}
    (reads : ReadsAll I (groundAll naturals families indices context) values) :
    (positions : List Nat) → (types : List Ty) → typesAt context positions = some types →
    ∃ found, Demonstrandum.valuesAt values positions = some found ∧
      ReadsAll I (groundAll naturals families indices types) found
  | [], types, found => by
    simp only [typesAt, Option.some.injEq] at found
    subst found
    exact ⟨[], rfl, readsAll_nil I⟩
  | position :: rest, types, found => by
    simp only [typesAt] at found
    cases first : context[position]? with
    | none => simp [first] at found
    | some type =>
      cases others : typesAt context rest with
      | none => simp [first, others] at found
      | some tail =>
        simp only [first, others, Option.some.injEq] at found
        subst found
        obtain ⟨value, there, valueReads⟩ :=
          reads.at I position (type.eval naturals families indices) (by simp [groundAll, first])
        obtain ⟨values', those, othersRead⟩ := reads.valuesAt rest tail others
        exact ⟨value :: values', by simp [Demonstrandum.valuesAt, there, those],
          (readsAll_cons I).mpr ⟨valueReads, othersRead⟩⟩

/-! ## The form of a value that reads at a type

`decode` is by structural recursion with a last case for every shape that is not the type's,
so each fact here is read off one case of it by evaluation. -/

/-- Where each position's computation may have no value, the positions from
`length - remaining` on have a value at all exactly where each of them has one. -/
theorem collectFrom_isSome {length : Nat} {β : Fin length → Type}
    (each : (position : Fin length) → Option (β position)) :
    (remaining : Nat) → (collected : Array ((position : Fin length) × β position)) →
    (within : remaining ≤ length) → (size : collected.size = length - remaining) →
    (inOrder : ∀ (index : Nat) (below : index < collected.size),
      (collected[index]'below).1.val = index) →
    ((collectFrom each collected remaining within size inOrder).isSome = true ↔
      ∀ position : Fin length, length - remaining ≤ position.val → (each position).isSome = true)
  | 0, collected, within, size, inOrder => by
    simp only [collectFrom]
    exact ⟨fun _ position later => absurd position.isLt (by omega), fun _ => rfl⟩
  | remaining + 1, collected, within, size, inOrder => by
    simp only [collectFrom]
    cases found : each ⟨length - (remaining + 1), by omega⟩ with
    | none =>
      refine ⟨fun isSome => by simp at isSome, fun all => ?_⟩
      have first := all ⟨length - (remaining + 1), by omega⟩ (Nat.le_refl _)
      simp [found] at first
    | some value =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [collectFrom_isSome each remaining]
      refine ⟨fun later position atLeast => ?_, fun all position atLeast => all position (by omega)⟩
      by_cases first : position.val = length - (remaining + 1)
      · rw [show position = ⟨length - (remaining + 1), by omega⟩ from Fin.ext first, found]
        rfl
      · exact later position (by omega)

/-- Where each position's computation may have no value, the whole has one exactly where each
position has one. -/
theorem collect_isSome {length : Nat} {β : Fin length → Type}
    (each : (position : Fin length) → Option (β position)) :
    (collect length each).isSome = true ↔ ∀ position, (each position).isSome = true := by
  unfold collect
  rw [collectFrom_isSome]
  exact ⟨fun all position => all position (by omega), fun all position _ => all position⟩

/-- A value of a variant has a value at all exactly where its case is one of the variant's and
its payload reads at that case. -/
theorem decodeAny_isSome (carrier : Carriers) {payload : Val carrier} :
    (cases : List GroundTy) → (position : Nat) →
    ((decodeAny carrier cases position payload).isSome = true ↔
      ∃ type, cases[position]? = some type ∧ (decode carrier type payload).isSome = true)
  | [], _ => ⟨fun reads => absurd reads Bool.false_ne_true, fun ⟨_, found, _⟩ => by simp at found⟩
  | type :: _, 0 => by
    change ((decode carrier type payload).map Sum.inl).isSome = true ↔ _
    simp
  | _ :: rest, position + 1 => by
    change ((decodeAny carrier rest position payload).map Sum.inr).isSome = true ↔ _
    rw [Option.isSome_map, decodeAny_isSome carrier rest position]
    simp

/-- A value reads at the boolean type exactly where it is a boolean. -/
theorem reads_bool {value : Val I.carrier} : Reads I .bool value ↔ ∃ bit, value = .bool bit := by
  cases value with
  | bool bit => exact ⟨fun _ => ⟨bit, rfl⟩, fun _ => rfl⟩
  | _ => exact ⟨fun reads => absurd reads Bool.false_ne_true, fun ⟨_, same⟩ => (nomatch same)⟩

/-- A value reads at the natural type exactly where it is a natural. -/
theorem reads_nat {value : Val I.carrier} :
    Reads I .nat value ↔ ∃ number, value = .nat number := by
  cases value with
  | nat number => exact ⟨fun _ => ⟨number, rfl⟩, fun _ => rfl⟩
  | _ => exact ⟨fun reads => absurd reads Bool.false_ne_true, fun ⟨_, same⟩ => (nomatch same)⟩

/-- A value reads at a bounded type exactly where it is a natural below the bound. -/
theorem reads_bounded {bound : Nat} {value : Val I.carrier} :
    Reads I (.bounded bound) value ↔ ∃ number, value = .nat number ∧ number < bound := by
  cases value with
  | nat number =>
    change (if below : number < bound then some (⟨number, below⟩ : Fin bound) else none).isSome
      = true ↔ _
    by_cases below : number < bound <;> simp [below]
  | _ => exact ⟨fun reads => absurd reads Bool.false_ne_true, fun ⟨_, same, _⟩ => (nomatch same)⟩

/-- A value reads at the type of bytes exactly where it is bytes. -/
theorem reads_bytes {value : Val I.carrier} :
    Reads I .bytes value ↔ ∃ bytes, value = .bytes bytes := by
  cases value with
  | bytes bytes => exact ⟨fun _ => ⟨bytes, rfl⟩, fun _ => rfl⟩
  | _ => exact ⟨fun reads => absurd reads Bool.false_ne_true, fun ⟨_, same⟩ => (nomatch same)⟩

/-- A value reads at a tuple type exactly where it is a tuple whose items read at the types. -/
theorem reads_tuple {types : List GroundTy} {value : Val I.carrier} :
    Reads I (.tuple types) value ↔ ∃ items, value = .tuple items ∧ ReadsAll I types items := by
  cases value with
  | tuple items =>
    exact ⟨fun reads => ⟨items, rfl, reads⟩, fun ⟨_, same, reads⟩ => by cases same; exact reads⟩
  | _ => exact ⟨fun reads => absurd reads Bool.false_ne_true, fun ⟨_, same, _⟩ => (nomatch same)⟩

/-- A value reads at a variant type exactly where it is a payload injected at a case of the
variant and the payload reads at that case. -/
theorem reads_variant {cases : List GroundTy} {value : Val I.carrier} :
    Reads I (.variant cases) value ↔
      ∃ position payload type, value = .inject position payload ∧
        cases[position]? = some type ∧ Reads I type payload := by
  cases value with
  | inject position payload =>
    change (decodeAny I.carrier cases position payload).isSome = true ↔ _
    rw [decodeAny_isSome]
    refine ⟨fun ⟨type, found, reads⟩ => ⟨position, payload, type, rfl, found, reads⟩, ?_⟩
    rintro ⟨_, _, type, same, found, reads⟩
    cases same
    exact ⟨type, found, reads⟩
  | _ =>
    exact ⟨fun reads => absurd reads Bool.false_ne_true, fun ⟨_, _, _, same, _⟩ => (nomatch same)⟩

/-- A value reads at a sequence type exactly where it is a sequence of the length whose item at
each position reads at the type of that position. -/
theorem reads_sequence {length : Nat} {item : Fin length → GroundTy} {value : Val I.carrier} :
    Reads I (.sequence length item) value ↔
      ∃ items : Array (Val I.carrier), value = .sequence items ∧ ∃ size : items.size = length,
        ∀ position : Fin length, Reads I (item position)
          (items[position.val]'(Nat.lt_of_lt_of_eq position.isLt size.symm)) := by
  cases value with
  | sequence items =>
    change (if size : items.size = length then
        collect length fun position => decode I.carrier (item position)
          (items[position.val]'(Nat.lt_of_lt_of_eq position.isLt size.symm))
      else none).isSome = true ↔ _
    by_cases size : items.size = length
    · rw [dite_eq_left size, collect_isSome]
      refine ⟨fun reads => ⟨items, rfl, size, reads⟩, ?_⟩
      rintro ⟨_, same, _, reads⟩
      cases same
      exact reads
    · rw [dite_eq_right size]
      refine ⟨fun reads => absurd reads Bool.false_ne_true, ?_⟩
      rintro ⟨_, same, other, _⟩
      cases same
      exact absurd other size
  | _ => exact ⟨fun reads => absurd reads Bool.false_ne_true, fun ⟨_, same, _⟩ => (nomatch same)⟩

/-- A value reads at a handle type exactly where it is a handle of that kind at those naturals
and types, whatever its name. -/
theorem reads_handle {kind : Key} {naturals : List Nat} {types : List GroundTy}
    {value : Val I.carrier} :
    Reads I (.handle kind naturals types) value ↔
      ∃ name, value = .handle kind naturals types name := by
  cases value with
  | handle found sizes held name =>
    change (if found = kind ∧ sizes = naturals ∧ GroundTy.sameAll held types = true then
      some (⟨name⟩ : Handle kind naturals types) else none).isSome = true ↔ _
    constructor
    · intro reads
      by_cases same : found = kind ∧ sizes = naturals ∧ GroundTy.sameAll held types = true
      · obtain ⟨rfl, rfl, types⟩ := same
        exact ⟨name, by rw [GroundTy.eq_of_sameAll _ _ types]⟩
      · rw [ite_eq_right same] at reads
        exact absurd reads Bool.false_ne_true
    · rintro ⟨_, same⟩
      cases same
      rw [ite_eq_left ⟨rfl, rfl, GroundTy.sameAll_self _⟩]
      rfl
  | _ => exact ⟨fun reads => absurd reads Bool.false_ne_true, fun ⟨_, same⟩ => (nomatch same)⟩

/-- Values read at types exactly where they are as many and each reads at its type. -/
theorem readsAll_iff_forall₂ {types : List GroundTy} {values : List (Val I.carrier)} :
    ReadsAll I types values ↔ List.Forall₂ (Reads I) types values := by
  induction types generalizing values with
  | nil =>
    cases values with
    | nil => exact ⟨fun _ => .nil, fun _ => readsAll_nil I⟩
    | cons => simp [ReadsAll, decodeAll]
  | cons type types others =>
    cases values with
    | nil => simp [ReadsAll, decodeAll]
    | cons value values => rw [readsAll_cons, others, List.forall₂_cons]

/-- Values that read at types, then values that read at other types, read at the types and
then the others. -/
theorem readsAll_append {types others : List GroundTy} {values more : List (Val I.carrier)}
    (first : ReadsAll I types values) (second : ReadsAll I others more) :
    ReadsAll I (types ++ others) (values ++ more) :=
  (readsAll_iff_forall₂ I).mpr
    (List.rel_append ((readsAll_iff_forall₂ I).mp first) ((readsAll_iff_forall₂ I).mp second))

/-- Values that read at types, in the reverse order, read at the types in the reverse order. -/
theorem ReadsAll.reverse {types : List GroundTy} {values : List (Val I.carrier)}
    (reads : ReadsAll I types values) : ReadsAll I types.reverse values.reverse :=
  (readsAll_iff_forall₂ I).mpr (List.forall₂_reverse_iff.mpr ((readsAll_iff_forall₂ I).mp reads))

end

end Demonstrandum
