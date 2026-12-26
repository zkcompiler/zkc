module

public import Demonstrandum.Semantics.Checked.Safe
import Demonstrandum.Semantics.Value

/-!
# Values that read at types, by position

The values in scope of a body read at the types in scope, one by one. Code names a value by
its position, and the check names its type by the same position: so where the types at some
positions are there, the values at those positions are there and read at them.

A value that reads at a type is the typed form that it reads as, written (`encode_of_decode`,
`written_of_reads`): on the values that read, reading and writing are inverse both ways.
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

/-! ## A value that reads is its typed form, written

Reading a value at a type and writing the typed form again gives the value: a handle reads at
the types that are the same as its own, which are its own, and a sequence reads position by
position. So a program that gives values that read at a type is a program of typed values,
written. -/

/-- Where the whole of the positions has a value, each position has its value. -/
theorem collect_eq_some {length : Nat} {β : Fin length → Type}
    {each : (position : Fin length) → Option (β position)}
    {values : (position : Fin length) → β position}
    (collected : collect length each = some values) :
    ∀ position, each position = some (values position) := by
  have all := (collect_isSome each).mp (by rw [collected]; rfl)
  have shape : each = fun position => pure ((each position).get (all position)) :=
    funext fun position => by simp
  have whole := collect_pure (m := Option) fun position => (each position).get (all position)
  rw [← shape, collected] at whole
  intro position
  have same : values position = (each position).get (all position) :=
    congrFun (Option.some.inj whole) position
  rw [same]
  simp

mutual

/-- A value that reads at a type is its typed form, written. -/
theorem encode_of_decode (carrier : Carriers) :
    (type : GroundTy) → (value : Val carrier) → (typed : El carrier type) →
      decode carrier type value = some typed → encode carrier type typed = value
  | .bool, value, typed, read => by
    cases value with
    | bool bit => cases Option.some.inj read; rfl
    | _ => exact nomatch read
  | .nat, value, typed, read => by
    cases value with
    | nat number => cases Option.some.inj read; rfl
    | _ => exact nomatch read
  | .bounded bound, value, typed, read => by
    cases value with
    | nat number =>
      change (if below : number < bound then some (⟨number, below⟩ : Fin bound) else none) =
        some typed at read
      by_cases below : number < bound
      · rw [dite_eq_left below] at read
        cases Option.some.inj read
        rfl
      · rw [dite_eq_right below] at read
        exact nomatch read
    | _ => exact nomatch read
  | .bytes, value, typed, read => by
    cases value with
    | bytes content => cases Option.some.inj read; rfl
    | _ => exact nomatch read
  | .primitive key, value, typed, read => by
    cases value with
    | primitive found inner =>
      change (if same : found = key then some (same ▸ inner) else none) = some typed at read
      by_cases same : found = key
      · subst same
        rw [dite_eq_left rfl] at read
        cases Option.some.inj read
        rfl
      · rw [dite_eq_right same] at read
        exact nomatch read
    | _ => exact nomatch read
  | .sequence length item, value, typed, read => by
    cases value with
    | sequence items =>
      change (if size : items.size = length then
          collect length fun position => decode carrier (item position)
            (items[position.val]'(Nat.lt_of_lt_of_eq position.isLt size.symm))
        else none) = some typed at read
      by_cases size : items.size = length
      · rw [dite_eq_left size] at read
        have each := collect_eq_some read
        change Val.sequence (Array.ofFn fun position =>
          encode carrier (item position) (typed position)) = Val.sequence items
        congr 1
        apply Array.ext
        · simp [size]
        · intro index first second
          rw [Array.getElem_ofFn]
          exact encode_of_decode carrier (item ⟨index, by simpa using first⟩) _ _
            (each ⟨index, by simpa using first⟩)
      · rw [dite_eq_right size] at read
        exact nomatch read
    | _ => exact nomatch read
  | .tuple types, value, typed, read => by
    cases value with
    | tuple items =>
      change Val.tuple (encodeAll carrier types typed) = Val.tuple items
      exact congrArg Val.tuple (encodeAll_of_decodeAll carrier types items typed read)
    | _ => exact nomatch read
  | .variant cases, value, typed, read => by
    cases value with
    | inject position payload =>
      change Val.inject (encodeAny carrier cases typed).1 (encodeAny carrier cases typed).2 =
        Val.inject position payload
      rw [encodeAny_of_decodeAny carrier cases position payload typed read]
    | _ => exact nomatch read
  | .handle kind naturals types, value, typed, read => by
    cases value with
    | handle found sizes held name =>
      change (if found = kind ∧ sizes = naturals ∧ GroundTy.sameAll held types = true then
        some (⟨name⟩ : Handle kind naturals types) else none) = some typed at read
      by_cases same : found = kind ∧ sizes = naturals ∧ GroundTy.sameAll held types = true
      · rw [ite_eq_left same] at read
        obtain ⟨rfl, rfl, types⟩ := same
        cases Option.some.inj read
        change Val.handle found sizes _ name = Val.handle found sizes held name
        rw [GroundTy.eq_of_sameAll _ _ types]
      · rw [ite_eq_right same] at read
        exact nomatch read
    | _ => exact nomatch read
termination_by structural type => type

/-- Values that read at the types of a tuple are their typed forms, written. -/
theorem encodeAll_of_decodeAll (carrier : Carriers) :
    (types : List GroundTy) → (values : List (Val carrier)) → (typed : ElAll carrier types) →
      decodeAll carrier types values = some typed → encodeAll carrier types typed = values
  | [], [], _, _ => rfl
  | [], _ :: _, _, read => nomatch read
  | _ :: _, [], _, read => nomatch read
  | type :: rest, item :: items, (first, others), read => by
    change (match decode carrier type item, decodeAll carrier rest items with
      | some first, some others => some (first, others)
      | _, _ => none) = some (first, others) at read
    cases one : decode carrier type item with
    | none => rw [one] at read; exact nomatch read
    | some head =>
      cases more : decodeAll carrier rest items with
      | none => rw [one, more] at read; exact nomatch read
      | some tail =>
        rw [one, more] at read
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj read)
        change encode carrier type head :: encodeAll carrier rest tail = item :: items
        rw [encode_of_decode carrier type item head one,
          encodeAll_of_decodeAll carrier rest items tail more]
termination_by structural types => types

/-- A payload that reads at a case of a variant is its typed form, written, at that case. -/
theorem encodeAny_of_decodeAny (carrier : Carriers) :
    (types : List GroundTy) → (position : Nat) → (payload : Val carrier) →
      (typed : ElAny carrier types) → decodeAny carrier types position payload = some typed →
      encodeAny carrier types typed = (position, payload)
  | [], _, _, typed, _ => nomatch typed
  | type :: _, 0, payload, typed, read => by
    change (decode carrier type payload).map Sum.inl = some typed at read
    cases one : decode carrier type payload with
    | none => rw [one] at read; exact nomatch read
    | some head =>
      rw [one] at read
      cases Option.some.inj read
      change (0, encode carrier type head) = (0, payload)
      rw [encode_of_decode carrier type payload head one]
  | _ :: rest, position + 1, payload, typed, read => by
    change (decodeAny carrier rest position payload).map Sum.inr = some typed at read
    cases more : decodeAny carrier rest position payload with
    | none => rw [more] at read; exact nomatch read
    | some tail =>
      rw [more] at read
      cases Option.some.inj read
      change ((encodeAny carrier rest tail).1 + 1, (encodeAny carrier rest tail).2) =
        (position + 1, payload)
      rw [encodeAny_of_decodeAny carrier rest position payload tail more]
termination_by structural types => types

end

/-- A value that reads at a type has a typed form, and is that form written. -/
theorem written_of_reads (type : GroundTy) (value : Val I.carrier) (reads : Reads I type value) :
    ∃ typed, decode I.carrier type value = some typed ∧ encode I.carrier type typed = value := by
  obtain ⟨typed, read⟩ := Option.isSome_iff_exists.mp reads
  exact ⟨typed, read, encode_of_decode I.carrier type value typed read⟩

end

end Demonstrandum
