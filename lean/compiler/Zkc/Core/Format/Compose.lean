module

public import Zkc.Core.Format.Format

@[expose] public section

/-!
The format of every type, composed over the leaves of a layout.

A layout gives leaves: how a natural below a bound is written and read, for every bound, and
how a value of each nominal type is. `Format.compose` is the format of every other type, by
the cases of the type: a Boolean and an index as naturals below their bound, a `nat` and the
length of a collection with no size as naturals below `2^64`, a collection element by element
(with no unit where it is empty and has a size), a tuple and a record field by field, a
variant by its tag as a natural below the number of its alternatives and then its payload.

The composition keeps each direction of the leaves' law (`Format.compose_readsBack`,
`Format.compose_onlyWritten`) on the values that cross (`Ty.Crosses`): the valid values whose
naturals and lengths are below `2^64`. It keeps a condition on the units too
(`Format.compose_writesUnits`).
-/

namespace Zkc.Core

/-- The bound below which a `nat` and the length of a collection with no size cross. -/
def Format.naturalBound : Nat := 2 ^ 64

/-- The number of types of a list of types. -/
def Tys.length {K : Type} : Tys K → Nat
  | .nil => 0
  | .cons _ rest => 1 + rest.length

mutual
  /-- **A value crosses**: it is valid, and every `nat` in it and the length of every
  collection with no size in it is below `2^64`. -/
  def Ty.Crosses {V : Vocabulary} (C : Carriers V) : (τ : Ty V.TypeKey) → τ.Val C → Prop
    | .bool, _ => True
    | .nat, n => n < Format.naturalBound
    | .fin bound, v => v < bound
    | .seq item (some count), vs => (∀ v, v ∈ vs → item.Crosses C v) ∧ vs.length = count
    | .seq item none, vs =>
        (∀ v, v ∈ vs → item.Crosses C v) ∧ vs.length < Format.naturalBound
    | .tuple items, vs => items.Crosses C vs
    | .record _ _ fields, vs => fields.Crosses C vs
    | .variant _ alternatives, v => alternatives.CrossesChoice C v
    | .nominal key, v => C.valid key v
  def Tys.Crosses {V : Vocabulary} (C : Carriers V) : (τs : Tys V.TypeKey) → τs.Val C → Prop
    | .nil, _ => True
    | .cons head rest, (v, vs) => head.Crosses C v ∧ rest.Crosses C vs
  def Tys.CrossesChoice {V : Vocabulary} (C : Carriers V) :
      (τs : Tys V.TypeKey) → τs.Choice C → Prop
    | .nil, v => nomatch v
    | .cons head _, .inl v => head.Crosses C v
    | .cons _ rest, .inr v => rest.CrossesChoice C v
end

/-- **The leaves of a layout**, over units `U` with refusals `E`: the format of a natural
below a bound, for every bound, and the format of each nominal type. -/
structure Format.Leaves (E U : Type) {V : Vocabulary} (C : Carriers V) where
  natural : Nat → Format E U Nat
  nominal : ∀ key, Format E U (C.Carrier key)

/-- A natural below a bound, by the leaf at the bound: the writer refuses a number that does
not fit with `unfit`, the reader one out of range with `refuse`. -/
def Format.Leaves.below {V : Vocabulary} {E U : Type} {C : Carriers V}
    (leaves : Format.Leaves E U C) (unfit refuse : E) (bound : Nat) : Format E U Nat :=
  Format.bounded (leaves.natural bound) bound unfit refuse

section
variable {V : Vocabulary} {E U : Type} (C : Carriers V) (leaves : Format.Leaves E U C)
  (unfit refuse : E)

mutual
  /-- **The format of a type, composed over the leaves.** -/
  def Format.compose : (τ : Ty V.TypeKey) → Format E U (τ.Val C)
    | .bool => Format.bool (leaves.below unfit refuse 2) refuse
    | .nat => leaves.below unfit refuse Format.naturalBound
    | .fin bound => leaves.below unfit refuse bound
    | .seq item (some count) => Format.many (Format.compose item) count
    | .seq item none =>
        Format.counted (leaves.below unfit refuse Format.naturalBound) (Format.compose item)
    | .tuple items => Format.composeAll items
    | .record _ _ fields => Format.composeAll fields
    | .variant _ alternatives =>
        { write := fun choice =>
            match Format.writeChoice alternatives choice with
            | .error e => .error e
            | .ok (tag, payload) =>
                match (leaves.below unfit refuse alternatives.length).write tag with
                | .error e => .error e
                | .ok first => .ok (first ++ payload)
          read := fun units =>
            match (leaves.below unfit refuse alternatives.length).read units with
            | .error e => .error e
            | .ok (tag, mid) => Format.readChoice alternatives tag mid }
    | .nominal key => leaves.nominal key

  /-- The format of the fields of a tuple or a record, in order. -/
  def Format.composeAll : (τs : Tys V.TypeKey) → Format E U (τs.Val C)
    | .nil => Format.unit
    | .cons head rest => Format.pair (Format.compose head) (Format.composeAll rest)

  /-- The tag of a variant's value, from zero, and the units of its payload. -/
  def Format.writeChoice :
      (alternatives : Tys V.TypeKey) → alternatives.Choice C → Except E (Nat × List U)
    | .nil, v => nomatch v
    | .cons head _, .inl v =>
        match (Format.compose head).write v with
        | .error e => .error e
        | .ok units => .ok (0, units)
    | .cons _ rest, .inr v =>
        match Format.writeChoice rest v with
        | .error e => .error e
        | .ok (tag, units) => .ok (tag + 1, units)

  /-- The payload of the alternative of a tag. -/
  def Format.readChoice :
      (alternatives : Tys V.TypeKey) → Nat → List U → Except E (alternatives.Choice C × List U)
    | .nil, _, _ => .error refuse
    | .cons head _, 0, units =>
        match (Format.compose head).read units with
        | .error e => .error e
        | .ok (v, rest) => .ok (.inl v, rest)
    | .cons _ rest, tag + 1, units =>
        match Format.readChoice rest tag units with
        | .error e => .error e
        | .ok (v, after) => .ok (.inr v, after)
end

variable {C leaves unfit refuse}

/-! ## Reads back -/

section
variable (naturals : ∀ bound, (leaves.natural bound).ReadsBack (· < bound))
  (nominals : ∀ key, (leaves.nominal key).ReadsBack (C.valid key))
include naturals nominals

set_option linter.unusedSectionVars false in
mutual
  /-- **The composition reads back what it writes**, where every leaf does: for every value
  that crosses. -/
  theorem Format.compose_readsBack : (τ : Ty V.TypeKey) →
      (Format.compose C leaves unfit refuse τ).ReadsBack (Ty.Crosses C τ)
    | .bool => Format.bool_readsBack (Format.bounded_readsBack (naturals 2))
    | .nat => Format.bounded_readsBack (naturals Format.naturalBound)
    | .fin bound => Format.bounded_readsBack (naturals bound)
    | .seq item (some _) => Format.many_readsBack (Format.compose_readsBack item)
    | .seq item none =>
        Format.counted_readsBack (Format.bounded_readsBack (naturals Format.naturalBound))
          (Format.compose_readsBack item)
    | .tuple items => Format.composeAll_readsBack items
    | .record _ _ fields => Format.composeAll_readsBack fields
    | .variant _ alternatives => by
        intro choice crosses
        obtain ⟨tag, payload, wrote, below, reads⟩ :=
          Format.writeChoice_readsBack alternatives choice crosses
        obtain ⟨first, wroteTag, readsTag⟩ :=
          Format.bounded_readsBack (unfit := unfit) (refuse := refuse)
            (naturals alternatives.length) tag below
        refine ⟨first ++ payload, ?_, fun rest => ?_⟩
        · simp only [Format.compose, wrote, Format.Leaves.below, wroteTag]
        · simp only [Format.compose, Format.Leaves.below, List.append_assoc,
            readsTag (payload ++ rest), reads rest]
    | .nominal key => nominals key

  theorem Format.composeAll_readsBack : (τs : Tys V.TypeKey) →
      (Format.composeAll C leaves unfit refuse τs).ReadsBack (Tys.Crosses C τs)
    | .nil => Format.unit_readsBack
    | .cons head rest => fun p crosses =>
        Format.pair_readsBack (Format.compose_readsBack head) (Format.composeAll_readsBack rest)
          p crosses

  theorem Format.writeChoice_readsBack : (alternatives : Tys V.TypeKey) →
      (choice : alternatives.Choice C) → Tys.CrossesChoice C alternatives choice →
      ∃ tag payload, Format.writeChoice C leaves unfit refuse alternatives choice =
          .ok (tag, payload) ∧ tag < alternatives.length ∧
        ∀ rest, Format.readChoice C leaves unfit refuse alternatives tag (payload ++ rest) =
          .ok (choice, rest)
    | .nil, choice, _ => nomatch choice
    | .cons head _, .inl v, crosses => by
        obtain ⟨units, wrote, reads⟩ := Format.compose_readsBack head v crosses
        refine ⟨0, units, by simp only [Format.writeChoice, wrote], ?_, fun rest => ?_⟩
        · simp only [Tys.length]; omega
        · simp only [Format.readChoice, reads rest]
    | .cons _ others, .inr v, crosses => by
        obtain ⟨tag, payload, wrote, below, reads⟩ :=
          Format.writeChoice_readsBack others v crosses
        refine ⟨tag + 1, payload, by simp only [Format.writeChoice, wrote], ?_, fun rest => ?_⟩
        · simp only [Tys.length]; omega
        · simp only [Format.readChoice, reads rest]
end

end

/-! ## Only what was written -/

section
variable {natural : Nat → Nat → Prop}
  (naturals : ∀ bound, (leaves.natural bound).OnlyWritten (natural bound))
  (nominals : ∀ key, (leaves.nominal key).OnlyWritten (C.valid key))
include naturals nominals

set_option linter.unusedSectionVars false in
mutual
  /-- **The composition reads only what it writes**, where every leaf does: a value that it
  reads crosses, and the units taken are what it writes for the value. -/
  theorem Format.compose_onlyWritten : (τ : Ty V.TypeKey) →
      (Format.compose C leaves unfit refuse τ).OnlyWritten (Ty.Crosses C τ)
    | .bool => Format.bool_onlyWritten (Format.bounded_onlyWritten (naturals 2))
    | .nat => Format.bounded_onlyWritten (naturals Format.naturalBound)
    | .fin bound => Format.bounded_onlyWritten (naturals bound)
    | .seq item (some _) => Format.many_onlyWritten (Format.compose_onlyWritten item)
    | .seq item none =>
        Format.counted_onlyWritten (Format.bounded_onlyWritten (naturals Format.naturalBound))
          (Format.compose_onlyWritten item)
    | .tuple items => Format.composeAll_onlyWritten items
    | .record _ _ fields => Format.composeAll_onlyWritten fields
    | .variant _ alternatives => by
        intro units choice rest got
        simp only [Format.compose] at got
        cases given : (leaves.below unfit refuse alternatives.length).read units with
        | error e => rw [given] at got; cases got
        | ok p =>
            obtain ⟨tag, mid⟩ := p
            rw [given] at got
            dsimp only at got
            obtain ⟨_, first, wroteTag, same⟩ :=
              Format.bounded_onlyWritten (naturals alternatives.length) units tag mid given
            obtain ⟨crosses, payload, wrote, sameRest⟩ :=
              Format.readChoice_onlyWritten alternatives tag mid choice rest got
            refine ⟨crosses, first ++ payload, ?_, by rw [same, sameRest, List.append_assoc]⟩
            simp only [Format.compose, wrote, Format.Leaves.below, wroteTag]
    | .nominal key => nominals key

  theorem Format.composeAll_onlyWritten : (τs : Tys V.TypeKey) →
      (Format.composeAll C leaves unfit refuse τs).OnlyWritten (Tys.Crosses C τs)
    | .nil => Format.unit_onlyWritten
    | .cons head rest => fun units p after got =>
        Format.pair_onlyWritten (Format.compose_onlyWritten head)
          (Format.composeAll_onlyWritten rest) units p after got

  theorem Format.readChoice_onlyWritten : (alternatives : Tys V.TypeKey) → (tag : Nat) →
      (units : List U) → (choice : alternatives.Choice C) → (rest : List U) →
      Format.readChoice C leaves unfit refuse alternatives tag units = .ok (choice, rest) →
      Tys.CrossesChoice C alternatives choice ∧
        ∃ payload, Format.writeChoice C leaves unfit refuse alternatives choice =
          .ok (tag, payload) ∧ units = payload ++ rest
    | .nil, _, _, _, _, got => by cases got
    | .cons head _, 0, units, choice, rest, got => by
        simp only [Format.readChoice] at got
        cases given : (Format.compose C leaves unfit refuse head).read units with
        | error e => rw [given] at got; cases got
        | ok p =>
            obtain ⟨v, after⟩ := p
            rw [given] at got
            cases got
            obtain ⟨crosses, written, wrote, same⟩ :=
              Format.compose_onlyWritten head units v rest given
            exact ⟨crosses, written, by simp only [Format.writeChoice, wrote], same⟩
    | .cons _ others, tag + 1, units, choice, rest, got => by
        simp only [Format.readChoice] at got
        cases given : Format.readChoice C leaves unfit refuse others tag units with
        | error e => rw [given] at got; cases got
        | ok p =>
            obtain ⟨v, after⟩ := p
            rw [given] at got
            cases got
            obtain ⟨crosses, payload, wrote, same⟩ :=
              Format.readChoice_onlyWritten others tag units v rest given
            exact ⟨crosses, payload, by simp only [Format.writeChoice, wrote], same⟩
end

end

/-! ## The units that are written -/

section
variable {unitOk : U → Prop}
  (naturals : ∀ bound, (leaves.natural bound).WritesUnits unitOk (· < bound))
  (nominals : ∀ key, (leaves.nominal key).WritesUnits unitOk (C.valid key))
include naturals nominals

set_option linter.unusedSectionVars false in
mutual
  /-- **Every unit that the composition writes for a value that crosses meets a condition that
  every unit of a leaf meets.** -/
  theorem Format.compose_writesUnits : (τ : Ty V.TypeKey) →
      (Format.compose C leaves unfit refuse τ).WritesUnits unitOk (Ty.Crosses C τ)
    | .bool => Format.bool_writesUnits (Format.bounded_writesUnits (naturals 2))
    | .nat => Format.bounded_writesUnits (naturals Format.naturalBound)
    | .fin bound => Format.bounded_writesUnits (naturals bound)
    | .seq item (some _) => Format.many_writesUnits (Format.compose_writesUnits item)
    | .seq item none =>
        Format.counted_writesUnits (Format.bounded_writesUnits (naturals Format.naturalBound))
          (Format.compose_writesUnits item)
    | .tuple items => Format.composeAll_writesUnits items
    | .record _ _ fields => Format.composeAll_writesUnits fields
    | .variant _ alternatives => by
        intro choice units crosses wrote
        simp only [Format.compose] at wrote
        cases wroteChoice : Format.writeChoice C leaves unfit refuse alternatives choice with
        | error e => rw [wroteChoice] at wrote; cases wrote
        | ok p =>
            obtain ⟨tag, payload⟩ := p
            rw [wroteChoice] at wrote
            dsimp only at wrote
            cases wroteTag : (leaves.below unfit refuse alternatives.length).write tag with
            | error e => rw [wroteTag] at wrote; cases wrote
            | ok first =>
                rw [wroteTag] at wrote
                cases wrote
                obtain ⟨below, inPayload⟩ :=
                  Format.writeChoice_writesUnits alternatives choice tag payload crosses wroteChoice
                intro u inside
                rcases List.mem_append.mp inside with inFirst | inRest
                · exact Format.bounded_writesUnits (naturals alternatives.length) tag first below
                    wroteTag u inFirst
                · exact inPayload u inRest
    | .nominal key => nominals key

  theorem Format.composeAll_writesUnits : (τs : Tys V.TypeKey) →
      (Format.composeAll C leaves unfit refuse τs).WritesUnits unitOk (Tys.Crosses C τs)
    | .nil => Format.unit_writesUnits
    | .cons head rest => fun p units crosses wrote =>
        Format.pair_writesUnits (Format.compose_writesUnits head)
          (Format.composeAll_writesUnits rest) p units crosses wrote

  theorem Format.writeChoice_writesUnits : (alternatives : Tys V.TypeKey) →
      (choice : alternatives.Choice C) → (tag : Nat) → (payload : List U) →
      Tys.CrossesChoice C alternatives choice →
      Format.writeChoice C leaves unfit refuse alternatives choice = .ok (tag, payload) →
      tag < alternatives.length ∧ ∀ u, u ∈ payload → unitOk u
    | .nil, choice, _, _, _, _ => nomatch choice
    | .cons head _, .inl v, tag, payload, crosses, wrote => by
        simp only [Format.writeChoice] at wrote
        cases given : (Format.compose C leaves unfit refuse head).write v with
        | error e => rw [given] at wrote; cases wrote
        | ok units =>
            rw [given] at wrote
            cases wrote
            exact ⟨by simp only [Tys.length]; omega,
              Format.compose_writesUnits head v payload crosses given⟩
    | .cons _ others, .inr v, tag, payload, crosses, wrote => by
        simp only [Format.writeChoice] at wrote
        cases given : Format.writeChoice C leaves unfit refuse others v with
        | error e => rw [given] at wrote; cases wrote
        | ok p =>
            obtain ⟨inner, units⟩ := p
            rw [given] at wrote
            cases wrote
            obtain ⟨below, inPayload⟩ :=
              Format.writeChoice_writesUnits others v inner payload crosses given
            exact ⟨by simp only [Tys.length]; omega, inPayload⟩
end

end

/-- A value that crosses is valid. -/
theorem Ty.Crosses.valid {V : Vocabulary} (C : Carriers V) :
    ∀ (τ : Ty V.TypeKey) (v : τ.Val C), τ.Crosses C v → τ.Valid C v := by
  intro τ
  induction τ using Ty.rec (motive_2 := fun τs =>
      (∀ vs : τs.Val C, τs.Crosses C vs → τs.Valid C vs) ∧
      (∀ v : τs.Choice C, τs.CrossesChoice C v → τs.ValidChoice C v)) with
  | bool => exact fun _ _ => trivial
  | nat => exact fun _ _ => trivial
  | fin bound => exact fun _ below => below
  | seq item size ih =>
      intro vs crosses
      cases size with
      | none => exact ⟨fun v inside => ih v (crosses.1 v inside), fun _ eq => nomatch eq⟩
      | some count =>
          exact ⟨fun v inside => ih v (crosses.1 v inside),
            fun _ eq => by cases eq; exact crosses.2⟩
  | tuple items ih => exact ih.1
  | record _ _ fields ih => exact ih.1
  | variant _ alternatives ih => exact ih.2
  | nominal key => exact fun _ valid => valid
  | nil => exact ⟨fun _ _ => trivial, fun v => nomatch v⟩
  | cons head rest ihHead ihRest =>
      refine ⟨fun vs crosses => ⟨ihHead vs.1 crosses.1, ihRest.1 vs.2 crosses.2⟩, fun v => ?_⟩
      cases v with
      | inl v => exact ihHead v
      | inr v => exact ihRest.2 v

end

end Zkc.Core
