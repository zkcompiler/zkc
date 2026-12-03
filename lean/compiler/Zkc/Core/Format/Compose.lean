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
(`Format.compose_writesUnits`), and it writes every value that crosses where each leaf that
the type reads writes every value of its domain (`Format.compose_writes`): what a line that
only writes under a layout needs of it.
-/

namespace Zkc.Core

/-- The bound below which a `nat` and the length of a collection with no size cross. -/
def Format.naturalBound : Nat := 2 ^ 64

/-- The number of types of a list of types. -/
def Tys.length {K : Type} : Tys K → Nat
  | .nil => 0
  | .cons _ rest => 1 + rest.length

mutual
  /-- **The leaf types that the composition of a type reads**: `fin 2` for a Boolean,
  `fin (2^64)` for a `nat` and for the length of a collection with no size, `fin bound` for an
  index, `fin k` for the tag of a variant of `k` alternatives, and each nominal type. -/
  def Ty.leafTypes {K : Type} : Ty K → List (Ty K)
    | .bool => [.fin 2]
    | .nat => [.fin Format.naturalBound]
    | .fin bound => [.fin bound]
    | .seq item (some _) => item.leafTypes
    | .seq item none => .fin Format.naturalBound :: item.leafTypes
    | .tuple items => items.leafTypes
    | .record _ _ fields => fields.leafTypes
    | .variant _ alternatives => .fin alternatives.length :: alternatives.leafTypes
    | .nominal key => [.nominal key]
  def Tys.leafTypes {K : Type} : Tys K → List (Ty K)
    | .nil => []
    | .cons head rest => head.leafTypes ++ rest.leafTypes
end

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

/-- **A property of the leaves that a list of leaf types names**: of the natural's format at
each bound `fin bound` of the list, and of the format of each nominal type of the list. -/
def Format.Leaves.On (leaves : Format.Leaves E U C)
    (natural : Nat → Format E U Nat → Prop)
    (nominal : ∀ key, Format E U (C.Carrier key) → Prop) (types : List (Ty V.TypeKey)) : Prop :=
  (∀ bound, .fin bound ∈ types → natural bound (leaves.natural bound)) ∧
    ∀ key, .nominal key ∈ types → nominal key (leaves.nominal key)

theorem Format.Leaves.On.mono {natural : Nat → Format E U Nat → Prop}
    {nominal : ∀ key, Format E U (C.Carrier key) → Prop} {types fewer : List (Ty V.TypeKey)}
    (h : leaves.On natural nominal types) (inside : ∀ τ, τ ∈ fewer → τ ∈ types) :
    leaves.On natural nominal fewer :=
  ⟨fun bound at_ => h.1 bound (inside _ at_), fun key at_ => h.2 key (inside _ at_)⟩

/-- A property of every leaf is a property of the leaves that any list names. -/
theorem Format.Leaves.On.of_all {natural : Nat → Format E U Nat → Prop}
    {nominal : ∀ key, Format E U (C.Carrier key) → Prop}
    (naturals : ∀ bound, natural bound (leaves.natural bound))
    (nominals : ∀ key, nominal key (leaves.nominal key)) (types : List (Ty V.TypeKey)) :
    leaves.On natural nominal types :=
  ⟨fun bound _ => naturals bound, fun key _ => nominals key⟩

/-! ## Reads back -/

/-- Each leaf reads back what it writes: the natural at a bound every number below it, a
nominal type's every valid value. -/
abbrev Format.Leaves.ReadBack (leaves : Format.Leaves E U C) (types : List (Ty V.TypeKey)) :
    Prop :=
  leaves.On (fun bound f => f.ReadsBack (· < bound)) (fun key f => f.ReadsBack (C.valid key))
    types

mutual
  /-- **The composition reads back what it writes**, where every leaf that the type reads
  does: for every value that crosses. -/
  theorem Format.compose_readsBack : (τ : Ty V.TypeKey) → leaves.ReadBack τ.leafTypes →
      (Format.compose C leaves unfit refuse τ).ReadsBack (Ty.Crosses C τ)
    | .bool, h => Format.bool_readsBack (Format.bounded_readsBack (h.1 2 List.mem_cons_self))
    | .nat, h => Format.bounded_readsBack (h.1 Format.naturalBound List.mem_cons_self)
    | .fin bound, h => Format.bounded_readsBack (h.1 bound List.mem_cons_self)
    | .seq item (some _), h => Format.many_readsBack (Format.compose_readsBack item h)
    | .seq item none, h =>
        Format.counted_readsBack
          (Format.bounded_readsBack (h.1 Format.naturalBound List.mem_cons_self))
          (Format.compose_readsBack item (h.mono fun _ at_ => List.mem_cons_of_mem _ at_))
    | .tuple items, h => Format.composeAll_readsBack items h
    | .record _ _ fields, h => Format.composeAll_readsBack fields h
    | .variant _ alternatives, h => by
        intro choice crosses
        obtain ⟨tag, payload, wrote, below, reads⟩ :=
          Format.writeChoice_readsBack alternatives
            (h.mono fun _ at_ => List.mem_cons_of_mem _ at_) choice crosses
        obtain ⟨first, wroteTag, readsTag⟩ :=
          Format.bounded_readsBack (unfit := unfit) (refuse := refuse)
            (h.1 alternatives.length List.mem_cons_self) tag below
        refine ⟨first ++ payload, ?_, fun rest => ?_⟩
        · simp only [Format.compose, wrote, Format.Leaves.below, wroteTag]
        · simp only [Format.compose, Format.Leaves.below, List.append_assoc,
            readsTag (payload ++ rest), reads rest]
    | .nominal key, h => h.2 key List.mem_cons_self

  theorem Format.composeAll_readsBack : (τs : Tys V.TypeKey) → leaves.ReadBack τs.leafTypes →
      (Format.composeAll C leaves unfit refuse τs).ReadsBack (Tys.Crosses C τs)
    | .nil, _ => Format.unit_readsBack
    | .cons head rest, h => fun p crosses =>
        Format.pair_readsBack
          (Format.compose_readsBack head (h.mono fun _ at_ => List.mem_append_left _ at_))
          (Format.composeAll_readsBack rest (h.mono fun _ at_ => List.mem_append_right _ at_))
          p crosses

  theorem Format.writeChoice_readsBack : (alternatives : Tys V.TypeKey) →
      leaves.ReadBack alternatives.leafTypes →
      (choice : alternatives.Choice C) → Tys.CrossesChoice C alternatives choice →
      ∃ tag payload, Format.writeChoice C leaves unfit refuse alternatives choice =
          .ok (tag, payload) ∧ tag < alternatives.length ∧
        ∀ rest, Format.readChoice C leaves unfit refuse alternatives tag (payload ++ rest) =
          .ok (choice, rest)
    | .nil, _, choice, _ => nomatch choice
    | .cons head _, h, .inl v, crosses => by
        obtain ⟨units, wrote, reads⟩ :=
          Format.compose_readsBack head (h.mono fun _ at_ => List.mem_append_left _ at_) v
            crosses
        refine ⟨0, units, by simp only [Format.writeChoice, wrote], ?_, fun rest => ?_⟩
        · simp only [Tys.length]; omega
        · simp only [Format.readChoice, reads rest]
    | .cons _ others, h, .inr v, crosses => by
        obtain ⟨tag, payload, wrote, below, reads⟩ :=
          Format.writeChoice_readsBack others (h.mono fun _ at_ => List.mem_append_right _ at_)
            v crosses
        refine ⟨tag + 1, payload, by simp only [Format.writeChoice, wrote], ?_, fun rest => ?_⟩
        · simp only [Tys.length]; omega
        · simp only [Format.readChoice, reads rest]
end

/-! ## Only what was written -/

/-- Each leaf reads only what it writes: the natural at a bound on a domain of its own
(`natural bound`), a nominal type's on its valid values. -/
abbrev Format.Leaves.ReadOnlyWritten (leaves : Format.Leaves E U C)
    (natural : Nat → Nat → Prop) (types : List (Ty V.TypeKey)) : Prop :=
  leaves.On (fun bound f => f.OnlyWritten (natural bound))
    (fun key f => f.OnlyWritten (C.valid key)) types

section
variable {natural : Nat → Nat → Prop}

mutual
  /-- **The composition reads only what it writes**, where every leaf that the type reads
  does: a value that it reads crosses, and the units taken are what it writes for the value. -/
  theorem Format.compose_onlyWritten : (τ : Ty V.TypeKey) →
      leaves.ReadOnlyWritten natural τ.leafTypes →
      (Format.compose C leaves unfit refuse τ).OnlyWritten (Ty.Crosses C τ)
    | .bool, h => Format.bool_onlyWritten (Format.bounded_onlyWritten (h.1 2 List.mem_cons_self))
    | .nat, h => Format.bounded_onlyWritten (h.1 Format.naturalBound List.mem_cons_self)
    | .fin bound, h => Format.bounded_onlyWritten (h.1 bound List.mem_cons_self)
    | .seq item (some _), h => Format.many_onlyWritten (Format.compose_onlyWritten item h)
    | .seq item none, h =>
        Format.counted_onlyWritten
          (Format.bounded_onlyWritten (h.1 Format.naturalBound List.mem_cons_self))
          (Format.compose_onlyWritten item (h.mono fun _ at_ => List.mem_cons_of_mem _ at_))
    | .tuple items, h => Format.composeAll_onlyWritten items h
    | .record _ _ fields, h => Format.composeAll_onlyWritten fields h
    | .variant _ alternatives, h => by
        intro units choice rest got
        simp only [Format.compose] at got
        cases given : (leaves.below unfit refuse alternatives.length).read units with
        | error e => rw [given] at got; cases got
        | ok p =>
            obtain ⟨tag, mid⟩ := p
            rw [given] at got
            dsimp only at got
            obtain ⟨_, first, wroteTag, same⟩ :=
              Format.bounded_onlyWritten (h.1 alternatives.length List.mem_cons_self) units tag
                mid given
            obtain ⟨crosses, payload, wrote, sameRest⟩ :=
              Format.readChoice_onlyWritten alternatives
                (h.mono fun _ at_ => List.mem_cons_of_mem _ at_) tag mid choice rest got
            refine ⟨crosses, first ++ payload, ?_, by rw [same, sameRest, List.append_assoc]⟩
            simp only [Format.compose, wrote, Format.Leaves.below, wroteTag]
    | .nominal key, h => h.2 key List.mem_cons_self

  theorem Format.composeAll_onlyWritten : (τs : Tys V.TypeKey) →
      leaves.ReadOnlyWritten natural τs.leafTypes →
      (Format.composeAll C leaves unfit refuse τs).OnlyWritten (Tys.Crosses C τs)
    | .nil, _ => Format.unit_onlyWritten
    | .cons head rest, h => fun units p after got =>
        Format.pair_onlyWritten
          (Format.compose_onlyWritten head (h.mono fun _ at_ => List.mem_append_left _ at_))
          (Format.composeAll_onlyWritten rest
            (h.mono fun _ at_ => List.mem_append_right _ at_)) units p after got

  theorem Format.readChoice_onlyWritten : (alternatives : Tys V.TypeKey) →
      leaves.ReadOnlyWritten natural alternatives.leafTypes → (tag : Nat) →
      (units : List U) → (choice : alternatives.Choice C) → (rest : List U) →
      Format.readChoice C leaves unfit refuse alternatives tag units = .ok (choice, rest) →
      Tys.CrossesChoice C alternatives choice ∧
        ∃ payload, Format.writeChoice C leaves unfit refuse alternatives choice =
          .ok (tag, payload) ∧ units = payload ++ rest
    | .nil, _, _, _, _, _, got => by cases got
    | .cons head _, h, 0, units, choice, rest, got => by
        simp only [Format.readChoice] at got
        cases given : (Format.compose C leaves unfit refuse head).read units with
        | error e => rw [given] at got; cases got
        | ok p =>
            obtain ⟨v, after⟩ := p
            rw [given] at got
            cases got
            obtain ⟨crosses, written, wrote, same⟩ :=
              Format.compose_onlyWritten head (h.mono fun _ at_ => List.mem_append_left _ at_)
                units v rest given
            exact ⟨crosses, written, by simp only [Format.writeChoice, wrote], same⟩
    | .cons _ others, h, tag + 1, units, choice, rest, got => by
        simp only [Format.readChoice] at got
        cases given : Format.readChoice C leaves unfit refuse others tag units with
        | error e => rw [given] at got; cases got
        | ok p =>
            obtain ⟨v, after⟩ := p
            rw [given] at got
            cases got
            obtain ⟨crosses, payload, wrote, same⟩ :=
              Format.readChoice_onlyWritten others
                (h.mono fun _ at_ => List.mem_append_right _ at_) tag units v rest given
            exact ⟨crosses, payload, by simp only [Format.writeChoice, wrote], same⟩
end

end

/-! ## The units that are written -/

/-- Each leaf writes units that meet a condition. -/
abbrev Format.Leaves.WriteUnits (leaves : Format.Leaves E U C) (unitOk : U → Prop)
    (types : List (Ty V.TypeKey)) : Prop :=
  leaves.On (fun bound f => f.WritesUnits unitOk (· < bound))
    (fun key f => f.WritesUnits unitOk (C.valid key)) types

section
variable {unitOk : U → Prop}

mutual
  /-- **Every unit that the composition writes for a value that crosses meets a condition that
  every unit of a leaf that the type reads meets.** -/
  theorem Format.compose_writesUnits : (τ : Ty V.TypeKey) →
      leaves.WriteUnits unitOk τ.leafTypes →
      (Format.compose C leaves unfit refuse τ).WritesUnits unitOk (Ty.Crosses C τ)
    | .bool, h => Format.bool_writesUnits (Format.bounded_writesUnits (h.1 2 List.mem_cons_self))
    | .nat, h => Format.bounded_writesUnits (h.1 Format.naturalBound List.mem_cons_self)
    | .fin bound, h => Format.bounded_writesUnits (h.1 bound List.mem_cons_self)
    | .seq item (some _), h => Format.many_writesUnits (Format.compose_writesUnits item h)
    | .seq item none, h =>
        Format.counted_writesUnits
          (Format.bounded_writesUnits (h.1 Format.naturalBound List.mem_cons_self))
          (Format.compose_writesUnits item (h.mono fun _ at_ => List.mem_cons_of_mem _ at_))
    | .tuple items, h => Format.composeAll_writesUnits items h
    | .record _ _ fields, h => Format.composeAll_writesUnits fields h
    | .variant _ alternatives, h => by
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
                  Format.writeChoice_writesUnits alternatives
                    (h.mono fun _ at_ => List.mem_cons_of_mem _ at_) choice tag payload crosses
                    wroteChoice
                intro u inside
                rcases List.mem_append.mp inside with inFirst | inRest
                · exact Format.bounded_writesUnits (h.1 alternatives.length List.mem_cons_self)
                    tag first below wroteTag u inFirst
                · exact inPayload u inRest
    | .nominal key, h => h.2 key List.mem_cons_self

  theorem Format.composeAll_writesUnits : (τs : Tys V.TypeKey) →
      leaves.WriteUnits unitOk τs.leafTypes →
      (Format.composeAll C leaves unfit refuse τs).WritesUnits unitOk (Tys.Crosses C τs)
    | .nil, _ => Format.unit_writesUnits
    | .cons head rest, h => fun p units crosses wrote =>
        Format.pair_writesUnits
          (Format.compose_writesUnits head (h.mono fun _ at_ => List.mem_append_left _ at_))
          (Format.composeAll_writesUnits rest
            (h.mono fun _ at_ => List.mem_append_right _ at_)) p units crosses wrote

  theorem Format.writeChoice_writesUnits : (alternatives : Tys V.TypeKey) →
      leaves.WriteUnits unitOk alternatives.leafTypes →
      (choice : alternatives.Choice C) → (tag : Nat) → (payload : List U) →
      Tys.CrossesChoice C alternatives choice →
      Format.writeChoice C leaves unfit refuse alternatives choice = .ok (tag, payload) →
      tag < alternatives.length ∧ ∀ u, u ∈ payload → unitOk u
    | .nil, _, choice, _, _, _, _ => nomatch choice
    | .cons head _, h, .inl v, tag, payload, crosses, wrote => by
        simp only [Format.writeChoice] at wrote
        cases given : (Format.compose C leaves unfit refuse head).write v with
        | error e => rw [given] at wrote; cases wrote
        | ok units =>
            rw [given] at wrote
            cases wrote
            exact ⟨by simp only [Tys.length]; omega,
              Format.compose_writesUnits head (h.mono fun _ at_ => List.mem_append_left _ at_)
                v payload crosses given⟩
    | .cons _ others, h, .inr v, tag, payload, crosses, wrote => by
        simp only [Format.writeChoice] at wrote
        cases given : Format.writeChoice C leaves unfit refuse others v with
        | error e => rw [given] at wrote; cases wrote
        | ok p =>
            obtain ⟨inner, units⟩ := p
            rw [given] at wrote
            cases wrote
            obtain ⟨below, inPayload⟩ :=
              Format.writeChoice_writesUnits others
                (h.mono fun _ at_ => List.mem_append_right _ at_) v inner payload crosses given
            exact ⟨by simp only [Tys.length]; omega, inPayload⟩
end

end

/-! ## What the composition writes -/

/-- Each leaf writes every value of its domain, with units that meet a condition. -/
abbrev Format.Leaves.Write (leaves : Format.Leaves E U C) (unitOk : U → Prop)
    (types : List (Ty V.TypeKey)) : Prop :=
  leaves.On (fun bound f => f.Writes unitOk (· < bound))
    (fun key f => f.Writes unitOk (C.valid key)) types

section
variable {unitOk : U → Prop}

mutual
  /-- **The composition writes every value that crosses, with units that meet a condition**,
  where every leaf that the type reads does. -/
  theorem Format.compose_writes : (τ : Ty V.TypeKey) →
      leaves.Write unitOk τ.leafTypes →
      (Format.compose C leaves unfit refuse τ).Writes unitOk (Ty.Crosses C τ)
    | .bool, h => Format.bool_writes (Format.bounded_writes (h.1 2 List.mem_cons_self))
    | .nat, h => Format.bounded_writes (h.1 Format.naturalBound List.mem_cons_self)
    | .fin bound, h => Format.bounded_writes (h.1 bound List.mem_cons_self)
    | .seq item (some _), h => Format.many_writes (Format.compose_writes item h)
    | .seq item none, h =>
        Format.counted_writes
          (Format.bounded_writes (h.1 Format.naturalBound List.mem_cons_self))
          (Format.compose_writes item (h.mono fun _ at_ => List.mem_cons_of_mem _ at_))
    | .tuple items, h => Format.composeAll_writes items h
    | .record _ _ fields, h => Format.composeAll_writes fields h
    | .variant _ alternatives, h => by
        intro choice crosses
        obtain ⟨tag, payload, wroteChoice, below, okPayload⟩ :=
          Format.writeChoice_writes alternatives
            (h.mono fun _ at_ => List.mem_cons_of_mem _ at_) choice crosses
        obtain ⟨first, wroteTag, okTag⟩ :=
          Format.bounded_writes (unfit := unfit) (refuse := refuse)
            (h.1 alternatives.length List.mem_cons_self) tag below
        have wroteTag' :
            (leaves.below unfit refuse alternatives.length).write tag = Except.ok first :=
          wroteTag
        refine ⟨first ++ payload, ?_, fun u inside => ?_⟩
        · simp only [Format.compose, wroteChoice, wroteTag']
        · rcases List.mem_append.mp inside with inFirst | inRest
          · exact okTag u inFirst
          · exact okPayload u inRest
    | .nominal key, h => h.2 key List.mem_cons_self

  theorem Format.composeAll_writes : (τs : Tys V.TypeKey) →
      leaves.Write unitOk τs.leafTypes →
      (Format.composeAll C leaves unfit refuse τs).Writes unitOk (Tys.Crosses C τs)
    | .nil, _ => Format.unit_writes
    | .cons head rest, h => fun p crosses =>
        Format.pair_writes
          (Format.compose_writes head (h.mono fun _ at_ => List.mem_append_left _ at_))
          (Format.composeAll_writes rest (h.mono fun _ at_ => List.mem_append_right _ at_))
          p crosses

  theorem Format.writeChoice_writes : (alternatives : Tys V.TypeKey) →
      leaves.Write unitOk alternatives.leafTypes →
      (choice : alternatives.Choice C) → Tys.CrossesChoice C alternatives choice →
      ∃ tag payload,
        Format.writeChoice C leaves unfit refuse alternatives choice = .ok (tag, payload) ∧
          tag < alternatives.length ∧ ∀ u, u ∈ payload → unitOk u
    | .nil, _, choice, _ => nomatch choice
    | .cons head _, h, .inl v, crosses => by
        obtain ⟨units, wrote, ok⟩ :=
          Format.compose_writes head
            (h.mono fun _ at_ => List.mem_append_left _ at_) v crosses
        exact ⟨0, units, by simp only [Format.writeChoice, wrote],
          by simp only [Tys.length]; omega, ok⟩
    | .cons _ others, h, .inr v, crosses => by
        obtain ⟨tag, payload, wrote, below, ok⟩ :=
          Format.writeChoice_writes others
            (h.mono fun _ at_ => List.mem_append_right _ at_) v crosses
        exact ⟨tag + 1, payload, by simp only [Format.writeChoice, wrote],
          by simp only [Tys.length]; omega, ok⟩
end

end

/-! ## What the composition refuses with -/

/-- Each leaf refuses with a refusal that meets a condition. -/
abbrev Format.Leaves.Refuse (leaves : Format.Leaves E U C) (ok : E → Prop)
    (types : List (Ty V.TypeKey)) : Prop :=
  leaves.On (fun _ f => f.Refuses ok) (fun _ f => f.Refuses ok) types

section
variable {ok : E → Prop} (okUnfit : ok unfit) (okRefuse : ok refuse)
include okUnfit okRefuse

set_option linter.unusedSectionVars false in
mutual
  /-- **Every refusal of the composition is a refusal of a leaf that the type reads, or one of
  the two that it adds**: a condition that those meet is met by every refusal of its writer
  and its reader. -/
  theorem Format.compose_refuses : (τ : Ty V.TypeKey) → leaves.Refuse ok τ.leafTypes →
      (Format.compose C leaves unfit refuse τ).Refuses ok
    | .bool, h =>
        Format.bool_refuses (Format.bounded_refuses (h.1 2 List.mem_cons_self) okUnfit okRefuse)
          okRefuse
    | .nat, h =>
        Format.bounded_refuses (h.1 Format.naturalBound List.mem_cons_self) okUnfit okRefuse
    | .fin bound, h => Format.bounded_refuses (h.1 bound List.mem_cons_self) okUnfit okRefuse
    | .seq item (some _), h => Format.many_refuses (Format.compose_refuses item h)
    | .seq item none, h =>
        Format.counted_refuses
          (Format.bounded_refuses (h.1 Format.naturalBound List.mem_cons_self) okUnfit okRefuse)
          (Format.compose_refuses item (h.mono fun _ at_ => List.mem_cons_of_mem _ at_))
    | .tuple items, h => Format.composeAll_refuses items h
    | .record _ _ fields, h => Format.composeAll_refuses fields h
    | .variant _ alternatives, h => by
        have tag : (leaves.below unfit refuse alternatives.length).Refuses ok :=
          Format.bounded_refuses (h.1 alternatives.length List.mem_cons_self) okUnfit okRefuse
        have inner : leaves.Refuse ok alternatives.leafTypes :=
          h.mono fun _ at_ => List.mem_cons_of_mem _ at_
        constructor
        · intro choice e failed
          simp only [Format.compose] at failed
          cases wroteChoice : Format.writeChoice C leaves unfit refuse alternatives choice with
          | error e' =>
              rw [wroteChoice] at failed
              cases failed
              exact Format.writeChoice_refuses alternatives inner choice e wroteChoice
          | ok p =>
              obtain ⟨number, payload⟩ := p
              rw [wroteChoice] at failed
              dsimp only at failed
              cases wroteTag : (leaves.below unfit refuse alternatives.length).write number with
              | error e' =>
                  rw [wroteTag] at failed
                  cases failed
                  exact tag.1 number e wroteTag
              | ok first => rw [wroteTag] at failed; cases failed
        · intro units e failed
          simp only [Format.compose] at failed
          cases given : (leaves.below unfit refuse alternatives.length).read units with
          | error e' =>
              rw [given] at failed
              cases failed
              exact tag.2 units e given
          | ok p =>
              obtain ⟨number, mid⟩ := p
              rw [given] at failed
              exact Format.readChoice_refuses alternatives inner number mid e failed
    | .nominal key, h => h.2 key List.mem_cons_self

  theorem Format.composeAll_refuses : (τs : Tys V.TypeKey) → leaves.Refuse ok τs.leafTypes →
      (Format.composeAll C leaves unfit refuse τs).Refuses ok
    | .nil, _ => Format.unit_refuses
    | .cons head rest, h =>
        Format.pair_refuses
          (Format.compose_refuses head (h.mono fun _ at_ => List.mem_append_left _ at_))
          (Format.composeAll_refuses rest (h.mono fun _ at_ => List.mem_append_right _ at_))

  theorem Format.writeChoice_refuses : (alternatives : Tys V.TypeKey) →
      leaves.Refuse ok alternatives.leafTypes →
      (choice : alternatives.Choice C) → (e : E) →
      Format.writeChoice C leaves unfit refuse alternatives choice = .error e → ok e
    | .nil, _, choice, _, _ => nomatch choice
    | .cons head _, h, .inl v, e, failed => by
        simp only [Format.writeChoice] at failed
        cases given : (Format.compose C leaves unfit refuse head).write v with
        | error e' =>
            rw [given] at failed
            cases failed
            exact (Format.compose_refuses head
              (h.mono fun _ at_ => List.mem_append_left _ at_)).1 v e given
        | ok units => rw [given] at failed; cases failed
    | .cons _ others, h, .inr v, e, failed => by
        simp only [Format.writeChoice] at failed
        cases given : Format.writeChoice C leaves unfit refuse others v with
        | error e' =>
            rw [given] at failed
            cases failed
            exact Format.writeChoice_refuses others
              (h.mono fun _ at_ => List.mem_append_right _ at_) v e given
        | ok p => rw [given] at failed; cases failed

  theorem Format.readChoice_refuses : (alternatives : Tys V.TypeKey) →
      leaves.Refuse ok alternatives.leafTypes → (number : Nat) →
      (units : List U) → (e : E) →
      Format.readChoice C leaves unfit refuse alternatives number units = .error e → ok e
    | .nil, _, _, _, _, failed => by cases failed; exact okRefuse
    | .cons head _, h, 0, units, e, failed => by
        simp only [Format.readChoice] at failed
        cases given : (Format.compose C leaves unfit refuse head).read units with
        | error e' =>
            rw [given] at failed
            cases failed
            exact (Format.compose_refuses head
              (h.mono fun _ at_ => List.mem_append_left _ at_)).2 units e given
        | ok p => rw [given] at failed; cases failed
    | .cons _ others, h, number + 1, units, e, failed => by
        simp only [Format.readChoice] at failed
        cases given : Format.readChoice C leaves unfit refuse others number units with
        | error e' =>
            rw [given] at failed
            cases failed
            exact Format.readChoice_refuses others
              (h.mono fun _ at_ => List.mem_append_right _ at_) number units e given
        | ok p => rw [given] at failed; cases failed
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
