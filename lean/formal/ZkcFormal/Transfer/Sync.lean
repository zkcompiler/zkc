module

public import ZkcFormal.Transfer.BadEvent

@[expose] public section

/-!
The calls that runs against one table arrive at.

- A step grows the view by appending and never lowers the count of private coins; a step that
  asks a key grows one of them strictly (`stepOn_grows`).
- So no two calls of one run ask one key (`Arrives.key_ne`), and the calls before an arrival at
  a key do not read that key's cell: the arrival stands under any change of the cell
  (`Arrives.update`).
- Two runs of one process from feeds of one view and one count, with any messages, that arrive
  at one key arrive at one call with one view and one count (`Arrives.sync`).
-/


namespace ZkcFormal.Transfer
open Zkc.Core OracleComp OracleSpec ZkcFormal.Written ZkcFormal.ProbabilisticProcess
open scoped ENNReal

variable {V : Vocabulary} {M : Model V} {Ins : Type} {Code : Type} [Fintype Code] [Nonempty Code]
  {dec : Decoding M Code} {draws : LawDraws M} {T : KeyedTable M Ins dec} {codes : LawCodes draws}

/-! ## The key of a step -/

omit [Fintype Code] [Nonempty Code] in
/-- The key of a step reads the view and the count of the feed, not its messages. -/
theorem keyOf_congr (ins : Ins) (op : ROp M) {s s' : Feed M Code} (view : s.view = s'.view)
    (privates : s.privates = s'.privates) :
    keyOf (draws := draws) T ins op s = keyOf T ins op s' := by
  obtain ⟨m, v, p⟩ := s
  obtain ⟨m', v', p'⟩ := s'
  dsimp only at view privates
  subst view privates
  rcases op with ⟨⟩ | ⟨⟩ | ⟨⟨law⟩ | ⟨⟩, _ | ⟨⟩, at_, operands, payload, τ⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ <;> rfl

omit [Fintype Code] [Nonempty Code] in
/-- A key of the table is the table's key at the view. -/
theorem keyOf_inl {ins : Ins} {op : ROp M} {t : Feed M Code} {tk : T.Key}
    (keyed : keyOf (draws := draws) T ins op t = some (.inl tk)) :
    ∃ site, tk = T.key ins t.view site := by
  rcases op with ⟨⟩ | ⟨⟩ | ⟨⟨law⟩ | ⟨⟩, _ | ⟨⟩, at_, operands, payload, τ⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
    try (simp [keyOf] at keyed; done)
  · cases has : draws law operands payload τ with
    | none => rw [keyOf_private_none has] at keyed; cases keyed
    | some draw => rw [keyOf_private_some has] at keyed; cases keyed
  · simp only [keyOf] at keyed
    split at keyed
    · cases keyed
    · cases keyed; exact ⟨_, rfl⟩

omit [Fintype Code] [Nonempty Code] in
/-- A key of a private coin holds the statement, the view and the count. -/
theorem keyOf_inr {ins : Ins} {op : ROp M} {t : Feed M Code} {pk : PKey Ins Code draws}
    (keyed : keyOf T ins op t = some (.inr pk)) :
    pk.ins = ins ∧ pk.view = t.view ∧ pk.index = t.privates := by
  rcases op with ⟨⟩ | ⟨⟩ | ⟨⟨law⟩ | ⟨⟩, _ | ⟨⟩, at_, operands, payload, τ⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
    try (simp [keyOf] at keyed; done)
  · cases has : draws law operands payload τ with
    | none => rw [keyOf_private_none has] at keyed; cases keyed
    | some draw => rw [keyOf_private_some has] at keyed; cases keyed; exact ⟨rfl, rfl, rfl⟩

/-! ## One step -/

omit [Fintype Code] [Nonempty Code] in
/-- **A step grows the feed**: the view by appending, the count never down; a step that asks a
key of the table adds one entry to the view, and a step that asks a private coin's key adds one
to the count. -/
theorem stepOn_grows {g : CellTable T codes} {ins : Ins} {op : ROp M} {s s₁ : Feed M Code}
    {r : (RSig M).Reply op} (stepped : stepOn T codes g ins op s = some (r, s₁)) :
    (∃ more, s₁.view = s.view ++ more) ∧ s.privates ≤ s₁.privates ∧
      (∀ tk, keyOf (draws := draws) T ins op s = some (.inl tk) →
        s₁.view.length = s.view.length + 1) ∧
      (∀ pk, keyOf (draws := draws) T ins op s = some (.inr pk) →
        s₁.privates = s.privates + 1) := by
  rcases op with ⟨⟩ | ⟨kind, giver, at_, τ⟩ |
    ⟨⟨law⟩ | ⟨⟩, _ | ⟨⟩, at_, operands, payload, τ⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩
  · cases stepped
    exact ⟨⟨[], by simp⟩, le_rfl, fun _ keyed => by simp [keyOf] at keyed,
      fun _ keyed => by simp [keyOf] at keyed⟩
  · refine ⟨?_, ?_, fun _ keyed => by simp [keyOf] at keyed,
      fun _ keyed => by simp [keyOf] at keyed⟩ <;>
    · simp only [stepOn] at stepped
      split at stepped
      · cases stepped
      · split at stepped
        · split at stepped
          · cases stepped; first | exact ⟨[_], rfl⟩ | exact le_rfl
          · cases stepped
        · cases stepped
  · cases has : draws law operands payload τ with
    | none => rw [stepOn_private_none has] at stepped; cases stepped
    | some draw =>
      rw [stepOn_private_some has] at stepped
      cases stepped
      refine ⟨⟨[], by simp⟩, Nat.le_succ _, fun _ keyed => ?_, fun _ _ => rfl⟩
      rw [keyOf_private_some has] at keyed; cases keyed
  · simp only [stepOn] at stepped
    split at stepped
    · cases stepped
      refine ⟨⟨[_], rfl⟩, le_rfl, fun _ _ => by simp, fun _ keyed => ?_⟩
      simp only [keyOf] at keyed
      split at keyed <;> cases keyed
    · cases stepped
  · cases stepped
  · cases stepped
  · cases stepped
  · cases stepped
    exact ⟨⟨[], by simp⟩, le_rfl, fun _ keyed => by simp [keyOf] at keyed,
      fun _ keyed => by simp [keyOf] at keyed⟩
  · cases stepped
    exact ⟨⟨[], by simp⟩, le_rfl, fun _ keyed => by simp [keyOf] at keyed,
      fun _ keyed => by simp [keyOf] at keyed⟩

omit [Fintype Code] [Nonempty Code] in
/-- **Two steps of one effect from feeds of one view and one count**, with any messages: one
count after; and one reply and one view after, unless the step got a message, and then the
views after are the view before with the two messages. -/
theorem stepOn_sync {g : CellTable T codes} {ins : Ins} {op : ROp M} {s s' s₁ s₁' : Feed M Code}
    {r r' : (RSig M).Reply op} (view : s.view = s'.view) (privates : s.privates = s'.privates)
    (stepped : stepOn T codes g ins op s = some (r, s₁))
    (stepped' : stepOn T codes g ins op s' = some (r', s₁')) :
    s₁.privates = s₁'.privates ∧
      ((r = r' ∧ s₁.view = s₁'.view) ∨
        ∃ site τ, ∃ x x' : M.Val τ, s₁.view = s.view ++ [.message site τ x] ∧
          s₁'.view = s'.view ++ [.message site τ x'] ∧ (x = x' → r = r')) := by
  obtain ⟨m, v, p⟩ := s
  obtain ⟨m', v', p'⟩ := s'
  dsimp only at view privates
  subst view privates
  rcases op with ⟨⟩ | ⟨kind, giver, at_, τ⟩ |
    ⟨⟨law⟩ | ⟨⟩, _ | ⟨⟩, at_, operands, payload, τ⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩
  · cases stepped; cases stepped'; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · simp only [stepOn] at stepped stepped'
    split at stepped
    · cases stepped
    · split at stepped
      · split at stepped
        · split at stepped'
          · cases stepped'
          · split at stepped'
            · split at stepped'
              · cases stepped; cases stepped'
                exact ⟨rfl, .inr ⟨at_.site, τ, _, _, rfl, rfl, fun same => same⟩⟩
              · cases stepped'
            · cases stepped'
        · cases stepped
      · cases stepped
  · cases has : draws law operands payload τ with
    | none => rw [stepOn_private_none has] at stepped; cases stepped
    | some draw =>
      rw [stepOn_private_some has] at stepped stepped'
      cases stepped; cases stepped'; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · simp only [stepOn] at stepped stepped'
    cases run : (dec.reader at_ law τ).runOn
        (codesOn T codes g (T.key ins v at_.site) (dec.reach at_.site)) with
    | none => simp only [run] at stepped; cases stepped
    | some value =>
      simp only [run, Option.some.injEq, Prod.mk.injEq] at stepped stepped'
      obtain ⟨rfl, rfl⟩ := stepped
      obtain ⟨rfl, rfl⟩ := stepped'
      exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · cases stepped
  · cases stepped
  · cases stepped
  · cases stepped; cases stepped'; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · cases stepped; cases stepped'; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩

omit [Fintype Code] [Nonempty Code] in
/-- The codes of a cell that a change of the table leaves. -/
theorem codesOn_update (g : CellTable T codes) (key : T.Key ⊕ PKey Ins Code draws)
    (u : Sum.elim T.Cell (PCell codes) key) (tk : T.Key) (reach : ℕ)
    (other : reach = 0 ∨ Sum.inl tk ≠ key) :
    codesOn T codes (Function.update g key u) tk reach = codesOn T codes g tk reach := by
  unfold codesOn
  rcases other with zero | other
  · simp [zero]
  · rw [Function.update_of_ne other]

omit [Fintype Code] [Nonempty Code] in
/-- **A step that does not ask a key does not read its cell.** -/
theorem stepOn_update (g : CellTable T codes) (ins : Ins) (op : ROp M) (s : Feed M Code)
    (key : T.Key ⊕ PKey Ins Code draws) (u : Sum.elim T.Cell (PCell codes) key)
    (other : keyOf T ins op s ≠ some key) :
    stepOn T codes (Function.update g key u) ins op s = stepOn T codes g ins op s := by
  rcases op with ⟨⟩ | ⟨kind, giver, at_, τ⟩ |
    ⟨⟨law⟩ | ⟨⟩, _ | ⟨⟩, at_, operands, payload, τ⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ <;> try rfl
  · cases has : draws law operands payload τ with
    | none => rw [stepOn_private_none has, stepOn_private_none has]
    | some draw =>
      rw [stepOn_private_some has, stepOn_private_some has, Function.update_of_ne]
      exact fun same => other (by rw [keyOf_private_some has, same])
  · simp only [stepOn]
    rw [codesOn_update]
    by_cases zero : dec.reach at_.site = 0
    · exact .inl zero
    · exact .inr fun same => other (by simp [keyOf, zero, same])

/-! ## The calls of a run -/

section Arrivals
variable {g : CellTable T codes} {ins : Ins} {A : Type} {p : Program M A} {s t : Feed M Code}
  {op : ROp M} {k : (RSig M).Reply op → Program M A}

omit [Fintype Code] [Nonempty Code] in
/-- An arrival's feed is the start's, grown. -/
theorem Arrives.grows (arrives : Arrives T codes g ins p s op k t) :
    (∃ more, t.view = s.view ++ more) ∧ s.privates ≤ t.privates := by
  induction arrives with
  | here => exact ⟨⟨[], by simp⟩, le_rfl⟩
  | later op k s r s' op' k' t stepped rest ih =>
    obtain ⟨⟨more, grows⟩, le⟩ := ih
    obtain ⟨⟨first, step⟩, le', -, -⟩ := stepOn_grows stepped
    exact ⟨⟨first ++ more, by rw [grows, step, List.append_assoc]⟩, le'.trans le⟩

omit [Fintype Code] [Nonempty Code] in
/-- **No two calls of one run ask one key.** -/
theorem Arrives.key_ne (determines : T.Determines) {op₀ : ROp M} {s₀ : Feed M Code}
    {r : (RSig M).Reply op₀} {key : T.Key ⊕ PKey Ins Code draws}
    (stepped : stepOn T codes g ins op₀ s₀ = some (r, s))
    (rest : Arrives T codes g ins p s op k t) (keyed : keyOf T ins op₀ s₀ = some key) :
    keyOf T ins op t ≠ some key := by
  intro keyed'
  obtain ⟨⟨more, grows⟩, privates⟩ := rest.grows
  obtain ⟨-, -, heardStep, privateStep⟩ := stepOn_grows stepped
  rcases key with tk | pk
  · obtain ⟨site, rfl⟩ := keyOf_inl keyed
    obtain ⟨site', same⟩ := keyOf_inl keyed'
    have lengths := congrArg List.length (determines _ _ _ _ _ _ same).2.1
    have one := heardStep _ keyed
    simp only [grows, List.length_map, List.length_append] at lengths
    omega
  · have index := (keyOf_inr keyed).2.2
    have index' := (keyOf_inr keyed').2.2
    have one := privateStep _ keyed
    omega

omit [Fintype Code] [Nonempty Code] in
/-- **An arrival at a key stands under any change of the key's cell**: the calls before it ask
other keys. -/
theorem Arrives.update (determines : T.Determines) {key : T.Key ⊕ PKey Ins Code draws}
    (arrives : Arrives T codes g ins p s op k t) (keyed : keyOf T ins op t = some key)
    (u : Sum.elim T.Cell (PCell codes) key) :
    Arrives T codes (Function.update g key u) ins p s op k t := by
  induction arrives with
  | here op k s => exact .here op k s
  | later op k s r s' op' k' t stepped rest ih =>
    refine .later op k s r s' op' k' t ?_ (ih keyed)
    rw [stepOn_update]
    · exact stepped
    · exact fun same => Arrives.key_ne determines stepped rest same keyed

omit [Fintype Code] [Nonempty Code] in
/-- **Two runs that arrive at one key arrive at one call.** From feeds of one view and one
count, with any messages, against one table: when both arrive at calls of one key, whose views
have one skeleton, the two calls are one, with one view and one count. The skeleton holds each
message that was got, so the runs got the same messages up to there. -/
theorem Arrives.sync (determines : T.Determines) {key : T.Key ⊕ PKey Ins Code draws}
    (first : Arrives T codes g ins p s op k t) :
    ∀ {s' t' : Feed M Code} {op' : ROp M} {k' : (RSig M).Reply op' → Program M A},
      Arrives T codes g ins p s' op' k' t' → s.view = s'.view → s.privates = s'.privates →
      t.view.map Seen.shape = t'.view.map Seen.shape →
      keyOf T ins op t = some key → keyOf T ins op' t' = some key →
      (⟨op, k⟩ : (op : ROp M) × ((RSig M).Reply op → Program M A)) = ⟨op', k'⟩ ∧
        t.view = t'.view ∧ t.privates = t'.privates := by
  induction first with
  | here op k s =>
    intro s' t' op' k' second view privates shapes keyed keyed'
    cases second with
    | here => exact ⟨rfl, view, privates⟩
    | later _ _ _ r s₁ _ _ _ stepped rest =>
      exact absurd keyed' (Arrives.key_ne determines stepped rest
        ((keyOf_congr ins op view privates).symm.trans keyed))
  | later op k s r s₁ op₁ k₁ t stepped rest ih =>
    intro s' t' op' k' second view privates shapes keyed keyed'
    cases second with
    | here =>
      exact absurd keyed (Arrives.key_ne determines stepped rest
        ((keyOf_congr ins op view privates).trans keyed'))
    | later _ _ _ r' s₁' _ _ _ stepped' rest' =>
      obtain ⟨count, same⟩ := stepOn_sync view privates stepped stepped'
      have both : r = r' ∧ s₁.view = s₁'.view := by
        rcases same with both | ⟨site, τ, x, x', grown, grown', replies⟩
        · exact both
        · obtain ⟨⟨more, grows⟩, -⟩ := rest.grows
          obtain ⟨⟨more', grows'⟩, -⟩ := rest'.grows
          rw [grows, grows', grown, grown', ← view] at shapes
          simp only [List.map_append, List.append_assoc, List.map_cons, List.map_nil,
            Seen.shape] at shapes
          have heads := List.append_cancel_left shapes
          simp only [List.cons_append, List.nil_append, List.cons.injEq, Shape.message.injEq,
            heq_eq_eq, true_and] at heads
          obtain rfl : x = x' := heads.1
          exact ⟨replies rfl, by rw [grown, grown', view]⟩
      obtain ⟨rfl, viewAfter⟩ := both
      exact ih rest' viewAfter count shapes keyed keyed'

end Arrivals

end ZkcFormal.Transfer
