module

public import ZkcFormal.Transfer.Reduction
public import ZkcFormal.Transfer.FixedTable

@[expose] public section

/-!
The verifier against a fixed table of the proof's game: one step (`stepOn`), the key that a
step asks (`keyOf`), and the calls that a run arrives at (`Arrives`). A run of the proof's game
against the table, from a cache that agrees with it, takes these steps and logs these keys
(`step_onTable`, `runFrom_onTable`).
-/


namespace ZkcFormal.Transfer
open Zkc.Core OracleComp OracleSpec ZkcFormal.Written ZkcFormal.ProbabilisticProcess
open scoped ENNReal

variable {V : Vocabulary} {M : Model V} {Ins : Type} {Code : Type} [Fintype Code] [Nonempty Code]
  {dec : Decoding M Code} {draws : LawDraws M} (T : KeyedTable M Ins dec)

/-- **The key that a step asks**: the table's key at a heard coin of positive reach, the coin's
own key at a coin that nobody hears and that has a sampler. -/
def keyOf (ins : Ins) : ROp M → Feed M Code → Option (T.Key ⊕ PKey Ins Code draws)
  | .own (.coin law) [] at_ operands payload τ, s =>
      match has : draws law operands payload τ with
      | some draw =>
          some (.inr ⟨ins, s.view, s.privates, at_, ⟨law, operands, payload, τ, draw, has⟩⟩)
      | none => none
  | .own (.coin _) (_ :: _) at_ _ _ _, s =>
      if dec.reach at_.site = 0 then none else some (.inl (T.key ins s.view at_.site))
  | _, _ => none

variable (codes : LawCodes draws)

/-- The codes of a heard coin's cell in a table: none at reach 0. -/
def codesOn (g : CellTable T codes) (key : T.Key) (reach : ℕ) : List Code :=
  if reach = 0 then [] else List.ofFn (g (.inl key) : T.Cell key)

/-- **A step against a table**: the game's step with each cell read from the table. -/
noncomputable def stepOn (g : CellTable T codes) (ins : Ins) :
    (op : ROp M) → Feed M Code → Option ((RSig M).Reply op × Feed M Code)
  | .give .., s => some ((), s)
  | .get _ _ at_ τ, s =>
      match s.messages with
      | [] => none
      | ⟨τ', x⟩ :: rest =>
          if same : τ' = τ then
            haveI := Classical.propDecidable (M.Valid τ (same ▸ x))
            if M.Valid τ (same ▸ x) then
              some (same ▸ x, { s with
                messages := rest, view := s.view ++ [.message at_.site τ (same ▸ x)] })
            else none
          else none
  | .own (.coin law) [] at_ operands payload τ, s =>
      match has : draws law operands payload τ with
      | some draw =>
          some (codes.read ⟨law, operands, payload, τ, draw, has⟩
              (g (.inr ⟨ins, s.view, s.privates, at_, ⟨law, operands, payload, τ, draw, has⟩⟩)),
            { s with privates := s.privates + 1 })
      | none => none
  | .own (.coin law) (_ :: _) at_ _ _ τ, s =>
      match (dec.reader at_ law τ).runOn
          (codesOn T codes g (T.key ins s.view at_.site) (dec.reach at_.site)) with
      | some value => some (value, { s with view := s.view ++
          [.coin at_.site τ value ((dec.reader at_ law τ).reads
            (codesOn T codes g (T.key ins s.view at_.site) (dec.reach at_.site)))] })
      | none => none
  | .own (.request _) .., _ => none
  | .hear .., _ => none
  | .begin _, s => some ((0 : ℕ), s)
  | .settle _, s => some ((), s)

/-! ## A coin that nobody hears, by whether its law has a sampler -/

section Private
variable {T} {codes}
variable {law : V.LawKey} {operands : List V.Ty} {payload : HList M.Val operands} {τ : V.Ty}

omit [Fintype Code] [Nonempty Code] in
theorem cellArms_coin_some {draw : ProbComp (M.Val τ)}
    (has : draws law operands payload τ = some draw) (ins : Ins) (s : Feed M Code)
    (at_ : Occurrence) :
    (cellArms T codes).coin ins s at_ law operands payload τ =
      (fun c => some (codes.read ⟨law, operands, payload, τ, draw, has⟩ c)) <$>
        liftM ((cellSpec T codes).query
          (.inr (.inr ⟨ins, s.view, s.privates, at_, ⟨law, operands, payload, τ, draw, has⟩⟩))) := by
  simp only [cellArms]
  split
  next draw' has' => cases Option.some.inj (has'.symm.trans has); rfl
  next none => rw [none] at has; cases has

omit [Fintype Code] [Nonempty Code] in
theorem cellArms_coin_none (has : draws law operands payload τ = none) (ins : Ins)
    (s : Feed M Code) (at_ : Occurrence) :
    (cellArms T codes).coin ins s at_ law operands payload τ = pure none := by
  simp only [cellArms]
  split
  next draw' has' => rw [has] at has'; cases has'
  next => rfl

omit [Fintype Code] [Nonempty Code] in
theorem stepOn_private_some {draw : ProbComp (M.Val τ)}
    (has : draws law operands payload τ = some draw) (g : CellTable T codes) (ins : Ins)
    (s : Feed M Code) (at_ : Occurrence) :
    stepOn T codes g ins (.own (.coin law) [] at_ operands payload τ) s =
      some (codes.read ⟨law, operands, payload, τ, draw, has⟩
          (g (.inr ⟨ins, s.view, s.privates, at_, ⟨law, operands, payload, τ, draw, has⟩⟩)),
        { s with privates := s.privates + 1 }) := by
  simp only [stepOn]
  split
  next draw' has' => cases Option.some.inj (has'.symm.trans has); rfl
  next none => rw [none] at has; cases has

omit [Fintype Code] [Nonempty Code] in
theorem stepOn_private_none (has : draws law operands payload τ = none) (g : CellTable T codes)
    (ins : Ins) (s : Feed M Code) (at_ : Occurrence) :
    stepOn T codes g ins (.own (.coin law) [] at_ operands payload τ) s = none := by
  simp only [stepOn]
  split
  next draw' has' => rw [has] at has'; cases has'
  next => rfl

omit [Fintype Code] [Nonempty Code] in
theorem keyOf_private_some {draw : ProbComp (M.Val τ)}
    (has : draws law operands payload τ = some draw) (ins : Ins) (s : Feed M Code)
    (at_ : Occurrence) :
    keyOf T ins (.own (.coin law) [] at_ operands payload τ) s =
      some (.inr ⟨ins, s.view, s.privates, at_, ⟨law, operands, payload, τ, draw, has⟩⟩) := by
  simp only [keyOf]
  split
  next draw' has' => cases Option.some.inj (has'.symm.trans has); rfl
  next none => rw [none] at has; cases has

omit [Fintype Code] [Nonempty Code] in
theorem keyOf_private_none (has : draws law operands payload τ = none) (ins : Ins)
    (s : Feed M Code) (at_ : Occurrence) :
    keyOf (draws := draws) T ins (.own (.coin law) [] at_ operands payload τ) s = none := by
  simp only [keyOf]
  split
  next draw' has' => rw [has] at has'; cases has'
  next => rfl

end Private

omit [Fintype Code] [Nonempty Code] in
/-- A step that is not a coin asks nothing: it is the step against any table. -/
theorem step_of_not_coin (g : CellTable T codes) (ins : Ins) (op : ROp M) (s : Feed M Code)
    (not : isCoin op = false) :
    step (cellArms T codes) ins op s = pure (stepOn T codes g ins op s) := by
  rcases op with ⟨⟩ | ⟨kind, giver, at_, τ⟩ | ⟨⟨law⟩ | ⟨⟩, _ | ⟨⟩⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
    simp only [step, stepOn] <;> try (simp [isCoin] at not; done)
  cases s.messages with
  | nil => rfl
  | cons first rest =>
    obtain ⟨τ', x⟩ := first
    by_cases same : τ' = τ
    · subst same
      simp only [dite_true]
      split <;> rfl
    · simp only [same, dite_false]

omit [Fintype Code] [Nonempty Code] in
theorem keyOf_of_not_coin (ins : Ins) (op : ROp M) (s : Feed M Code) (not : isCoin op = false) :
    keyOf (draws := draws) T ins op s = none := by
  rcases op with ⟨⟩ | ⟨⟩ | ⟨⟨law⟩ | ⟨⟩, _ | ⟨⟩⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
    first | rfl | simp [isCoin] at not

omit [Fintype Code] [Nonempty Code] in
/-- The codes of a heard coin's cell, against a table: the table's, with the key in the log
unless the reach is 0. -/
theorem codesAt_onTable (g : CellTable T codes) (key : T.Key) (reach : ℕ)
    (cache : (ofFn (Sum.elim T.Cell (PCell (Ins := Ins) (Code := Code) codes))).QueryCache)
    (agrees : cache.AgreesWithFn (QueryImpl.ofFn g)) {y}
    (hy : y ∈ support (fixedTableLoggedRun (codesAt (cellArms T codes) key reach) g cache)) :
    y.1.1 = codesOn T codes g key reach ∧
      (reach ≠ 0 → (Sum.inl key : T.Key ⊕ PKey Ins Code draws) ∈ freshKeysOfLog y.1.2) ∧
      y.2.AgreesWithFn (QueryImpl.ofFn g) := by
  unfold codesAt at hy
  split at hy
  next zero =>
    rw [of_mem_support_fixedTableLoggedRun_pure _ g cache hy]
    exact ⟨by simp [codesOn, zero], fun not => absurd zero not, agrees⟩
  next positive =>
    simp only [cellArms] at hy
    obtain ⟨w, hw, rfl⟩ := of_mem_support_fixedTableLoggedRun_map _ _ g cache hy
    obtain ⟨value, log, after⟩ := of_mem_support_fixedTableLoggedRun_query _ g cache agrees hw
    exact ⟨by simp [codesOn, positive, value], fun _ => (by simp [log]), after⟩

omit [Fintype Code] [Nonempty Code] in
/-- **A step of the proof's game against a table**, from a cache that agrees with it: the
step against the table, the step's key in the log, and a cache that agrees. -/
theorem step_onTable (g : CellTable T codes) (ins : Ins) (op : ROp M) (s : Feed M Code)
    (cache : (ofFn (Sum.elim T.Cell (PCell (Ins := Ins) (Code := Code) codes))).QueryCache)
    (agrees : cache.AgreesWithFn (QueryImpl.ofFn g)) {z}
    (hz : z ∈ support (fixedTableLoggedRun (step (cellArms T codes) ins op s) g cache)) :
    z.1.1 = stepOn T codes g ins op s ∧
      (∀ key, keyOf T ins op s = some key → key ∈ freshKeysOfLog z.1.2) ∧
      z.2.AgreesWithFn (QueryImpl.ofFn g) := by
  by_cases coin : isCoin op = false
  · rw [step_of_not_coin T codes g ins op s coin] at hz
    rw [of_mem_support_fixedTableLoggedRun_pure _ g cache hz]
    exact ⟨rfl, fun key asks => (by rw [keyOf_of_not_coin T ins op s coin] at asks; cases asks),
      agrees⟩
  · rcases op with ⟨⟩ | ⟨⟩ | ⟨⟨law⟩ | ⟨⟩, _ | ⟨⟩, at_, operands, payload, τ⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
      try exact absurd rfl coin
    · simp only [step] at hz
      obtain ⟨y, hy, rfl⟩ := of_mem_support_fixedTableLoggedRun_map _ _ g cache hz
      cases has : draws law operands payload τ with
      | none =>
        rw [cellArms_coin_none has] at hy
        rw [of_mem_support_fixedTableLoggedRun_pure _ g cache hy, stepOn_private_none has,
          keyOf_private_none has]
        exact ⟨rfl, fun key asks => (by cases asks), agrees⟩
      | some draw =>
        rw [cellArms_coin_some has] at hy
        obtain ⟨w, hw, rfl⟩ := of_mem_support_fixedTableLoggedRun_map _ _ g cache hy
        obtain ⟨value, log, after⟩ :=
          of_mem_support_fixedTableLoggedRun_query _ g cache agrees hw
        rw [stepOn_private_some has, keyOf_private_some has]
        refine ⟨by simp [value], fun key asks => ?_, after⟩
        cases asks
        simp [log]
    · simp only [step] at hz
      obtain ⟨y, hy, w, hw, rfl⟩ := of_mem_support_fixedTableLoggedRun_bind _ _ g cache hz
      obtain ⟨cell, logged, after⟩ := codesAt_onTable T codes g _ _ cache agrees hy
      rw [cell] at hw
      simp only [stepOn, keyOf]
      cases run : (dec.reader at_ law τ).runOn
          (codesOn T codes g (T.key ins s.view at_.site) (dec.reach at_.site)) with
      | none =>
        simp only [run] at hw
        rw [of_mem_support_fixedTableLoggedRun_pure _ g _ hw]
        refine ⟨rfl, fun key asks => ?_, after⟩
        split at asks
        · cases asks
        · cases asks; simpa using logged ‹_›
      | some value =>
        simp only [run] at hw
        rw [of_mem_support_fixedTableLoggedRun_pure _ g _ hw]
        refine ⟨rfl, fun key asks => ?_, after⟩
        split at asks
        · cases asks
        · cases asks; simpa using logged ‹_›

/-! ## A run against a table -/

/-- **The calls that a run against a table arrives at**, each with the feed at its arrival. -/
inductive Arrives (g : CellTable T codes) (ins : Ins) {A : Type} :
    Program M A → Feed M Code → (op : ROp M) → ((RSig M).Reply op → Program M A) →
      Feed M Code → Prop
  | here (op : ROp M) (k : (RSig M).Reply op → Program M A) (s : Feed M Code) :
      Arrives g ins (.call op k) s op k s
  | later (op : ROp M) (k : (RSig M).Reply op → Program M A) (s : Feed M Code)
      (r : (RSig M).Reply op) (s' : Feed M Code) (op' : ROp M)
      (k' : (RSig M).Reply op' → Program M A) (t : Feed M Code)
      (stepped : stepOn T codes g ins op s = some (r, s'))
      (rest : Arrives g ins (k r) s' op' k' t) : Arrives g ins (.call op k) s op' k' t

/-- **What a run against a table gives.** -/
noncomputable def replay (g : CellTable T codes) (ins : Ins) {A : Type} :
    Program M A → Feed M Code → Option ((A ⊕ Stop) × Feed M Code)
  | .done a, s => some (.inl a, s)
  | .halt why, s => some (.inr why, s)
  | .call op k, s =>
      match stepOn T codes g ins op s with
      | none => none
      | some (r, s') => replay g ins (k r) s'

omit [Fintype Code] [Nonempty Code] in
/-- **A run of the proof's game against a table**, from a cache that agrees with it: what the
run against the table gives, and the key of every call that it arrives at in the log. -/
theorem runFrom_onTable (g : CellTable T codes) (ins : Ins) {A : Type} (p : Program M A) :
    ∀ (s : Feed M Code)
      (cache : (ofFn (Sum.elim T.Cell (PCell (Ins := Ins) (Code := Code) codes))).QueryCache) z,
      cache.AgreesWithFn (QueryImpl.ofFn g) →
      z ∈ support (fixedTableLoggedRun (runFrom (cellArms T codes) ins p s) g cache) →
      z.1.1 = replay T codes g ins p s ∧
        ∀ op k t key, Arrives T codes g ins p s op k t → keyOf T ins op t = some key →
          key ∈ freshKeysOfLog z.1.2 := by
  induction p with
  | done a =>
    intro s cache z _ hz
    rw [runFrom_done] at hz
    rw [of_mem_support_fixedTableLoggedRun_pure _ g cache hz]
    exact ⟨rfl, fun op k t key arrives => by cases arrives⟩
  | halt why =>
    intro s cache z _ hz
    rw [runFrom_halt] at hz
    rw [of_mem_support_fixedTableLoggedRun_pure _ g cache hz]
    exact ⟨rfl, fun op k t key arrives => by cases arrives⟩
  | call op k ih =>
    intro s cache z agrees hz
    rw [runFrom_call] at hz
    obtain ⟨y, hy, w, hw, rfl⟩ := of_mem_support_fixedTableLoggedRun_bind _ _ g cache hz
    obtain ⟨stepped, logged, after⟩ := step_onTable T codes g ins op s cache agrees hy
    rw [stepped] at hw
    cases on : stepOn T codes g ins op s with
    | none =>
      rw [on] at hw
      rw [of_mem_support_fixedTableLoggedRun_pure _ g _ hw]
      refine ⟨by simp [replay, on], fun op' k' t key arrives asks => ?_⟩
      cases arrives with
      | here => simpa using logged key asks
      | later _ _ _ r s' _ _ _ stepped' _ => rw [on] at stepped'; cases stepped'
    | some x =>
      obtain ⟨r, s'⟩ := x
      rw [on] at hw
      obtain ⟨result, keys⟩ := ih r s' y.2 w after hw
      refine ⟨by simp [replay, on, result], fun op' k' t key arrives asks => ?_⟩
      cases arrives with
      | here => exact mem_freshKeysOfLog_append.mpr (Or.inl (logged key asks))
      | later _ _ _ r' s'' _ _ _ stepped' rest =>
        rw [on] at stepped'
        cases stepped'
        exact mem_freshKeysOfLog_append.mpr (Or.inr (keys _ _ _ key rest asks))

end ZkcFormal.Transfer
