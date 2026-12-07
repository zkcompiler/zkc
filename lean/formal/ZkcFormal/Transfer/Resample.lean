module

public import ZkcFormal.Transfer.Sync

@[expose] public section

/-!
A cell that is drawn again makes its key bad with probability at most the key's cost.

All runs that arrive at the key arrive at one call (`Arrives.sync`), and that arrival does not
read the key's cell (`Arrives.update`). So the key is bad under a new cell only when that one
call's coin, read from the new cell, leaves doom: for a heard coin the reader's ratio and the
judgment bound it, for a coin that nobody hears the law's codes and the judgment.
-/


namespace ZkcFormal.Transfer
open Zkc.Core OracleComp OracleSpec ZkcFormal.Written ZkcFormal.ProbabilisticProcess
open scoped ENNReal

variable {V : Vocabulary} {M : Model V} {Ins : Type} {Code : Type} [Fintype Code] [Nonempty Code]
  {dec : Decoding M Code} {draws : LawDraws M} {T : KeyedTable M Ins dec} {codes : LawCodes draws}
  {Out : Type} {verifier : Ins → Program M Out} {rejected : Ins → Prop} {lost : Ins → Out → Prop}
  {heard unheard : Occurrence → ℝ≥0∞}

omit [Fintype Code] [Nonempty Code] in
/-- A step that asks a key replies by the view and the count of the feed, not its messages. -/
theorem stepOn_keyed_congr {g : CellTable T codes} {ins : Ins} {op : ROp M}
    {t t' t₁ : Feed M Code} {r : (RSig M).Reply op} {key : T.Key ⊕ PKey Ins Code draws}
    (keyed : keyOf T ins op t = some key) (view : t.view = t'.view)
    (privates : t.privates = t'.privates) (stepped : stepOn T codes g ins op t = some (r, t₁)) :
    ∃ t₁', stepOn T codes g ins op t' = some (r, t₁') := by
  obtain ⟨m, v, p⟩ := t
  obtain ⟨m', v', p'⟩ := t'
  dsimp only at view privates
  subst view privates
  rcases op with ⟨⟩ | ⟨⟩ | ⟨⟨law⟩ | ⟨⟩, _ | ⟨⟩, at_, operands, payload, τ⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
    try (simp [keyOf] at keyed; done)
  · cases has : draws law operands payload τ with
    | none => rw [stepOn_private_none has] at stepped; cases stepped
    | some draw =>
      rw [stepOn_private_some has] at stepped ⊢
      cases stepped; exact ⟨_, rfl⟩
  · simp only [stepOn] at stepped ⊢
    cases run : (dec.reader at_ law τ).runOn
        (codesOn T codes g (T.key ins v at_.site) (dec.reach at_.site)) with
    | none => simp only [run] at stepped; cases stepped
    | some value =>
      simp only [run, Option.some.injEq, Prod.mk.injEq] at stepped ⊢
      exact ⟨_, stepped.1, rfl⟩

omit [Fintype Code] [Nonempty Code] in
/-- Two calls of one key are of one statement, at views of one skeleton. -/
theorem keyOf_same (determines : T.Determines) {ins ins' : Ins} {op op' : ROp M}
    {t t' : Feed M Code} {key : T.Key ⊕ PKey Ins Code draws}
    (keyed : keyOf T ins op t = some key) (keyed' : keyOf T ins' op' t' = some key) :
    ins = ins' ∧ t.view.map Seen.shape = t'.view.map Seen.shape := by
  rcases key with tk | pk
  · obtain ⟨site, rfl⟩ := keyOf_inl keyed
    obtain ⟨site', same⟩ := keyOf_inl keyed'
    exact ⟨(determines _ _ _ _ _ _ same).1, (determines _ _ _ _ _ _ same).2.1⟩
  · obtain ⟨i, v, -⟩ := keyOf_inr keyed
    obtain ⟨i', v', -⟩ := keyOf_inr keyed'
    exact ⟨i.symm.trans i', by rw [← v, ← v']⟩

/-- A reader on a uniform cell of the table gives each event the probability that it gives over
fresh uniform codes. -/
theorem prEvent_cell_runOn {A : Type} (tk : T.Key) {r : Reader Code A}
    (within : r.Within (dec.reach (T.site tk))) (event : Option A → Prop) :
    Pr{let u ← $ᵗ (T.Cell tk)}[event (r.runOn (List.ofFn u))] =
      (letI := SampleableType.ofFintype Code; Pr{let out ← r.sample}[event out]) :=
  @Reader.prEvent_runOn_uniform Code A (SampleableType.ofFintype Code)
    (fun n => SampleableType.ofFintype (Fin n → Code)) _ r within event

/-- **One doomed coin, read from a fresh cell, leaves doom with probability at most its key's
cost.** -/
theorem prEvent_stepOn_leaves
    (judgment : RoundByRound M verifier draws rejected lost heard unheard)
    {δ : Occurrence → ℝ≥0∞} {error : ℝ≥0∞}
    (ratio : (letI := SampleableType.ofFintype Code; HeardRatio dec draws δ verifier))
    (above : ∀ at_, heard at_ * (1 + δ at_) ≤ error)
    (g : CellTable T codes) (ins : Ins) (op : ROp M) (k : (RSig M).Reply op → Program M Out)
    (t : Feed M Code) (key : T.Key ⊕ PKey Ins Code draws)
    (asks : Asks op (verifier ins)) (keyed : keyOf T ins op t = some key)
    (doomed : judgment.doomed ins (.call op k)) :
    Pr{let u ← $ᵗ (Sum.elim T.Cell (PCell codes) key)}[
        ∃ r t', stepOn T codes (Function.update g key u) ins op t = some (r, t') ∧
          ¬ judgment.doomed ins (k r)] ≤ cellCost T unheard error key := by
  rcases op with ⟨⟩ | ⟨⟩ | ⟨⟨law⟩ | ⟨⟩, _ | ⟨⟩, at_, operands, payload, τ⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
    try (simp [keyOf] at keyed; done)
  · obtain ⟨draw, has, le⟩ := judgment.coin ins law [] at_ operands payload τ k doomed
    rw [keyOf_private_some has] at keyed
    cases keyed
    simp only [ite_true] at le
    refine le_trans ?_ le
    have drawn : draw = codes.read ⟨law, operands, payload, τ, draw, has⟩ <$>
        ($ᵗ (codes.Code ⟨law, operands, payload, τ, draw, has⟩)) :=
      codes.drawn ⟨law, operands, payload, τ, draw, has⟩
    conv_rhs => rw [drawn, prEvent_map]
    refine prEvent_mono _ _ _ fun u ⟨r, t', stepped, left⟩ => ?_
    rw [stepOn_private_some has, Function.update_self] at stepped
    cases stepped
    exact left
  · by_cases zero : dec.reach at_.site = 0
    · simp [keyOf, zero] at keyed
    · obtain rfl : Sum.inl (T.key ins t.view at_.site) = key := by
        simpa [keyOf, zero] using keyed
      obtain ⟨draw, has, each⟩ :=
        ratio ins law _ at_ operands payload τ (List.cons_ne_nil _ _) asks
      obtain ⟨draw', has', le⟩ := judgment.coin ins law _ at_ operands payload τ k doomed
      cases Option.some.inj (has.symm.trans has')
      simp only [reduceCtorEq, ite_false] at le
      have within : (dec.reader at_ law τ).Within
          (dec.reach (T.site (T.key ins t.view at_.site))) := by
        rw [T.site_key]; exact dec.within at_ law τ
      refine le_trans (prEvent_mono _ _
        (fun u : T.Cell (T.key ins t.view at_.site) =>
          (fun out => ∃ value, out = some value ∧ ¬ judgment.doomed ins (k value))
            ((dec.reader at_ law τ).runOn (List.ofFn u))) fun u ⟨r, t', stepped, left⟩ => ?_) ?_
      · have self : (Function.update g (Sum.inl (T.key ins t.view at_.site)) u
            (Sum.inl (T.key ins t.view at_.site)) : T.Cell (T.key ins t.view at_.site)) = u :=
          Function.update_self ..
        simp only [stepOn, codesOn, zero, ite_false, self] at stepped
        cases run : (dec.reader at_ law τ).runOn (List.ofFn u) with
        | none => simp only [run] at stepped; cases stepped
        | some value =>
          simp only [run, Option.some.injEq, Prod.mk.injEq] at stepped
          exact ⟨value, rfl, stepped.1 ▸ left⟩
      · refine le_trans
          (le_of_eq (prEvent_cell_runOn (T.key ins t.view at_.site) within
            fun out => ∃ value, out = some value ∧ ¬ judgment.doomed ins (k value))) ?_
        show _ ≤ error
        calc _ ≤ (1 + δ at_) * Pr{let drawn ← draw}[¬ judgment.doomed ins (k drawn)] :=
              prEvent_some_le_mul _ _ _ each _
          _ ≤ (1 + δ at_) * heard at_ := by gcongr
          _ ≤ error := by rw [mul_comm]; exact above at_

/-- **A cell that is drawn again makes its key bad with probability at most the key's cost.** -/
theorem prEvent_bad_update (determines : T.Determines)
    (judgment : RoundByRound M verifier draws rejected lost heard unheard)
    {δ : Occurrence → ℝ≥0∞} {error : ℝ≥0∞}
    (ratio : (letI := SampleableType.ofFintype Code; HeardRatio dec draws δ verifier))
    (above : ∀ at_, heard at_ * (1 + δ at_) ≤ error)
    (key : T.Key ⊕ PKey Ins Code draws) (g : CellTable T codes) :
    Pr{let u ← $ᵗ (Sum.elim T.Cell (PCell codes) key)}[
        Bad T codes judgment key (Function.update g key u)] ≤ cellCost T unheard error key := by
  by_cases witness : ∃ (u₀ : Sum.elim T.Cell (PCell codes) key) (ins : Ins)
      (messages : List ((τ : V.Ty) × M.Val τ)) (op : ROp M)
      (k : (RSig M).Reply op → Program M Out) (t : Feed M Code),
      Arrives T codes (Function.update g key u₀) ins (verifier ins) ⟨messages, [], 0⟩ op k t ∧
        keyOf T ins op t = some key ∧ judgment.doomed ins (.call op k)
  · obtain ⟨u₀, ins₀, m₀, op₀, k₀, t₀, arrives₀, keyed₀, doomed₀⟩ := witness
    have arrives : ∀ u, Arrives T codes (Function.update g key u) ins₀ (verifier ins₀)
        ⟨m₀, [], 0⟩ op₀ k₀ t₀ := fun u => by
      have moved := arrives₀.update determines keyed₀ u
      rwa [Function.update_idem] at moved
    refine le_trans (prEvent_mono _ _ _ fun u bad => ?_)
      (prEvent_stepOn_leaves judgment ratio above g ins₀ op₀ k₀ t₀ key
        (arrives₀.asks T codes) keyed₀ doomed₀)
    obtain ⟨ins, messages, op, k, t, arrived, keyed, doomed, r, t', stepped, left⟩ := bad
    obtain ⟨rfl, shapes⟩ := keyOf_same determines keyed₀ keyed
    obtain ⟨same, view, privates⟩ :=
      (arrives u).sync determines arrived rfl rfl shapes keyed₀ keyed
    cases same
    obtain ⟨t₁, stepped₀⟩ := stepOn_keyed_congr keyed view.symm privates.symm stepped
    exact ⟨r, t₁, stepped₀, left⟩
  · refine le_trans (le_of_eq ?_) zero_le
    refine (prEvent_eq_zero_iff _ _).2 fun u _ bad => witness ?_
    obtain ⟨ins, messages, op, k, t, arrived, keyed, doomed, -⟩ := bad
    exact ⟨u, ins, messages, op, k, t, arrived, keyed, doomed⟩

end ZkcFormal.Transfer
