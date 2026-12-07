import ZkcFormal.Transfer.Statement

/-!
Controls on the judgment's hypotheses: the private coins' errors are not within any number
below a coin's error, and a doomed coin of a law with no sampler refutes the judgment.
-/


namespace ZkcFormalTests.Transfer
open ZkcFormal.Transfer
open Zkc.Core OracleComp OracleSpec ZkcFormal.Written ZkcFormal.ProbabilisticProcess
open scoped ENNReal


section Controls
variable {V : Vocabulary} {M : Model V}

/-- A process whose first step is a coin that nobody hears is within no number below that coin's
error. -/
theorem _root_.ZkcFormal.Transfer.UnheardWithin.first_coin_le {unheard : Occurrence → ℝ≥0∞} {A : Type} {c : ℝ≥0∞}
    {p : Program M A} (within : UnheardWithin unheard c p) :
    ∀ (law : V.LawKey) (at_ : Occurrence) (operands : List V.Ty)
      (payload : HList M.Val operands) (τ : V.Ty) (k : M.Val τ → Program M A),
      p = .call (.own (.coin law) [] at_ operands payload τ) k → unheard at_ ≤ c := by
  induction within with
  | done a => intro _ _ _ _ _ _ h; cases h
  | halt why => intro _ _ _ _ _ _ h; cases h
  | unheard law at_ operands payload τ k rest _ =>
      intro _ _ _ _ _ _ h
      cases h
      exact le_self_add
  | other op not k rest _ =>
      intro _ _ _ _ _ _ h
      cases h
      simp [isUnheard] at not
  | more le _ ih => intro law at_ operands payload τ k h; exact (ih law at_ operands payload τ k h).trans le

/-- **Control: "one coin that nobody hears, then return" is not within any number below that
coin's error.** So `UnheardWithin unheard 0` does not hold of every process. -/
theorem not_unheardWithin_below {unheard : Occurrence → ℝ≥0∞} {A : Type} (law : V.LawKey)
    (at_ : Occurrence) (operands : List V.Ty) (payload : HList M.Val operands) (τ : V.Ty)
    (a : A) {c : ℝ≥0∞} (below : c < unheard at_) :
    ¬ UnheardWithin unheard c
        (.call (.own (.coin law) [] at_ operands payload τ) fun _ => (.done a : Program M A)) :=
  fun within => absurd (within.first_coin_le law at_ operands payload τ _ rfl) (not_le.2 below)

/-- The old lemma `unheardWithin_zero` is false of this definition wherever some coin has an
error. -/
theorem not_unheardWithin_zero {unheard : Occurrence → ℝ≥0∞} (law : V.LawKey) (at_ : Occurrence)
    (τ : V.Ty) (positive : 0 < unheard at_) :
    ¬ ∀ (A : Type) (p : Program M A), UnheardWithin unheard 0 p :=
  fun all => not_unheardWithin_below law at_ [] .nil τ () positive (all Unit _)

/-- **Control: a doomed coin with no sampler refutes the judgment.** -/
theorem _root_.ZkcFormal.Transfer.RoundByRound.sampled {Ins Out : Type} {verifier : Ins → Program M Out}
    {draws : LawDraws M} {rejected : Ins → Prop} {lost : Ins → Out → Prop}
    {heard unheard : Occurrence → ℝ≥0∞}
    (judgment : RoundByRound M verifier draws rejected lost heard unheard) {ins : Ins}
    {law : V.LawKey} {hearers : List Role} {at_ : Occurrence} {operands : List V.Ty}
    {payload : HList M.Val operands} {τ : V.Ty} {k : M.Val τ → Program M Out}
    (doomed : judgment.doomed ins (.call (.own (.coin law) hearers at_ operands payload τ) k))
    (none : draws law operands payload τ = none) : False := by
  obtain ⟨draw, some, _⟩ := judgment.coin ins law hearers at_ operands payload τ k doomed
  rw [none] at some
  cases some

/-- **Control**: a verifier that starts with a coin of a law with no sampler has no judgment for
a statement that the relation rejects. -/
theorem no_judgment_without_sampler {Ins Out : Type} {draws : LawDraws M} {rejected : Ins → Prop}
    {lost : Ins → Out → Prop} {heard unheard : Occurrence → ℝ≥0∞} (law : V.LawKey)
    (hearers : List Role) (at_ : Occurrence) (operands : List V.Ty)
    (payload : HList M.Val operands) (τ : V.Ty) (k : Ins → M.Val τ → Program M Out)
    (none : draws law operands payload τ = none) (ins : Ins) (rejects : rejected ins) :
    IsEmpty (RoundByRound M (fun ins => .call (.own (.coin law) hearers at_ operands payload τ)
      (k ins)) draws rejected lost heard unheard) :=
  ⟨fun judgment => judgment.sampled (judgment.start ins rejects) none⟩

end Controls

end ZkcFormalTests.Transfer
