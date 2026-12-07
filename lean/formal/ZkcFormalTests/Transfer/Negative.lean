import ZkcFormal.Transfer.Charge
import ZkcFormalTests.Transfer.Toy

/-!
Two controls on the transfer's hypotheses.

- `ReachZero`: a heard coin of reach 0 asks no query and still leaves doom, so the bound counts
  the heard coins and not the table queries.
- `SameSite`: two heard coins at one site with no message between them. A key that determines
  the view's messages and nothing of its heard coins gives them one cell; the hypothesis
  `KeyedTable.Determines` separates them.
-/


namespace ZkcFormalTests.Transfer
open ZkcFormal.Transfer
open Zkc.Core OracleComp OracleSpec ZkcFormal.Written ZkcFormal.ProbabilisticProcess
open ZkcFormal.Written.FiniteModel
open scoped ENNReal


namespace ReachZero
open Toy

/-- Hear one coin and return when it is `0`. -/
abbrev verifierZ (_ : Unit) : Program M0 Unit :=
  .call (.own (.coin law0) [1] (occ 1) [] .nil (.fin 4)) fun c =>
    if c = 0 then .done () else .halt .undefined

/-- A law that always draws `0`, as a uniform code of one value read by a function. -/
noncomputable def drawsZ : LawDraws M0
  | _, [], _, .fin (_ + 1) => some ((fun _ : Fin 1 => (0 : ℕ)) <$> ($ᵗ (Fin 1)))
  | _, _, _, _ => none

/-- A decoding of reach 0: read nothing, give `0`. -/
def decZ : Decoding M0 (Fin 4) where
  reader _ _ τ := match τ with
    | .fin _ => .done 0
    | _ => .stop
  reach _ := 0
  within _ _ τ := by cases τ <;> first | exact .stop 0 | exact .done 0 _

noncomputable def tableZ : KeyedTable M0 Unit decZ where
  Key := Unit × List (Shape M0) × Site
  decEq := Classical.decEq _
  key ins view s := (ins, view.map Seen.shape, s)
  site key := key.2.2
  site_key _ _ _ := rfl

theorem tableZ_determines : tableZ.Determines := by
  intro ins ins' view view' s s' h
  simp only [tableZ, Prod.mk.injEq] at h
  exact ⟨Subsingleton.elim _ _, h.2⟩

inductive DoomedZ : Unit → Program M0 Unit → Prop
  | start : DoomedZ () (verifierZ ())

/-- The judgment: the coin leaves doom with probability at most `1`. -/
noncomputable def judgmentZ :
    RoundByRound M0 verifierZ drawsZ (fun _ => True) (fun _ _ => False) (fun _ => 1) (fun _ => 0) where
  doomed := DoomedZ
  start ins _ := by cases ins; exact .start
  kept ins op k d coin reply _ := by cases d; simp [isCoin] at coin
  coin ins law hearers at_ operands payload τ k d := by
    cases d
    exact ⟨_, rfl, by simp⟩
  ended ins out d := by cases d

theorem ratioZ :
    (letI := SampleableType.ofFintype (Fin 4); HeardRatio decZ drawsZ (fun _ => 0) verifierZ) := by
  intro ins law hearers at_ operands payload τ someone asks
  cases asks with
  | here _ =>
      refine ⟨_, rfl, fun value => ?_⟩
      simp [decZ, Reader.sample]
      split_ifs <;> simp
  | later _ _ c rest =>
      by_cases h : c = 0 <;> simp only [h, ite_true, ite_false] at rest <;> cases rest

theorem heardZ (ins : Unit) : HeardAtMost 1 (verifierZ ins) :=
  .counted 0 _ rfl _ fun c => by
    by_cases h : c = 0 <;> simp only [h, ite_true, ite_false] <;>
      first | exact .done _ _ | exact .halt _ _

theorem unheardZ (ins : Unit) : UnheardWithin (fun _ => (0 : ℝ≥0∞)) 0 (verifierZ ins) :=
  .other _ rfl _ fun c => by
    by_cases h : c = 0 <;> simp only [h, ite_true, ite_false]
    · exact .done ()
    · exact .halt .undefined

theorem uniformZ : UniformLaws drawsZ := by
  intro law operands payload τ draw drawn
  unfold drawsZ at drawn
  split at drawn
  · exact ⟨Fin 1, inferInstance, _, (Option.some.inj drawn).symm⟩
  · cases drawn

/-- The game against the adversary that gives nothing: the verifier returns, with no query. -/
theorem gameZ :
    game tableZ drawsZ verifierZ (pure ((), [])) = pure ((), some (.inl ())) := by
  simp only [game, gameOver, runVerifier, pure_bind]
  rw [runFrom_call]
  rfl

/-- **Control: a heard coin of reach 0 is charged.** It reads no code and asks no query; its
law draws `0` always, so its reader is within ratio `1` of the law and the judgment holds with
heard error `1`. The adversary that asks nothing wins with probability `1`: every bound of this
instance is at least `1` at `Q = 0`. A count of the verifier's table queries (`0` here) in
place of its heard coins (`1`) would give the bound `0`. -/
theorem bound_at_least_one (ε : ℕ → ℝ≥0∞)
    (sound : Sound tableZ drawsZ verifierZ (fun _ => True) (fun _ => True) (fun _ _ => False) ε) :
    1 ≤ ε 0 := by
  have bound := sound 0 (pure ((), [])) trivial
  rw [gameZ] at bound
  simpa [randomOracleLoggedRun, Wins] using bound

/-- The heard coins of the instance are not within `0`. -/
theorem not_heardAtMost_zero : ¬ HeardAtMost 0 (verifierZ ()) := fun within => by
  obtain ⟨m, fits, _⟩ := within.of_call
  simp [isHeard] at fits

/-- **All hypotheses of the transfer hold of the instance together**, with `k = 1` and
`error = 1`: the statement gives the bound `(Q + 1) · 1`, which is above `1`. -/
theorem sound_of_transferByCoins (transfer : TransferByCoins M0 verifierZ) :
    Sound tableZ drawsZ verifierZ (fun _ => True) (fun _ => True) (fun _ _ => False)
      fun Q => (Q + 1 : ℕ) * 1 + 0 :=
  transfer (Fin 4) decZ tableZ drawsZ (fun _ => True) (fun _ => True) (fun _ _ => False)
    (fun _ => 1) (fun _ => 0) (fun _ => 0) 1 0 1 tableZ_determines judgmentZ ratioZ
    (fun _ => by simp) heardZ unheardZ uniformZ

end ReachZero

/-! ## Control: two heard coins at one site with no message between them -/

namespace SameSite
open Toy

/-- Two occurrences of one coin under a loop: iterations 0 and 1. -/
def occA : Occurrence := ⟨[.iteration ⟨9⟩ 0], ⟨1⟩⟩
def occB : Occurrence := ⟨[.iteration ⟨9⟩ 1], ⟨1⟩⟩

/-- A site under a loop stands for every occurrence: the two occurrences have one site. -/
theorem same_site : occA.site = occB.site := rfl

/-- After both coins: return when they are equal. -/
abbrev afterTwo (c₁ c₂ : ℕ) : Program M0 Unit := if c₁ = c₂ then .done () else .halt .undefined

/-- The second coin. -/
abbrev secondCoin (c₁ : ℕ) : Program M0 Unit :=
  .call (.own (.coin law0) [1] occB [] .nil (.fin 4)) fun c₂ => afterTwo c₁ c₂

/-- **The verifier**: hear two coins at one site, with no message between them; return only
when they are equal. -/
abbrev verifierT (_ : Unit) : Program M0 Unit :=
  .call (.own (.coin law0) [1] occA [] .nil (.fin 4)) fun c₁ => secondCoin c₁

inductive DoomedT : Unit → Program M0 Unit → Prop
  | start : DoomedT () (verifierT ())
  | first (c₁ : ℕ) : DoomedT () (secondCoin c₁)
  | halted : DoomedT () (.halt .undefined)

/-- **The judgment gives `1/4`**: the first coin keeps doom; the second leaves it only when it
equals the first, with probability at most `1/4` under the law. -/
noncomputable def judgmentT :
    RoundByRound M0 verifierT draws (fun _ => True) (fun _ _ => False)
      (fun _ => 1 / 4) (fun _ => 1 / 4) where
  doomed := DoomedT
  start ins _ := by cases ins; exact .start
  kept ins op k d coin reply _ := by cases d <;> simp [isCoin] at coin
  coin ins law hearers at_ operands payload τ k d := by
    cases d with
    | start =>
        refine ⟨_, rfl, ?_⟩
        refine le_trans (le_of_eq ?_) zero_le
        exact (prEvent_eq_zero_iff _ _).2 fun c₁ _ escaped => escaped (.first c₁)
    | first c₁ =>
        refine ⟨_, rfl, ?_⟩
        simp only [List.cons_ne_nil, ite_false]
        refine le_trans (prEvent_mono _ _ _ fun c₂ escaped => ?_) (position_eq_le c₁)
        by_contra differ
        apply escaped
        simp only [afterTwo, Ne.symm differ, ite_false]
        exact .halted
  ended ins out d := by cases d

/-- **A weaker table**: the key is the statement, the view's messages and the site. -/
noncomputable def tableW : KeyedTable M0 Unit dec0 where
  Key := Unit × List (Site × (τ : Standard.Ty) × M0.Val τ) × Site
  decEq := Classical.decEq _
  key ins view s := (ins, messagesOf M0 view, s)
  site key := key.2.2
  site_key _ _ _ := rfl

theorem tableW_determinesMessages : tableW.DeterminesMessages := by
  intro ins ins' view view' s s' h
  simp only [tableW, Prod.mk.injEq] at h
  exact ⟨Subsingleton.elim _ _, h.2⟩

/-- **Under the weaker hypothesis the two coins share one key**, so one cell: the second coin's
key (after the first coin joined the view) is the first coin's. -/
theorem tableW_shares (c₁ : ℕ) (read : List (Fin 4)) :
    tableW.key () [] occA.site = tableW.key () [.coin occA.site (.fin 4) c₁ read] occB.site :=
  rfl

/-- And one reader at both occurrences: on one cell they give one value. -/
theorem shared_reads (codes : List (Fin 4)) :
    (dec0.reader occA law0 (.fin 4)).runOn codes = (dec0.reader occB law0 (.fin 4)).runOn codes :=
  rfl

/-- **Under the corrected hypothesis the two coins have different keys**, in any table: the
view's skeleton after the first coin is not the empty one. -/
theorem determines_separates {V : Vocabulary} {M : Model V} {Ins Code : Type}
    {dec : Decoding M Code} (T : KeyedTable M Ins dec) (determines : T.Determines) (ins : Ins)
    (s s' : Site) (τ : V.Ty) (value : M.Val τ) (read : List Code) :
    T.key ins [] s ≠ T.key ins [.coin s τ value read] s' := by
  intro same
  have := (determines _ _ _ _ _ _ same).2.1
  simp at this

/-- The weaker table does not meet the corrected hypothesis. -/
theorem tableW_not_determines : ¬ tableW.Determines := fun determines =>
  determines_separates tableW determines () occA.site occB.site (.fin 4) 0 []
    (tableW_shares 0 [])

end SameSite

end ZkcFormalTests.Transfer
