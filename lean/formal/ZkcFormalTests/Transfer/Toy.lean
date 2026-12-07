import ZkcFormal.Transfer.Statement

/-!
Two instances of the transfer's hypotheses, over the standard model.

- `Toy`: a message, a coin that the prover hears, then a coin that nobody hears; the ending
  reads all three.
- `Mixed`: a coin that nobody hears **before** a coin that the prover hears, and an ending that
  compares the two. The heard coin's doom depends on the private coin's value, which is what a
  bad event of a key and the table alone cannot say unless the private coin is in the table.
-/


namespace ZkcFormalTests.Transfer
open ZkcFormal.Transfer
open Zkc.Core OracleComp OracleSpec ZkcFormal.Written ZkcFormal.ProbabilisticProcess
open scoped ENNReal

namespace Toy
open ZkcFormal.Written.FiniteModel

/-- The model of the instance: the standard model over the two-element field. -/
abbrev M0 : Model Standard := model

/-- An occurrence at the top, by its key. -/
def occ (n : ℕ) : Occurrence := ⟨[], ⟨n⟩⟩

/-- The uniform law. -/
def law0 : Standard.LawKey := .uniform (.fin 4)

/-- After both coins: return when the heard coin is the message or the private coin is `0`. -/
abbrev stage3 (x c u : ℕ) : Program M0 Unit :=
  if c = x ∨ u = 0 then .done () else .halt .undefined

/-- The coin that nobody hears. -/
abbrev stage2 (x c : ℕ) : Program M0 Unit :=
  .call (.own (.coin law0) [] (occ 2) [] .nil (.fin 4)) fun u => stage3 x c u

/-- The coin that the prover hears. -/
abbrev stage1 (x : ℕ) : Program M0 Unit :=
  .call (.own (.coin law0) [1] (occ 1) [] .nil (.fin 4)) fun c => stage2 x c

/-- **The verifier**: get one value below 4, hear one coin, draw one coin that nobody hears,
return or stop by a comparison. -/
abbrev verifier (_ : Unit) : Program M0 Unit :=
  .call (.get .message 1 (occ 0) (.fin 4)) fun x => stage1 x

/-- The samplers: a uniform position below `n + 1` at `fin (n + 1)`. -/
noncomputable def draws : LawDraws M0
  | _, [], _, .fin (n + 1) => some ((fun i : Fin (n + 1) => (i.val : ℕ)) <$> ($ᵗ (Fin (n + 1))))
  | _, _, _, _ => none

/-- The decoding: one code of `Fin 4`, read as its number, at every type `fin n`. -/
def dec0 : Decoding M0 (Fin 4) where
  reader _ _ τ := match τ with
    | .fin _ => .read fun c => .done c.val
    | _ => .stop
  reach _ := 1
  within _ _ τ := by
    cases τ <;> first | exact .stop 1 | exact .read 0 _ fun c => .done 0 _

/-- The table: a key is the statement, the view's skeleton and the site. -/
noncomputable def table0 : KeyedTable M0 Unit dec0 where
  Key := Unit × List (Shape M0) × Site
  decEq := Classical.decEq _
  key ins view s := (ins, view.map Seen.shape, s)
  site key := key.2.2
  site_key _ _ _ := rfl

theorem table0_determines : table0.Determines := by
  intro ins ins' view view' s s' h
  simp only [table0, Prod.mk.injEq] at h
  exact ⟨Subsingleton.elim _ _, h.2⟩

/-- The heard coins along every path: one. -/
theorem toy_heard (ins : Unit) : HeardAtMost 1 (verifier ins) :=
  .other 1 _ rfl _ fun x => .counted 0 _ rfl _ fun c => .other 0 _ rfl _ fun u => by
    by_cases h : c = x ∨ u = 0 <;> simp only [stage3, h, ite_true, ite_false] <;> constructor!

/-- The doomed states of the instance, one constructor by program point. -/
inductive Doomed : Unit → Program M0 Unit → Prop
  | start : Doomed () (verifier ())
  | got (x : ℕ) : Doomed () (stage1 x)
  | heard (x c : ℕ) (differ : c ≠ x) : Doomed () (stage2 x c)
  | halted : Doomed () (.halt .undefined)

/-- A uniform position below 4 is one number with probability at most `1 / 4`. -/
theorem position_eq_le (x : ℕ) :
    Pr{let v ← (fun i : Fin 4 => (i.val : ℕ)) <$> ($ᵗ (Fin 4))}[v = x] ≤ 1 / 4 := by
  rw [prEvent_map]
  refine (SampleableType.prEvent_uniformSample_apply_eq_le Fin.val_injective x).trans (le_of_eq ?_)
  simp

/-- **The judgment of the instance**: heard error `1/4`, private error `1/4`. -/
noncomputable def toy_judgment :
    RoundByRound M0 verifier draws (fun _ => True) (fun _ _ => False)
      (fun _ => 1 / 4) (fun _ => 1 / 4) where
  doomed := Doomed
  start ins _ := by cases ins; exact .start
  kept ins op k d coin reply _ := by
    cases d with
    | start => exact .got reply
    | got x => simp [isCoin] at coin
    | heard x c _ => simp [isCoin] at coin
  coin ins law hearers at_ operands payload τ k d := by
    cases d with
    | got x =>
        refine ⟨_, rfl, ?_⟩
        simp only [List.cons_ne_nil, ite_false]
        refine le_trans (prEvent_mono _ _ _ fun c escaped => ?_) (position_eq_le x)
        by_contra differ
        exact escaped (.heard x c differ)
    | heard x c differ =>
        refine ⟨_, rfl, ?_⟩
        simp only [ite_true]
        refine le_trans (prEvent_mono _ _ _ fun u escaped => ?_) (position_eq_le 0)
        by_contra nonzero
        apply escaped
        have : ¬ (c = x ∨ u = 0) := not_or.2 ⟨differ, nonzero⟩
        simp only [stage3, this, ite_false]
        exact .halted
  ended ins out d := by cases d

/-- **The ratio of the instance's heard coin**: its reader is its law (`δ = 0`). -/
theorem toy_ratio :
    (letI := SampleableType.ofFintype (Fin 4); HeardRatio dec0 draws (fun _ => 0) verifier) := by
  intro ins law hearers at_ operands payload τ someone asks
  cases asks with
  | later _ _ x rest =>
    cases rest with
    | here _ =>
        refine ⟨_, rfl, fun value => ?_⟩
        simp [dec0, Reader.sample]
    | later _ _ c rest =>
        cases rest with
        | here _ => exact absurd rfl someone
        | later _ _ u rest =>
            by_cases h : c = x ∨ u = 0 <;> simp only [stage3, h, ite_true, ite_false] at rest <;>
              cases rest

/-- The private coin's error along every path: `1/4`. -/
theorem toy_unheard (ins : Unit) : UnheardWithin (fun _ => (1 / 4 : ℝ≥0∞)) (1 / 4) (verifier ins) :=
  .other _ rfl _ fun x => .other _ rfl _ fun c =>
    .more (by simp) (.unheard (c := 0) law0 (occ 2) [] .nil (.fin 4) _ fun u => by
      by_cases h : c = x ∨ u = 0 <;> simp only [stage3, h, ite_true, ite_false]
      · exact .done ()
      · exact .halt .undefined)

/-- Each law of the instance is a uniform position. -/
theorem toy_uniform : UniformLaws draws := by
  intro law operands payload τ draw drawn
  unfold draws at drawn
  split at drawn
  next n => exact ⟨Fin (n + 1), inferInstance, _, (Option.some.inj drawn).symm⟩
  · cases drawn

/-- **All hypotheses of the transfer hold of the instance together**, with `δ = 0`,
`error = 1/4`, `k = 1`, `unheardError = 1/4`: the statement gives the soundness of the instance
with `(Q + 1) / 4 + 1 / 4`. -/
theorem toy_sound_of_transferByCoins (transfer : TransferByCoins M0 verifier) :
    Sound table0 draws verifier (fun _ => True) (fun _ => True) (fun _ _ => False)
      fun Q => (Q + 1 : ℕ) * (1 / 4) + 1 / 4 :=
  transfer (Fin 4) dec0 table0 draws (fun _ => True) (fun _ => True) (fun _ _ => False)
    (fun _ => 1 / 4) (fun _ => 1 / 4) (fun _ => 0) (1 / 4) (1 / 4) 1
    table0_determines toy_judgment toy_ratio (fun _ => by simp) toy_heard toy_unheard toy_uniform

end Toy

namespace Mixed
open Toy ZkcFormal.Written.FiniteModel

/-- After both coins: return when the heard coin is the private coin. -/
abbrev stage2 (u c : ℕ) : Program M0 Unit :=
  if c = u then .done () else .halt .undefined

/-- The coin that the prover hears. -/
abbrev stage1 (u : ℕ) : Program M0 Unit :=
  .call (.own (.coin law0) [1] (occ 1) [] .nil (.fin 4)) fun c => stage2 u c

/-- **The verifier**: draw one coin that nobody hears, hear one coin, return when they are
equal. -/
abbrev verifier (_ : Unit) : Program M0 Unit :=
  .call (.own (.coin law0) [] (occ 0) [] .nil (.fin 4)) fun u => stage1 u

/-- The doomed states, one constructor by program point. -/
inductive Doomed : Unit → Program M0 Unit → Prop
  | start : Doomed () (verifier ())
  | drawn (u : ℕ) : Doomed () (stage1 u)
  | halted : Doomed () (.halt .undefined)

/-- **The judgment**: heard error `1/4`, private error `0`. The heard coin's doom is by the
private coin's value. -/
noncomputable def judgment :
    RoundByRound M0 verifier draws (fun _ => True) (fun _ _ => False)
      (fun _ => 1 / 4) (fun _ => 0) where
  doomed := Doomed
  start ins _ := by cases ins; exact .start
  kept ins op k d coin reply _ := by
    cases d with
    | start => simp [isCoin] at coin
    | drawn u => simp [isCoin] at coin
  coin ins law hearers at_ operands payload τ k d := by
    cases d with
    | start =>
        refine ⟨_, rfl, ?_⟩
        simp only [ite_true]
        exact le_of_eq (prEvent_eq_zero_of_forall_not _ _ fun u escaped => escaped (.drawn u))
    | drawn u =>
        refine ⟨_, rfl, ?_⟩
        simp only [List.cons_ne_nil, ite_false]
        refine le_trans (prEvent_mono _ _ _ fun c escaped => ?_) (position_eq_le u)
        by_contra differ
        apply escaped
        simp only [stage2, differ, ite_false]
        exact .halted
  ended ins out d := by cases d

theorem ratio :
    (letI := SampleableType.ofFintype (Fin 4); HeardRatio dec0 draws (fun _ => 0) verifier) := by
  intro ins law hearers at_ operands payload τ someone asks
  cases asks with
  | here _ => exact absurd rfl someone
  | later _ _ u rest =>
    cases rest with
    | here _ =>
        refine ⟨_, rfl, fun value => ?_⟩
        simp [dec0, Reader.sample]
    | later _ _ c rest =>
        by_cases h : c = u <;> simp only [stage2, h, ite_true, ite_false] at rest <;> cases rest

theorem heard (ins : Unit) : HeardAtMost 1 (verifier ins) :=
  .other 1 _ rfl _ fun u => .counted 0 _ rfl _ fun c => by
    by_cases h : c = u <;> simp only [stage2, h, ite_true, ite_false] <;>
      first | exact .done _ _ | exact .halt _ _

theorem unheard (ins : Unit) : UnheardWithin (fun _ => (0 : ℝ≥0∞)) 0 (verifier ins) :=
  .more (by simp) (.unheard (c := 0) law0 (occ 0) [] .nil (.fin 4) _ fun u =>
    .other _ rfl _ fun c => by
      by_cases h : c = u <;> simp only [stage2, h, ite_true, ite_false]
      · exact .done ()
      · exact .halt .undefined)

/-- **All hypotheses of the transfer hold of this instance together**: the statement gives its
soundness with `(Q + 1) / 4`. -/
theorem sound_of_transferByCoins (transfer : TransferByCoins M0 verifier) :
    Sound table0 draws verifier (fun _ => True) (fun _ => True) (fun _ _ => False)
      fun Q => (Q + 1 : ℕ) * (1 / 4) + 0 :=
  transfer (Fin 4) dec0 table0 draws (fun _ => True) (fun _ => True) (fun _ _ => False)
    (fun _ => 1 / 4) (fun _ => 0) (fun _ => 0) (1 / 4) 0 1
    table0_determines judgment ratio (fun _ => by simp) heard unheard toy_uniform

end Mixed

end ZkcFormalTests.Transfer
