module

public import ZkcFormal.Transfer.Resample

@[expose] public section

/-!
The transfer holds of every family of processes (`transferByCoins`).

The proof's game has a cell for every coin (`Cells`), and gives every event of the returned
value (the claim and what the verifier returned; not the log) the probability that the
statement's game gives it. A winning run against a fixed table has a bad key in its log (`Bad`); a
cell drawn again makes its key bad with probability at most the key's cost (`Resample`); the
costs along every path are at most the bound (`Charge`). The library's bound of a bad event by
a worst-case charge concludes (`sound_of_bad`).

A heard coin of reach 0 has no key. It keeps doom when the bound is below `1`
(`zeroKeeps`): its reader gives one value, which the ratio makes likely under the law, and the
judgment makes a value that leaves doom unlikely. When the bound is at least `1` it says
nothing.
-/


namespace ZkcFormal.Transfer
open Zkc.Core OracleComp OracleSpec ZkcFormal.Written ZkcFormal.ProbabilisticProcess
open scoped ENNReal

variable {V : Vocabulary} {M : Model V}

/-- A process that asks a heard coin has at least one heard coin along some path. -/
theorem one_le_of_asks_heard {A : Type} {p : Program M A} {op : ROp M} (asks : Asks op p) :
    ∀ {n : ℕ}, HeardAtMost n p → isHeard op = true → 1 ≤ n := by
  induction asks with
  | here k =>
    intro n within heard
    obtain ⟨m, fits, -⟩ := within.of_call
    rw [ite_eq_left heard] at fits
    omega
  | later op' k reply rest ih =>
    intro n within heard
    obtain ⟨m, fits, each⟩ := within.of_call
    have := ih (each reply) heard
    split at fits <;> omega

variable {Ins : Type} {Code : Type} [Fintype Code] [Nonempty Code] {dec : Decoding M Code}
  {draws : LawDraws M} {T : KeyedTable M Ins dec} {Out : Type} {verifier : Ins → Program M Out}
  {rejected : Ins → Prop} {lost : Ins → Out → Prop} {heard unheard : Occurrence → ℝ≥0∞}

/-- **A heard coin of reach 0 keeps doom**, unless the bound is at least `1` with a heard coin
counted. -/
theorem zeroKeeps (judgment : RoundByRound M verifier draws rejected lost heard unheard)
    {δ : Occurrence → ℝ≥0∞} {error : ℝ≥0∞} {k : ℕ}
    (ratio : (letI := SampleableType.ofFintype Code; HeardRatio dec draws δ verifier))
    (above : ∀ at_, heard at_ * (1 + δ at_) ≤ error)
    (heardAtMost : ∀ ins, HeardAtMost k (verifier ins)) (small : ¬ (1 ≤ error ∧ 1 ≤ k)) :
    ZeroKeeps dec judgment := by
  intro ins law hearers at_ operands payload τ rest value someone reach asks doomed run
  by_contra left
  apply small
  refine ⟨?_, one_le_of_asks_heard asks (heardAtMost ins) ?_⟩
  · obtain ⟨draw, has, each⟩ := ratio ins law hearers at_ operands payload τ someone asks
    obtain ⟨draw', has', le⟩ := judgment.coin ins law hearers at_ operands payload τ rest doomed
    cases Option.some.inj (has.symm.trans has')
    rw [ite_eq_right someone] at le
    have within : (dec.reader at_ law τ).Within 0 := reach ▸ dec.within at_ law τ
    have one := each value
    rw [@Reader.sample_of_within_zero _ _ (SampleableType.ofFintype Code) _ within, run] at one
    have least : (1 : ℝ≥0∞) ≤ (1 + δ at_) * Pr{let drawn ← draw}[drawn = value] := by
      simpa using one
    calc (1 : ℝ≥0∞) ≤ (1 + δ at_) * Pr{let drawn ← draw}[drawn = value] := least
      _ ≤ (1 + δ at_) * Pr{let drawn ← draw}[¬ judgment.doomed ins (rest drawn)] := by
          gcongr
          exact prEvent_mono _ _ _ fun drawn same => same ▸ left
      _ ≤ (1 + δ at_) * heard at_ := by gcongr
      _ ≤ error := by rw [mul_comm]; exact above at_
  · cases hearers with
    | nil => exact absurd rfl someone
    | cons _ _ => rfl

variable (M) in
/-- **The transfer holds of every family of processes.** -/
theorem transferByCoins (verifier : Ins → Program M Out) : TransferByCoins M verifier := by
  intro Code _ _ dec T draws valid rejected lost heard unheard δ error unheardError k determines
    judgment ratio above heardAtMost within uniform
  obtain ⟨codes⟩ := uniform.codes
  by_cases large : 1 ≤ error ∧ 1 ≤ k
  · intro Q adversary asks
    refine le_trans (prEvent_le_one _) ?_
    calc (1 : ℝ≥0∞) = 1 * 1 := (one_mul 1).symm
      _ ≤ ((Q + k : ℕ) : ℝ≥0∞) * error :=
          mul_le_mul' (by exact_mod_cast (by omega : 1 ≤ Q + k)) large.1
      _ ≤ ((Q + k : ℕ) : ℝ≥0∞) * error + unheardError := le_self_add
  · exact sound_of_bad T codes verifier valid rejected lost _ (Bad T codes judgment)
      (cellCost T unheard error)
      (fun Q adversary asks =>
        cellGame_charge T codes verifier unheard error unheardError k heardAtMost within Q
          adversary asks)
      (fun adversary g z hz wins =>
        cellGame_trace T codes judgment (zeroKeeps judgment ratio above heardAtMost large) valid
          adversary g z hz wins)
      (fun key g => prEvent_bad_update determines judgment ratio above key g)

end ZkcFormal.Transfer
