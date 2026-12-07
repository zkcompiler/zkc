module

public import ZkcFormal.Transfer.Cells
public import VCVio.OracleComp.QueryTracking.CostModel.Simulation

@[expose] public section

/-!
The charge of the proof's game. A query of the table at a heard coin's key costs one number
(`error`); a cell of a coin that nobody hears costs that coin's error at its occurrence; a
uniform choice costs nothing. Along every path the charge is at most
`(Q + k) · error + unheardError`: the adversary asks the table `Q` times at most, the verifier
asks it once at most at each of at most `k` heard coins, and its private coins' errors are
within `unheardError`.
-/


namespace ZkcFormal.Transfer
open Zkc.Core OracleComp OracleSpec ZkcFormal.Written ZkcFormal.ProbabilisticProcess
open scoped ENNReal

variable {V : Vocabulary} {M : Model V}

/-! ## What the two counts say of a call -/

theorem CountedAtMost.of_call {counts : ROp M → Bool} {A : Type} {n : ℕ} {op : ROp M}
    {k : (RSig M).Reply op → Program M A} (within : CountedAtMost counts n (.call op k)) :
    ∃ m, (if counts op then m + 1 else m) ≤ n ∧ ∀ reply, CountedAtMost counts m (k reply) := by
  generalize at_call : (Process.call op k : Program M A) = p at within
  induction within with
  | done n a => cases at_call
  | halt n why => cases at_call
  | counted n op' is k' rest _ =>
    cases at_call
    exact ⟨n, by simp [is], rest⟩
  | other n op' not k' rest _ =>
    cases at_call
    exact ⟨n, by simp [not], rest⟩
  | more le _ ih =>
    obtain ⟨m, fits, rest⟩ := ih at_call
    exact ⟨m, fits.trans le, rest⟩

/-- The error of an effect as a coin that nobody hears: its occurrence's, and nothing for any
other effect. -/
def unheardCost (unheard : Occurrence → ℝ≥0∞) : ROp M → ℝ≥0∞
  | .own (.coin _) [] at_ _ _ _ => unheard at_
  | _ => 0

theorem UnheardWithin.of_call {unheard : Occurrence → ℝ≥0∞} {A : Type} {c : ℝ≥0∞} {op : ROp M}
    {k : (RSig M).Reply op → Program M A} (within : UnheardWithin unheard c (.call op k)) :
    ∃ c', unheardCost unheard op + c' ≤ c ∧ ∀ reply, UnheardWithin unheard c' (k reply) := by
  generalize at_call : (Process.call op k : Program M A) = p at within
  induction within with
  | done a => cases at_call
  | halt why => cases at_call
  | unheard law at_ operands payload τ k' rest _ =>
    cases at_call
    exact ⟨_, le_refl _, rest⟩
  | other op' not k' rest _ =>
    cases at_call
    refine ⟨_, ?_, rest⟩
    rcases op with ⟨⟩ | ⟨⟩ | ⟨⟨law⟩ | ⟨⟩, _ | ⟨⟩⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
      simp_all [unheardCost, isUnheard]
  | more le _ ih =>
    obtain ⟨c', fits, rest⟩ := ih at_call
    exact ⟨c', fits.trans le, rest⟩

/-! ## The charge -/

variable {Ins : Type} {Code : Type} [Fintype Code] [Nonempty Code] {dec : Decoding M Code}
  {draws : LawDraws M} (T : KeyedTable M Ins dec) {Out : Type}

/-- The cost of a key of the proof's game: one number at a heard coin's key, the coin's error at
the key of a coin that nobody hears. -/
def cellCost (unheard : Occurrence → ℝ≥0∞) (error : ℝ≥0∞) :
    T.Key ⊕ PKey Ins Code draws → ℝ≥0∞
  | .inl _ => error
  | .inr key => unheard key.at_

/-- The charge of the proof's game: nothing for a uniform choice, its key's cost for a cell. -/
abbrev cellCharge (codes : LawCodes draws) (unheard : Occurrence → ℝ≥0∞) (error : ℝ≥0∞) :
    CostModel (cellSpec T codes) ℝ≥0∞ :=
  ⟨Sum.elim (fun _ => 0) (cellCost T unheard error)⟩

omit [Fintype Code] [Nonempty Code] in
/-- A step is charged its effect's cost at most. -/
theorem step_charge (codes : LawCodes draws) (unheard : Occurrence → ℝ≥0∞) (error : ℝ≥0∞)
    (ins : Ins) (op : ROp M) (s : Feed M Code) :
    WorstCaseCostBound (step (cellArms T codes) ins op s) (cellCharge T codes unheard error)
      ((if isHeard op then error else 0) + unheardCost unheard op) := by
  rcases op with ⟨⟩ | ⟨⟩ | ⟨⟨law⟩ | ⟨⟩, _ | ⟨⟩⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ <;> simp only [step]
  · simp
  · (repeat' split) <;> simp
  · rw [worstCaseCostBound_map_iff]
    simp only [cellArms]
    split
    · rw [worstCaseCostBound_map_iff]
      exact (worstCaseCostBound_query _ _).mono (by simp [isHeard, unheardCost, cellCost])
    · simp
  · refine (WorstCaseCostBound.bind (A := error) (B := 0) ?_ fun codes => ?_).mono
      (by simp [isHeard, unheardCost])
    · unfold codesAt
      split
      · simp
      · rw [worstCaseCostBound_map_iff]
        exact (worstCaseCostBound_query _ _).mono (le_refl _)
    · split <;> simp
  all_goals simp

omit [Fintype Code] [Nonempty Code] in
/-- **A run is charged its heard coins' queries and its private coins' errors at most.** -/
theorem runFrom_charge (codes : LawCodes draws) (unheard : Occurrence → ℝ≥0∞) (error : ℝ≥0∞)
    (ins : Ins) {A : Type} (p : Program M A) :
    ∀ (n : ℕ) (c : ℝ≥0∞) (s : Feed M Code), HeardAtMost n p → UnheardWithin unheard c p →
      WorstCaseCostBound (runFrom (cellArms T codes) ins p s) (cellCharge T codes unheard error)
        (n * error + c) := by
  induction p with
  | done a => intro n c s _ _; rw [runFrom_done]; simp
  | halt why => intro n c s _ _; rw [runFrom_halt]; simp
  | call op k ih =>
    intro n c s heard within
    obtain ⟨m, fits, rest⟩ := heard.of_call
    obtain ⟨c', fits', rest'⟩ := within.of_call
    rw [runFrom_call]
    refine (WorstCaseCostBound.bind (B := m * error + c')
      (step_charge T codes unheard error ins op s) fun o => ?_).mono ?_
    · cases o with
      | none => simp
      | some x => exact ih x.1 m c' x.2 (rest x.1) (rest' x.1)
    · have queries : (if isHeard op then error else 0) + m * error ≤ n * error := by
        cases h : isHeard op <;>
          simp only [h, ite_true, ite_false, Bool.false_eq_true] at fits ⊢
        · rw [zero_add]; gcongr
        · calc error + m * error = ((m + 1 : ℕ) : ℝ≥0∞) * error := by push_cast; ring
            _ ≤ n * error := by gcongr
      calc (if isHeard op then error else 0) + unheardCost unheard op + (m * error + c')
          = ((if isHeard op then error else 0) + m * error) + (unheardCost unheard op + c') := by
            ring
        _ ≤ n * error + c := add_le_add queries fits'

omit [Fintype Code] [Nonempty Code] in
/-- The adversary inside the proof's game is charged its table queries at most. -/
theorem intoCells_charge (codes : LawCodes draws) (unheard : Occurrence → ℝ≥0∞) (error : ℝ≥0∞)
    {A : Type} (program : OracleComp T.spec A) :
    ∀ Q : ℕ, IsQueryBoundP program (·.isRight) Q →
      WorstCaseCostBound (simulateQ (intoCells T codes) program)
        (cellCharge T codes unheard error) (Q * error) := by
  induction program using OracleComp.inductionOn with
  | pure x => intro Q _; simp
  | query_bind q next ih =>
    intro Q within
    rw [isQueryBoundP_query_bind_iff] at within
    rw [simulateQ_query_bind]
    rcases q with n | key
    · refine (WorstCaseCostBound.bind (A := 0) (worstCaseCostBound_query _ _)
        fun u => ih u Q (by simpa using within.2 u)).mono (by simp)
    · have positive : 0 < Q := by simpa using within.1
      refine (WorstCaseCostBound.bind (A := error) (worstCaseCostBound_query _ _)
        fun u => ih u (Q - 1) (by simpa using within.2 u)).mono (le_of_eq ?_)
      calc error + ((Q - 1 : ℕ) : ℝ≥0∞) * error = ((Q - 1 + 1 : ℕ) : ℝ≥0∞) * error := by
            push_cast; ring
        _ = Q * error := by rw [Nat.sub_add_cancel positive]

omit [Fintype Code] [Nonempty Code] in
/-- **The charge of the proof's game** is at most `(Q + k) · error + unheardError` along every
path. -/
theorem cellGame_charge (codes : LawCodes draws) (verifier : Ins → Program M Out)
    (unheard : Occurrence → ℝ≥0∞) (error unheardError : ℝ≥0∞) (k : ℕ)
    (heard : ∀ ins, HeardAtMost k (verifier ins))
    (within : ∀ ins, UnheardWithin unheard unheardError (verifier ins))
    (Q : ℕ) (adversary : OracleComp T.spec (Claim M Ins))
    (asks : IsQueryBoundP adversary (·.isRight) Q) :
    WorstCaseCostBound (cellGame T codes verifier adversary) (cellCharge T codes unheard error)
      ((Q + k : ℕ) * error + unheardError) := by
  refine (WorstCaseCostBound.bind (B := k * error + unheardError)
    (intoCells_charge T codes unheard error adversary Q asks) fun claim => ?_).mono ?_
  · refine (WorstCaseCostBound.bind (A := k * error + unheardError) (B := 0) ?_
      fun _ => by simp).mono (by simp)
    rw [runVerifier, worstCaseCostBound_map_iff]
    exact runFrom_charge T codes unheard error claim.1 _ k unheardError _ (heard _) (within _)
  · push_cast
    rw [add_mul, add_assoc]

end ZkcFormal.Transfer
