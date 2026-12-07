module

public import ZkcFormal.Transfer.Cells

@[expose] public section

/-!
The reduction. Soundness of the statement's game follows from three facts about the proof's
game, whose table holds both families of cells: a worst-case bound of the charge, a bad key in
the log of every winning run against a fixed table, and the probability that a resampled cell
is bad. The three are the hypotheses of the library's bound
(`OracleComp.prEvent_randomOracle_le_of_worstCaseCostBound`); what this file adds is that the
bound of the proof's game is a bound of the statement's (`prEvent_game_eq_cellGame`).
-/


namespace ZkcFormal.Transfer
open Zkc.Core OracleComp OracleSpec ZkcFormal.Written ZkcFormal.ProbabilisticProcess
open scoped ENNReal

variable {V : Vocabulary} {M : Model V} {Ins : Type} {Code : Type} [Fintype Code] [Nonempty Code]
  {dec : Decoding M Code} {draws : LawDraws M} (T : KeyedTable M Ins dec) {Out : Type}

/-- A table of the proof's game: a cell at every key of both families. -/
abbrev CellTable (codes : LawCodes draws) : Type :=
  ∀ key : T.Key ⊕ PKey Ins Code draws,
    Sum.elim T.Cell (PCell (Ins := Ins) (Code := Code) codes) key

/-- **Soundness from a bad event of the proof's game.** -/
theorem sound_of_bad (codes : LawCodes draws) (verifier : Ins → Program M Out)
    (valid rejected : Ins → Prop) (lost : Ins → Out → Prop) (ε : ℕ → ℝ≥0∞)
    (bad : T.Key ⊕ PKey Ins Code draws → CellTable T codes → Prop)
    (cost : T.Key ⊕ PKey Ins Code draws → ℝ≥0∞)
    (bound : ∀ (Q : ℕ) (adversary : OracleComp T.spec (Claim M Ins)),
      IsQueryBoundP adversary (·.isRight) Q →
        WorstCaseCostBound (cellGame T codes verifier adversary)
          ⟨Sum.elim (fun _ => 0) cost⟩ (ε Q))
    (trace : ∀ (adversary : OracleComp T.spec (Claim M Ins)) (g : CellTable T codes) z,
      z ∈ support (fixedTableLoggedRun (cellGame T codes verifier adversary) g ∅) →
        Wins valid rejected lost z.1.1 → ∃ key ∈ freshKeysOfLog z.1.2, bad key g)
    (resampled : ∀ key (g : CellTable T codes),
      Pr{let u ← $ᵗ (Sum.elim T.Cell (PCell (Ins := Ins) (Code := Code) codes) key)}[
        bad key (Function.update g key u)] ≤ cost key) :
    Sound T draws verifier valid rejected lost ε := by
  intro Q adversary within
  rw [prEvent_game_eq_cellGame T codes]
  exact prEvent_randomOracle_le_of_worstCaseCostBound _ _ bad cost _
    (bound Q adversary within) (trace adversary) resampled

end ZkcFormal.Transfer
