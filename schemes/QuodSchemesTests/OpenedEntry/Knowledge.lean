module

import QuodSchemes.OpenedEntry.Knowledge
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.OracleComp.EvalDist.Sum

/-! The controls of knowledge of the opened entry at the ideal game of its commitment. The bound
at the scheme's table is `QuodSchemes.OpenedEntry.Knowledge.knows_at_table`.

The extractor reads the commitment: at a path that starts with a commitment of the kind's label it
gives the vector of the payload, and at a path that starts with a plain value it gives none.

The error of a block is attained exactly at the ideal interaction: a player that commits zero,
zero, zero and five with the true claim is accepted, over the two positions and the natural
drawn, with three in four and one in `2 ^ 130`, the error of a block, and the vector that the
extractor reads is not in the relation. The vector of zeros with the true claim is in it. Under
the relation that some entry is zero, that player's vector would be in it, and its acceptance no
win.

The bound of soundness that knowledge gives is weaker than the record of soundness's own: at
every budget, the cells asked and one times the error of a block is above the same count at one
in the size.
-/

namespace QuodSchemesTests.OpenedEntry.Knowledge

open Demonstrandum Quod.Datum OracleSpec OracleComp
open QuodSchemes.OpenedEntry QuodSchemes.OpenedEntry.Protocol
open QuodSchemes.OpenedEntry.Evidence QuodSchemes.OpenedEntry.Relation
open QuodSchemes.OpenedEntry.Knowledge
open QuodSchemes.OpenedEntry (L)
open QuodSchemes.OpenedEntry.Stage (coins)

attribute [local instance] coins

/-- A vector of naturals as a payload of the kind: each entry at its position. -/
noncomputable def holding (entries : Nat → Nat) : PayloadOf L entriesLabel :=
  (fun place => entries place.val : Fin length → Nat)

/-- The answer at each position is the entry there. -/
theorem holding_answer (entries : Nat → Nat) (place : Fin length) :
    answerNat (L.read entriesLabel (holding entries) (positionAt place)) = entries place.val :=
  rfl

/-- The vector that the extractor reads from a payload is its entries. -/
theorem vectorOf_holding (entries : Nat → Nat) (place : Fin length) :
    entryOf (vectorOf L.read (holding entries)) place = entries place.val :=
  rfl

/-! ## The extractor reads the commitment -/

example (entries : Nat → Nat) (first second : Fin length) (drawn : Fin size) :
    firstVector L.read (fullPath ((), holding entries) first second drawn) =
      some (vectorOf L.read (holding entries)) := by
  simp [firstVector]

example (chunk : List UInt8) (rest : Path (Heard (List UInt8) OracleLabel
    (Salted (fun _ => Unit) (PayloadOf L))) (CoinTypeOf vocabulary) (CoinOf L)) :
    firstVector L.read (.heard (.plain chunk) :: rest) = none :=
  rfl

/-! ## The error of a block is attained -/

/-- Zero, zero, zero and five. -/
def lastFive (position : Nat) : Nat := if position = 3 then 5 else 0

/-- **The error of a block, in numbers**: three in four and one in `2 ^ 130`. -/
theorem knowledgeError_value : knowledgeError = 3 / 4 + 1 / 2 ^ 130 := by
  unfold knowledgeError
  rw [show ((length : Nat) : ENNReal) = 4 from rfl, QuodSchemes.OpenedEntry.Soundness.sizeValue,
    mul_add]
  congr 1
  · rw [ENNReal.div_eq_inv_mul]
  · rw [one_div, ← ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num))]
    norm_num

/-- With zero, zero, zero and five, the true claim is accepted exactly where the sum of the
positions is not the last or the natural drawn is five. -/
theorem lastFive_accepted (first second : Fin length) (drawn : Fin size) :
    ((idealNames L 0).acceptance.ideal (fun _ => Unit) L.read).accepts
        ([], true) (openedView first second drawn, [⟨entriesLabel, ((), holding lastFive)⟩])
        () ↔ (first + second).val ≠ 3 ∨ drawn.val = 5 := by
  refine (ideal_accepts_iff L.read 0 ([], true)
    ((), holding lastFive) first second drawn).trans ?_
  rw [holding_answer, passes_iff]
  unfold lastFive
  by_cases last : (first + second).val = 3 <;> simp [last, eq_comm]

/-- Zero, zero, zero and five is not in the relation with the true claim. -/
theorem lastFive_unrelated :
    ¬ related (([], true) : List UInt8 × El L.carrier .bool)
      (vectorOf L.read (holding lastFive)) :=
  not_relates_of_entry true _ ⟨3, by decide⟩ (by
    rw [vectorOf_holding]
    decide)

/-- Over the natural drawn, the true claim with zero, zero, zero and five is accepted with one
where the sum of the positions is not the last, and one in the size where it is. -/
theorem lastFive_drawn (first second : Fin length) :
    Pr{let drawn ← $ᵗ (CoinOf L targetCoin)}[
      ((idealNames L 0).acceptance.ideal (fun _ => Unit) L.read).accepts
          ([], true) (openedView first second drawn,
            [⟨entriesLabel, ((), holding lastFive)⟩]) () ∧
        ¬ related (([], true) : List UInt8 × El L.carrier .bool)
          (vectorOf L.read (holding lastFive))] =
      if (first + second).val = 3 then (size : ENNReal)⁻¹ else 1 := by
  by_cases last : (first + second).val = 3
  · simp only [last, ↓reduceIte]
    have event : ∀ drawn : CoinOf L targetCoin,
        (((idealNames L 0).acceptance.ideal (fun _ => Unit) L.read).accepts
            ([], true) (openedView first second drawn,
              [⟨entriesLabel, ((), holding lastFive)⟩]) () ∧
          ¬ related (([], true) : List UInt8 × El L.carrier .bool)
            (vectorOf L.read (holding lastFive))) ↔
          drawn = (⟨5, by decide⟩ : Fin size) := fun drawn =>
      (and_iff_left lastFive_unrelated).trans ((lastFive_accepted first second drawn).trans
        ⟨fun accepted => Fin.ext (accepted.resolve_left (not_not.mpr last)),
          fun same => .inr (by rw [same])⟩)
    refine (prEvent_congr_of_support _ _ _ fun drawn _ => event drawn).trans ?_
    exact (SampleableType.prEvent_uniformSample_eq_singleton_natCard
      (α := CoinOf L targetCoin) (⟨5, by decide⟩ : Fin size)).trans (by
        show ((Nat.card (Fin size) : Nat) : ENNReal)⁻¹ = _
        rw [Nat.card_eq_fintype_card, Fintype.card_fin])
  · simp only [last, ↓reduceIte]
    exact (SampleableType.prEvent_uniformSample_eq_one_iff _).mpr fun drawn =>
      ⟨(lastFive_accepted first second drawn).mpr (.inl last), lastFive_unrelated⟩

/-- The event of the player that commits zero, zero, zero and five with the true claim: accepted,
and the vector read not in the relation. -/
def wins (drawn : CoinOf L positionCoin × CoinOf L positionCoin × CoinOf L targetCoin) :
    Prop :=
  ((idealNames L 0).acceptance.ideal (fun _ => Unit) L.read).accepts
      ([], true) (openedView drawn.1 drawn.2.1 drawn.2.2,
        [⟨entriesLabel, ((), holding lastFive)⟩]) () ∧
    ¬ related (([], true) : List UInt8 × El L.carrier .bool)
      (vectorOf L.read (holding lastFive))

/-- **The player that commits zero, zero, zero and five with the true claim attains the error of
a block exactly** over the two positions and the natural drawn, and the vector read is not in the
relation. -/
theorem lastFive_attains :
    Pr{let drawn ← ($ᵗ (CoinOf L positionCoin)) >>= fun first =>
        ($ᵗ (CoinOf L positionCoin)) >>= fun second =>
          (fun drawn => (first, second, drawn)) <$>
            ($ᵗ (CoinOf L targetCoin))}[wins drawn] = knowledgeError := by
  have inner : ∀ first : CoinOf L positionCoin,
      Pr{let drawn ← ($ᵗ (CoinOf L positionCoin)) >>= fun second =>
          (fun drawn => (first, second, drawn)) <$> ($ᵗ (CoinOf L targetCoin))}[
        wins drawn] = knowledgeError := fun first => by
    have each : ∀ second : CoinOf L positionCoin,
        Pr{let x ← $ᵗ (CoinOf L positionCoin)}[x = second] *
          Pr{let drawn ← (fun drawn => (first, second, drawn)) <$>
            ($ᵗ (CoinOf L targetCoin))}[wins drawn] =
          (length : ENNReal)⁻¹ *
            (if (Fin.add first second).val = 3 then (size : ENNReal)⁻¹ else 1) :=
      fun second => by
        rw [position_uniform, prEvent_map]
        exact congrArg _ (lastFive_drawn first second)
    rw [prEvent_bind_eq_tsum]
    refine (tsum_congr each).trans ((tsum_positions first
      fun place => if place.val = 3 then (size : ENNReal)⁻¹ else 1).trans ?_)
    change (length : ENNReal)⁻¹ * ∑ place : Fin 4, _ = _
    rw [Fin.sum_univ_four]
    unfold knowledgeError
    congr 1
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  rw [prEvent_bind_eq_tsum]
  refine (tsum_congr fun first => congrArg _ (inner first)).trans ?_
  rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

/-- **The control of the relation**: the vector of zeros with the true claim is in it. -/
example : related (([], true) : List UInt8 × El L.carrier .bool)
    (vectorOf L.read (holding fun _ => 0)) :=
  (relates_iff true _).mpr ⟨rfl, fun place => vectorOf_holding _ place⟩

/-- **The control of another relation**: zero, zero, zero and five has an entry zero, so under the
relation that some entry is zero it would be in it with the true claim, and its acceptance no
win. -/
example : ∃ place, entryOf (vectorOf L.read (holding lastFive)) place = 0 :=
  ⟨⟨0, by decide⟩, vectorOf_holding lastFive ⟨0, by decide⟩⟩

/-! ## Soundness from knowledge -/

section Table

open Demonstrandum.Opening (ComOf)
open QuodSchemes.OpenedEntry.Soundness (blockRatio)
open QuodSchemes.OpenedEntry.Tree (grounds)
open scoped Classical

/-- **The bound of soundness that knowledge gives is weaker than the direct one**: at every
budget at the scheme's table, the error of the evidence of soundness, the cells asked and one
times one in the size, is below the bound of knowledge there (`knows_at_table`), the same count
times the error of a block, three in four and one in `2 ^ 130`, both at the ratio of a block of
three slots. -/
example (budget : Budget) :
    (evidence L.read 0 (ComOf L grounds) (slotDrawing L slot 3)).error budget [] <
      ((budget cells + 1 : Nat) : ENNReal) * (slotRatio slot ^ 3 * knowledgeError) := by
  have finite : slotRatio slot ^ 3 ≠ ⊤ := by
    rw [blockRatio]
    exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr (by positivity))
  have positive : slotRatio slot ^ 3 ≠ 0 :=
    (zero_lt_one.trans_le (one_le_pow₀ (one_le_slotRatio slot))).ne'
  rw [evidence_error,
    show (slotDrawing L slot 3).ratio = slotRatio slot ^ 3 from rfl,
    knowledgeError_value, QuodSchemes.OpenedEntry.Soundness.sizeValue, ← mul_assoc, ← mul_assoc,
    mul_comm _ (1 / 2 ^ 128 : ENNReal), mul_comm _ (3 / 4 + 1 / 2 ^ 130 : ENNReal)]
  refine ENNReal.mul_lt_mul_left (mul_ne_zero (by simp) positive)
    (ENNReal.mul_ne_top (by simp) finite) ?_
  calc (1 / 2 ^ 128 : ENNReal) < 3 / 4 :=
        (ENNReal.toReal_lt_toReal (by simp) (ENNReal.div_ne_top (by simp) (by simp))).mp
          (by norm_num [ENNReal.toReal_div])
    _ ≤ 3 / 4 + 1 / 2 ^ 130 := le_self_add

end Table

end QuodSchemesTests.OpenedEntry.Knowledge
