module

import QuodSchemes.OpenedEntry.Knowledge
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! The controls of knowledge of the opened entry at the ideal game of the tree provider. The
bound at the scheme's table is `QuodSchemes.OpenedEntry.Knowledge.knows_at_table`.

The extractor reads the commitment: at a path that starts with a commitment of the kind's label it
gives the vector of the payload, and at a path that starts with a plain value it gives none.

The error of a block is attained exactly at the ideal interaction: a player that commits zero,
zero, zero and five with the true claim is accepted, over the two positions and the natural
drawn, with three in four and one in a thousand and twenty-four, the error of a block, and the
vector that the extractor reads is not in the relation. The vector of zeros with the true claim
is in it. Under the relation that some entry is zero, that player's vector would be in it, and
its acceptance no win.

The bound of soundness that knowledge gives is weaker than the record of soundness's own: at
every budget, the cells asked and one times the error of a block is above the same count at one
in the size.
-/

namespace QuodSchemesTests.OpenedEntry.Knowledge

open Demonstrandum Quod.Datum QuodLibrary.Tree OracleSpec OracleComp
open QuodLibrary.Provider
open QuodSchemes.OpenedEntry QuodSchemes.OpenedEntry.Protocol QuodSchemes.OpenedEntry.Evidence
open QuodSchemes.OpenedEntry.Relation QuodSchemes.OpenedEntry.Knowledge
open QuodSchemes.OpenedEntry.Soundness (L check_law coins)

attribute [local instance] coins

/-- A vector of naturals as the tree provider holds it: the bytes of each entry at its leaf. -/
noncomputable def leavesOf (entries : Nat → Nat) :
    Fin (2 ^ (treeLayout L 0).depth entriesLabel) → ByteArray :=
  fun leaf => ⟨(writeValue L.formats 0 .nat (entries leaf.val)).toArray⟩

/-- The tree provider answers each entry at its position. -/
theorem leaves_answer (entries : Nat → Nat) (place : Fin length) :
    answerNat ((treeProvider L 0 1).read entriesLabel (leavesOf entries) (positionAt place)) =
      entries place.val := by
  have read : readValue L.formats 0 .nat (writeValue L.formats 0 .nat (entries place.val)) =
      some (entries place.val, []) :=
    Soundness.nat_readsBack (entries place.val)
  simp only [treeLayout, leavesOf, chunkReader, answerNat]
  rw [vectorIndex_of_nat (positionAt place) (index := place.val) rfl place.isLt]
  erw [read]
  rfl

/-- The vector that the extractor reads from a payload of leaves is its entries. -/
theorem vectorOf_leaves (entries : Nat → Nat) (place : Fin length) :
    entryOf (vectorOf (treeProvider L 0 1).read (leavesOf entries)) place = entries place.val :=
  leaves_answer entries place

/-! ## The extractor reads the commitment -/

example (entries : Nat → Nat) (first second : Fin length) (drawn : Fin size) :
    firstVector (treeProvider L 0 1).read (fullPath ((), leavesOf entries) first second drawn) =
      some (vectorOf (treeProvider L 0 1).read (leavesOf entries)) := by
  simp [firstVector]

example (chunk : List UInt8) (rest : Path (Heard (List UInt8) OracleLabel
    (Salted (fun _ => Unit) fun label => Fin (2 ^ (treeLayout L 0).depth label) → ByteArray))
      (CoinTypeOf vocabulary) (CoinOf L)) :
    firstVector (treeProvider L 0 1).read (.heard (.plain chunk) :: rest) = none :=
  rfl

/-! ## The error of a block is attained -/

/-- Zero, zero, zero and five. -/
def lastFive (position : Nat) : Nat := if position = 3 then 5 else 0

/-- **The error of a block, in numbers**: three in four and one in a thousand and twenty-four. -/
theorem knowledgeError_value : knowledgeError = 3 / 4 + 1 / 1024 := by
  unfold knowledgeError
  rw [show ((length : Nat) : ENNReal) = 4 from rfl, show ((size : Nat) : ENNReal) = 256 from rfl,
    mul_add]
  congr 1
  · rw [ENNReal.div_eq_inv_mul]
  · rw [one_div, ← ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num))]
    norm_num

/-- With zero, zero, zero and five, the true claim is accepted exactly where the sum of the
positions is not the last or the natural drawn is five. -/
theorem lastFive_accepted (first second : Fin length) (drawn : Fin size) :
    ((idealNames L 0).acceptance.ideal (fun _ => Unit) (treeProvider L 0 1).read).accepts
        ([], true) (openedView first second drawn, [⟨entriesLabel, ((), leavesOf lastFive)⟩])
        () ↔ (first + second).val ≠ 3 ∨ drawn.val = 5 := by
  refine (ideal_accepts_iff (treeProvider L 0 1).read check_law 0 ([], true)
    ((), leavesOf lastFive) first second drawn).trans ?_
  rw [leaves_answer, passes_iff]
  unfold lastFive
  by_cases last : (first + second).val = 3 <;> simp [last, eq_comm]

/-- Zero, zero, zero and five is not in the relation with the true claim. -/
theorem lastFive_unrelated :
    ¬ related (([], true) : List UInt8 × El L.carrier .bool)
      (vectorOf (treeProvider L 0 1).read (leavesOf lastFive)) :=
  not_relates_of_entry check_law.zero true _ ⟨3, by decide⟩ (by
    rw [vectorOf_leaves]
    decide)

/-- Over the natural drawn, the true claim with zero, zero, zero and five is accepted with one
where the sum of the positions is not the last, and one in the size where it is. -/
theorem lastFive_drawn (first second : Fin length) :
    Pr{let drawn ← $ᵗ (CoinOf L targetCoin)}[
      ((idealNames L 0).acceptance.ideal (fun _ => Unit) (treeProvider L 0 1).read).accepts
          ([], true) (openedView first second drawn,
            [⟨entriesLabel, ((), leavesOf lastFive)⟩]) () ∧
        ¬ related (([], true) : List UInt8 × El L.carrier .bool)
          (vectorOf (treeProvider L 0 1).read (leavesOf lastFive))] =
      if (first + second).val = 3 then (size : ENNReal)⁻¹ else 1 := by
  by_cases last : (first + second).val = 3
  · simp only [last, ↓reduceIte]
    have event : ∀ drawn : CoinOf L targetCoin,
        (((idealNames L 0).acceptance.ideal (fun _ => Unit) (treeProvider L 0 1).read).accepts
            ([], true) (openedView first second drawn,
              [⟨entriesLabel, ((), leavesOf lastFive)⟩]) () ∧
          ¬ related (([], true) : List UInt8 × El L.carrier .bool)
            (vectorOf (treeProvider L 0 1).read (leavesOf lastFive))) ↔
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
  ((idealNames L 0).acceptance.ideal (fun _ => Unit) (treeProvider L 0 1).read).accepts
      ([], true) (openedView drawn.1 drawn.2.1 drawn.2.2,
        [⟨entriesLabel, ((), leavesOf lastFive)⟩]) () ∧
    ¬ related (([], true) : List UInt8 × El L.carrier .bool)
      (vectorOf (treeProvider L 0 1).read (leavesOf lastFive))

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
    (vectorOf (treeProvider L 0 1).read (leavesOf fun _ => 0)) :=
  (relates_iff check_law.zero true _).mpr ⟨rfl, fun place => vectorOf_leaves _ place⟩

/-- **The control of the old relation**: zero, zero, zero and five has an entry zero, so under the
relation that some entry is zero it would be in it with the true claim, and its acceptance no
win. -/
example : ∃ place, entryOf (vectorOf (treeProvider L 0 1).read (leavesOf lastFive)) place = 0 :=
  ⟨⟨0, by decide⟩, vectorOf_leaves lastFive ⟨0, by decide⟩⟩

/-! ## Soundness from knowledge -/

section Table

open QuodSchemes.OpenedEntry.Soundness (blockRatio claimEquality)

attribute [local instance] claimEquality

/-- **The bound of soundness that knowledge gives is weaker than the direct one**: at every
budget at the scheme's table, the error of the evidence of soundness, the cells asked and one
times one in the size, is below the bound of knowledge there (`knows_at_table`), the same count
times the error of a block, three in four and one in a thousand and twenty-four, both at the
ratio of a block of three slots. -/
example (budget : Budget) :
    (evidence (treeProvider L 0 1).read check_law 0 (fun _ => Digest 1)
        (lineSlots table _ (slotsWithin table))).error budget [] <
      ((budget cells + 1 : Nat) : ENNReal) * (4913 / 4096 * knowledgeError) := by
  rw [evidence_error,
    show (lineSlots table _ (slotsWithin table)).ratio = 4913 / 4096 from blockRatio,
    knowledgeError_value, show ((size : Nat) : ENNReal) = 256 from rfl, ← mul_assoc, ← mul_assoc,
    mul_comm _ (1 / 256 : ENNReal), mul_comm _ (3 / 4 + 1 / 1024 : ENNReal)]
  refine ENNReal.mul_lt_mul_left (by simp) (ENNReal.mul_ne_top (by simp)
    (ENNReal.div_ne_top (by simp) (by simp))) ?_
  calc (1 / 256 : ENNReal) < 3 / 4 :=
        (ENNReal.toReal_lt_toReal (by simp) (ENNReal.div_ne_top (by simp) (by simp))).mp
          (by norm_num [ENNReal.toReal_div])
    _ ≤ 3 / 4 + 1 / 1024 := le_self_add

end Table

end QuodSchemesTests.OpenedEntry.Knowledge
