module

import Demonstrandum.Theory.Transport.Slots
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! Seeds of slots of four values each: one coin; a bit and a residue below three, adjacent in
one block; a third coin past a capacity of two. Three decoders of a slot: a bit by parity and
a residue by rejection, which misses and has no bias above one; a residue that takes two
chunks to zero, which misses and has a bias; a residue by reduction, which has a bias and
does not miss. The bias, the miss and the static bound of each, the miss of a block and its
control at a decoder that never gives a residue, and what the owed bound says, counted over
the sixteen seeds of two slots. -/

namespace DemonstrandumTests.Theory.Transport.Slots

open Demonstrandum OracleSpec OracleComp

/-- The coins: `false` is a bit, `true` a residue below three. -/
abbrev Slot (kind : Bool) : Type := Fin (kind.toNat + 2)

/-- The value of a coin of a path. -/
def coinValue : Path.Step Unit Bool Slot → Option Nat
  | .coin _ value => some value.val
  | .heard _ => none

/-- The values of the coins of a block, or none where the block is not drawn. -/
def drawnValues {Transcript : Type}
    (block : Option (Path Unit Bool Slot × Hearing Unit Bool Slot Transcript)) :
    Option (List (Option Nat)) :=
  block.map fun drawn => drawn.1.map coinValue

/-! ## Decoders -/

/-- A bit by parity, and a residue by rejection: the chunk three is no residue. -/
def byRejection : (kind : Bool) → Fin 4 → Option (Slot kind)
  | false, chunk => some ⟨chunk.val % 2, Nat.mod_lt _ (by decide)⟩
  | true, chunk => if below : chunk.val < 3 then some ⟨chunk.val, below⟩ else none

/-- A bit by parity, and a residue that takes the chunks zero and one to zero, two to one, and
three to none. -/
def biased : (kind : Bool) → Fin 4 → Option (Slot kind)
  | false, chunk => some ⟨chunk.val % 2, Nat.mod_lt _ (by decide)⟩
  | true, chunk => if chunk.val < 2 then some 0 else if chunk.val = 2 then some 1 else none

/-- A bit by parity, and a residue by reduction: zero has two chunks. -/
def byReduction : (kind : Bool) → Fin 4 → Option (Slot kind)
  | false, chunk => some ⟨chunk.val % 2, Nat.mod_lt _ (by decide)⟩
  | true, chunk => some ⟨chunk.val % 3, Nat.mod_lt _ (by decide)⟩

/-! ## The bias and the miss of a slot -/

theorem real_form (a p q n : ℕ) :
    ((a : ENNReal) / 4).toReal = (a : ℝ) / 4 ∧
      ((p : ENNReal) / q * (n : ENNReal)⁻¹).toReal = (p : ℝ) / (q * n) := by
  simp [ENNReal.toReal_div, ← div_eq_mul_inv, div_div]

/-- A quarter of a count against a ratio times a uniform chance, as naturals. -/
theorem quarter_iff {a p q n : ℕ} (positive : q ≠ 0) (positive' : n ≠ 0) :
    (a : ENNReal) / 4 ≤ (p : ENNReal) / q * (n : ENNReal)⁻¹ ↔ a * (q * n) ≤ p * 4 := by
  rw [← ENNReal.toReal_le_toReal (by simp [ENNReal.div_eq_top])
    (by simp [ENNReal.mul_eq_top, ENNReal.div_eq_top, positive, positive']),
    (real_form a p q n).1, (real_form a p q n).2, div_le_div_iff₀ (by norm_num) (by positivity)]
  exact_mod_cast Iff.rfl

theorem uniform_slot (kind : Bool) (value : Slot kind) :
    Pr{let drawn ← $ᵗ (Slot kind)}[drawn = value] = ((kind.toNat + 2 : ℕ) : ENNReal)⁻¹ := by
  rw [SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_fin]

/-- The chance of a chunk with a property: the chunks with it, out of four. -/
theorem chance (property : Fin 4 → Prop) [DecidablePred property] :
    Pr{let chunk ← $ᵗ (Fin 4)}[property chunk] =
      ((Finset.univ.filter property).card : ENNReal) / 4 := by
  rw [SampleableType.prEvent_uniformSample, Fintype.card_fin]
  rfl

/-- The decoder by rejection is within the ratio one: a bit has the chance of a uniform bit,
and a residue a quarter, below a third. -/
theorem byRejection_within : SlotWithin (Fin 4) byRejection 1 := by
  intro kind value
  rw [uniform_slot, chance, show (1 : ENNReal) = ((1 : ℕ) : ENNReal) / ((1 : ℕ) : ENNReal) by
    simp, quarter_iff (by decide) (by omega)]
  revert value
  cases kind <;> decide

/-- So it is within the ratio four thirds. -/
example : SlotWithin (Fin 4) byRejection (4 / 3) :=
  byRejection_within.mono (by
    rw [ENNReal.le_div_iff_mul_le (by left; norm_num) (by left; norm_num), one_mul]
    norm_num)

/-- A residue by rejection alone is within three quarters: a quarter is three quarters of a
third. -/
theorem rejection_within :
    SlotWithin (CoinType := Unit) (Coin := fun _ => Slot true) (Fin 4) (fun _ => byRejection true)
      ((3 : ℕ) / (4 : ℕ)) := by
  intro type value
  cases type
  rw [uniform_slot, chance, quarter_iff (by decide) (by decide)]
  revert value
  decide

/-- The bit is within no ratio below one. -/
example : ¬ SlotWithin (Fin 4) byRejection ((3 : ℕ) / (4 : ℕ)) := fun within => by
  have bit := within false 0
  rw [uniform_slot, chance, quarter_iff (by decide) (by decide)] at bit
  revert bit
  decide

/-- The biased decoder is within three halves: half of the chunks are zero, which a uniform
residue is with a third. -/
theorem biased_within : SlotWithin (Fin 4) biased ((3 : ℕ) / (2 : ℕ)) := by
  intro kind value
  rw [uniform_slot, chance, quarter_iff (by decide) (by omega)]
  revert value
  cases kind <;> decide

/-- The biased decoder is not within one. -/
example : ¬ SlotWithin (Fin 4) biased 1 := fun within => by
  have zero := within true 0
  rw [uniform_slot, chance, show (1 : ENNReal) = ((1 : ℕ) : ENNReal) / ((1 : ℕ) : ENNReal) by
    simp, quarter_iff (by decide) (by decide)] at zero
  revert zero
  decide

/-- The decoder by reduction is within three halves and does not miss. -/
theorem byReduction_within : SlotWithin (Fin 4) byReduction ((3 : ℕ) / (2 : ℕ)) := by
  intro kind value
  rw [uniform_slot, chance, quarter_iff (by decide) (by omega)]
  revert value
  cases kind <;> decide

/-- A coin of no bias: a chunk is a bit, read as it is. -/
theorem identity_within :
    SlotWithin (CoinType := Unit) (Coin := fun _ => Bool) Bool (fun _ chunk => some chunk) 1 :=
  fun _ value => by simp

/-- The residue by rejection misses with a quarter, the bit never. -/
theorem rejection_miss : slotMiss (Fin 4) byRejection true = 1 / 4 := by
  rw [slotMiss, chance]
  exact_mod_cast congrArg (fun count : ℕ => (count : ENNReal) / 4)
    (by decide : (Finset.univ.filter fun chunk => byRejection true chunk = none).card = 1)

theorem bit_miss : slotMiss (Fin 4) byRejection false = 0 := by
  rw [slotMiss, chance, Finset.card_eq_zero.mpr (by decide)]
  simp

/-- So each type of the decoder by rejection misses with at most a quarter. -/
theorem rejection_misses : ∀ kind, True → slotMiss (Fin 4) byRejection kind ≤ 1 / 4
  | true, _ => rejection_miss.le
  | false, _ => bit_miss.trans_le zero_le

example : slotMiss (Fin 4) biased true = 1 / 4 := by
  rw [slotMiss, chance]
  exact_mod_cast congrArg (fun count : ℕ => (count : ENNReal) / 4)
    (by decide : (Finset.univ.filter fun chunk => biased true chunk = none).card = 1)

example : slotMiss (Fin 4) byReduction true = 0 := by
  rw [slotMiss, chance, Finset.card_eq_zero.mpr (by decide)]
  simp

/-! ## Blocks of slots -/

/-- One coin, a bit read as it is from its slot. -/
def oneCoin : Hearing Unit Unit (fun _ => Bool) Bool := .coin () fun bit => .done bit

example : (oneCoin.blockFrom (slotDraw Bool 1 fun _ chunk => some chunk) 0 ![true]).map (·.1) =
    some [.coin () true] := rfl
example : oneCoin.coinsAtMost 1 := ⟨trivial, fun _ => trivial⟩
example : ¬ oneCoin.coinsAtMost 0 := id

/-- A bit and then a residue, adjacent in one block. -/
def pair : Hearing Unit Bool Slot (Slot false × Slot true) :=
  .coin false fun bit => .coin true fun residue => .done (bit, residue)

theorem pair_fits : pair.coinsAtMost 2 := ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩

-- Each coin from its own slot at its own type: the chunk three is the bit one, and the chunk
-- two the residue two.
example : drawnValues (pair.blockFrom (slotDraw (Fin 4) 2 byRejection) 0 ![3, 2]) =
    some [some 1, some 2] := by decide
-- The same chunks the other way round: three is no residue, so the block is not drawn.
example : drawnValues (pair.blockFrom (slotDraw (Fin 4) 2 byRejection) 0 ![2, 3]) = none := by
  decide
example : ¬ pair.coinsAtMost 1 := fun fits => fits.2 0
example : pair.coinsAtMost 3 := pair_fits.mono (by decide)

/-- A third coin of the block. -/
def triple : Hearing Unit Bool Slot Unit :=
  .coin false fun _ => .coin true fun _ => .coin false fun _ => .done ()

-- Past a capacity of two the third coin has no slot: the block is drawn at no seed, and the
-- static bound refuses it.
example : ∀ first second : Fin 4,
    (triple.blockFrom (slotDraw (Fin 4) 2 byReduction) 0 ![first, second]).isNone := by
  decide
example : ¬ triple.coinsAtMost 2 := fun fits => (fits.2 0).2 0
example : triple.coinsAtMost 3 :=
  ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩
example : (triple.blockFrom (slotDraw (Fin 4) 3 byReduction) 0 ![1, 2, 3]).isSome := by decide

example : slotDraw (Fin 4) 2 byReduction 1 true ![0, 2] = some 2 :=
  (slotDraw_of_lt byReduction true ![0, 2] (show 1 < 2 by decide)).trans (by decide)
example : slotDraw (Fin 4) 2 byReduction 2 true ![0, 2] = none :=
  slotDraw_of_le byReduction true ![0, 2] le_rfl

/-- The decoder by reduction never misses. -/
theorem byReduction_total : ∀ kind chunk, (byReduction kind chunk).isSome := by
  intro kind chunk
  cases kind <;> rfl

/-- So a block within the capacity is drawn at every seed. -/
example (seed : Fin 2 → Fin 4) :
    (pair.blockFrom (slotDraw (Fin 4) 2 byReduction) 0 seed).isSome :=
  Hearing.blockFrom_slotDraw_isSome_of_permits byReduction_total pair_fits le_rfl seed

-- From the second slot, one residue is left.
example (seed : Fin 2 → Fin 4) :
    ((Hearing.coin true fun residue => Hearing.done residue :
        Hearing Unit Bool Slot (Slot true)).blockFrom (slotDraw (Fin 4) 2 byReduction) 1
      seed).isSome :=
  Hearing.blockFrom_slotDraw_isSome byReduction_total seed _ (ok := fun _ => True) (width := 1)
    (remaining := 1) ⟨trivial, fun _ => trivial⟩ (by decide)

-- A decoder that misses is not drawn at some seed within the capacity.
example : (pair.blockFrom (slotDraw (Fin 4) 2 byRejection) 0 ![0, 3]).isNone := by decide

/-! ## What the owed bounds say, counted

The sixteen seeds of two slots, against two residues in one block. -/

/-- Two residues in one block. -/
def residues : Hearing Unit Bool Slot (Slot true × Slot true) :=
  .coin true fun first => .coin true fun second => .done (first, second)

/-- The seeds of two slots of a property, counted. -/
def seeds (property : (Fin 2 → Fin 4) → Bool) : Nat :=
  ((Finset.univ : Finset (Fin 4 × Fin 4)).filter fun chunks =>
    property ![chunks.1, chunks.2] = true).card

-- The biased decoder draws the residues zero and zero at four seeds of sixteen, a quarter,
-- and a uniform pair is so with a ninth: the ratio is the bias squared, (3 / 2) ^ 2 = 9 / 4,
-- and no smaller power of it.
example : seeds (fun seed => drawnValues (residues.blockFrom (slotDraw (Fin 4) 2 biased) 0 seed) ==
    some [some 0, some 0]) = 4 := by decide
-- The block is not drawn at seven seeds of sixteen, within two misses of a quarter.
example : seeds (fun seed =>
    (residues.blockFrom (slotDraw (Fin 4) 2 biased) 0 seed).isNone) = 7 := by decide
-- By rejection: each pair at one seed, a sixteenth, below a ninth; the same seven failures.
example : seeds (fun seed => drawnValues
    (residues.blockFrom (slotDraw (Fin 4) 2 byRejection) 0 seed) == some [some 0, some 0]) = 1 := by
  decide
example : seeds (fun seed =>
    (residues.blockFrom (slotDraw (Fin 4) 2 byRejection) 0 seed).isNone) = 7 := by decide

/-! ## The miss of a block

Two residues by rejection miss with a quarter each, so the block misses with at most a half;
counted, it misses at seven of the sixteen seeds. A decoder that never gives a residue, as for
a coin type wider than every slot, misses at a residue always: the bound holds only over the
types that are ok, and a block with a residue is not permitted where only the bit is ok. -/

theorem residues_permitted : residues.permits (fun _ => True) 2 :=
  ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩

example : Pr{let seed ← $ᵗ (Fin 2 → Fin 4)}[
    residues.blockFrom (slotDraw (Fin 4) 2 byRejection) 0 seed = none] ≤ 2 * (1 / 4) := by
  exact_mod_cast slotDraw_failure_of_permits (Fin 4) 2 byRejection (fun _ => True) (1 / 4)
    rejection_misses residues le_rfl residues_permitted

/-- A bit by parity, and no residue at any chunk. -/
def noResidue : (kind : Bool) → Fin 4 → Option (Slot kind)
  | false, chunk => some ⟨chunk.val % 2, Nat.mod_lt _ (by decide)⟩
  | true, _ => none

theorem bit_only_misses : ∀ kind, kind = false → slotMiss (Fin 4) noResidue kind ≤ 0
  | false, _ => by
    rw [slotMiss, chance, Finset.card_eq_zero.mpr (by decide)]
    simp

-- Where only the bit is ok, the decoder misses at no type that is ok, and the pair of a bit and
-- a residue misses at every seed: the pair is not permitted, so the bound says nothing of it.
example : ∀ seed : Fin 2 → Fin 4,
    (pair.blockFrom (slotDraw (Fin 4) 2 noResidue) 0 seed).isNone := by decide
example : ¬ pair.permits (fun kind => kind = false) 2 := fun allowed =>
  absurd (allowed.2 0).1 (by decide)

/-- A bit alone. -/
def oneBit : Hearing Unit Bool Slot (Slot false) := .coin false fun bit => .done bit

-- A bit alone is permitted, and never misses.
example : Pr{let seed ← $ᵗ (Fin 1 → Fin 4)}[
    oneBit.blockFrom (slotDraw (Fin 4) 1 noResidue) 0 seed = none] ≤ 1 * 0 := by
  exact_mod_cast slotDraw_failure_of_permits (Fin 4) 1 noResidue (fun kind => kind = false) 0
    bit_only_misses oneBit le_rfl ⟨rfl, fun _ => trivial⟩

/-! ## Why the ratio is at least one

The residue by rejection is within three quarters. A block of one residue from a seed of two
slots is zero at a quarter of the seeds, and a uniform residue with a third: a quarter is more
than three quarters squared of a third, so the bound of a block of slots, at the power of the
capacity, needs a ratio of at least one. -/

/-- One residue, alone in its block. -/
def oneResidue : Hearing Unit Unit (fun _ => Slot true) (Slot true) :=
  .coin () fun residue => .done residue

/-- The value of a coin of one residue. -/
def residueValue : Path.Step Unit Unit (fun _ => Slot true) → Option Nat
  | .coin _ value => some value.val
  | .heard _ => none

theorem drawn_iff {Transcript : Type}
    (block : Option (Path Unit Unit (fun _ => Slot true) ×
      Hearing Unit Unit (fun _ => Slot true) Transcript)) :
    (∃ coins after, block = some (coins, after) ∧ coins.map residueValue = [some 0]) ↔
      block.map (fun drawn => drawn.1.map residueValue) = some [some 0] := by
  rcases block with _ | ⟨coins, after⟩ <;> simp

example : ¬ DrawWithin (slotDraw (Fin 4) 2 fun (_ : Unit) => byRejection true)
    (((3 : ℕ) / (4 : ℕ)) ^ 2) oneResidue := fun within => by
  have bound := within fun coins => coins.map residueValue = [some 0]
  rw [prEvent_congr _ _ _ fun seed => drawn_iff _, SampleableType.prEvent_uniformSample] at bound
  have shape : oneResidue.block =
      (fun residue => ([Path.Step.coin () residue], Hearing.done residue)) <$>
        ($ᵗ (Slot true)) := by
    simp [Hearing.block, oneResidue]
  rw [shape, prEvent_map, prEvent_congr _ _ (fun residue => residue = 0) (by decide),
    uniform_slot,
    show (Finset.univ.filter fun seed : Fin 2 → Fin 4 =>
      Option.map (fun drawn => List.map residueValue drawn.1)
        (Hearing.blockFrom (slotDraw (Fin 4) 2 fun _ => byRejection true) 0 oneResidue seed) =
          some [some 0]).card = 4 by decide,
    show Fintype.card (Fin 2 → Fin 4) = 16 by simp] at bound
  have real := (ENNReal.toReal_le_toReal (by simp [ENNReal.div_eq_top])
    (by simp [ENNReal.mul_eq_top, ENNReal.div_eq_top])).mpr bound
  norm_num [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow] at real

/-! ## Why the power is the capacity

Two residues of the biased decoder are zero and zero at a quarter of the seeds of two slots,
and a uniform pair with a ninth: a quarter is the bias squared of a ninth, and more than the
bias of a ninth. The bound of a block of slots needs the power of the length of the block, so
of the capacity. -/

theorem drawnValues_iff {Transcript : Type}
    (block : Option (Path Unit Bool Slot × Hearing Unit Bool Slot Transcript))
    (values : List (Option Nat)) :
    (∃ coins after, block = some (coins, after) ∧ coins.map coinValue = values) ↔
      drawnValues block = some values := by
  rcases block with _ | ⟨coins, after⟩ <;> simp [drawnValues]

theorem residues_zero :
    Pr{let drawn ← residues.block}[drawn.1.map coinValue = [some 0, some 0]] = 1 / 9 := by
  have shape : residues.block =
      (fun pair : Slot true × Slot true =>
        ([Path.Step.coin true pair.1, .coin true pair.2], Hearing.done pair)) <$>
        (do let first ← $ᵗ (Slot true); let second ← $ᵗ (Slot true); pure (first, second)) := by
    simp [Hearing.block, residues]
  rw [shape, prEvent_map, prEvent_congr _ _ (fun pair => pair = (0, 0)) (by decide),
    ← SampleableType.uniformSample_prod_eq_bind, SampleableType.prEvent_uniformSample,
    show (Finset.univ.filter fun pair : Slot true × Slot true => pair = (0, 0)).card = 1 by
      decide]
  simp

example : ¬ DrawWithin (slotDraw (Fin 4) 2 biased) ((3 : ℕ) / (2 : ℕ)) residues :=
  fun within => by
  have bound := within fun coins => coins.map coinValue = [some 0, some 0]
  rw [prEvent_congr _ _ _ fun seed => drawnValues_iff _ _, SampleableType.prEvent_uniformSample,
    show (Finset.univ.filter fun seed : Fin 2 → Fin 4 =>
      drawnValues (residues.blockFrom (slotDraw (Fin 4) 2 biased) 0 seed) =
        some [some 0, some 0]).card = 4 by decide,
    show Fintype.card (Fin 2 → Fin 4) = 16 by simp, residues_zero] at bound
  have real := (ENNReal.toReal_le_toReal (by simp [ENNReal.div_eq_top])
    (by simp [ENNReal.mul_eq_top, ENNReal.div_eq_top])).mpr bound
  norm_num [ENNReal.toReal_div, ENNReal.toReal_mul] at real

end DemonstrandumTests.Theory.Transport.Slots
