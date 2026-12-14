module

import Demonstrandum.Theory.Transport.Reduction
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! Profiles over coins of two types, a bit and a residue below three, decoded by reduction.
What a profile permits where a later coin's type depends on an earlier coin, and its controls
at a type outside the profile and past the capacity. The exact profile from chunks below four
supports the bit and not the residue: the residue is a miss of its masked decoder at every
chunk, and a block with a residue is not permitted, which is the control of the decoder. The
wide profile from chunks below sixteen supports both within five quarters; from one byte, a
residue is within sixty-five sixty-fourths. The sources of the coins of a block: the line and
a channel, each with its miss. -/

namespace DemonstrandumTests.Theory.Transport.Profile

open Demonstrandum OracleSpec OracleComp

/-- The coins: `false` is a bit, `true` a residue below three. -/
abbrev Slot (kind : Bool) : Type := Fin (kind.toNat + 2)

/-- The size of each coin type. -/
abbrev size (kind : Bool) : Nat := kind.toNat + 2

/-- A coin is ranked as itself. -/
def rank (kind : Bool) : Fin (size kind) ≃ Slot kind := Equiv.refl _

/-! ## What a profile permits -/

/-- A coin of type one, and then a coin of type two or three by the first coin. -/
def adaptive : Hearing Unit Nat (fun _ => Bool) Unit :=
  .coin 1 fun first => .coin (if first then 2 else 3) fun _ => .done ()

-- Both branches stay within the types up to three, two coins in the block.
example : adaptive.permits (· ≤ 3) 2 := ⟨by decide, fun first => by
  cases first <;> exact ⟨by decide, fun _ => trivial⟩⟩

-- One branch says a coin of type three: where only the types up to two are ok, the hearing is
-- not permitted, although the other branch is.
example : ¬ adaptive.permits (· ≤ 2) 2 := fun allowed => absurd (allowed.2 false).1 (by decide)

-- Two coins are past a width of one.
example : ¬ adaptive.permits (· ≤ 3) 1 := fun allowed => allowed.2 true

-- A heard value opens a new block: two blocks of one coin each are within the width one.
example : (Hearing.coin 1 fun _ => Hearing.hear fun (_ : Unit) =>
    Hearing.coin 2 fun _ => Hearing.done () : Hearing Unit Nat (fun _ => Bool) Unit).permits
      (· ≤ 3) 1 :=
  ⟨by decide, fun _ _ => ⟨by decide, fun _ => trivial⟩⟩

/-! ## The exact decoder, and a coin type outside its profile -/

/-- Chunks below four, reduced exactly: two divides four, three does not, so the profile
supports only the bit. -/
noncomputable abbrev exactBits : Profile Bool Slot :=
  Profile.exact 4 size rank (fun kind => !kind) (fun kind supported => by
    cases kind
    · decide
    · simp at supported) 2

example : exactBits.ratio = 1 ∧ exactBits.miss = 0 := ⟨rfl, rfl⟩

-- The residue is outside the profile: its masked decoder gives no coin at any chunk, a miss
-- at run time and not an error of typing.
example : ∀ chunk : Fin 4, exactBits.masked true chunk = none := fun _ => rfl

-- The bit is decoded by its residue modulo two.
example : exactBits.masked false (3 : Fin 4) = some 1 := rfl

/-- A bit and then a residue in one block. -/
def pair : Hearing Unit Bool Slot (Slot false × Slot true) :=
  .coin false fun bit => .coin true fun residue => .done (bit, residue)

-- A block with a residue is not permitted by the exact profile, and its masked block is drawn
-- at no seed: the control of the decoder.
example : ¬ exactBits.permits pair := fun allowed => absurd (allowed.2 0).1 (by decide)
example : ∀ seed : Fin 2 → Fin 4,
    (pair.blockFrom (slotDraw (Fin 4) 2 exactBits.masked) 0 seed).isNone := by decide

/-- Two bits in one block. -/
def bits : Hearing Unit Bool Slot (Slot false × Slot false) :=
  .coin false fun first => .coin false fun second => .done (first, second)

theorem bits_permitted : exactBits.permits bits := ⟨rfl, fun _ => ⟨rfl, fun _ => trivial⟩⟩

-- Two bits are permitted, and never miss.
example : Pr{let seed ← $ᵗ (Fin 2 → Fin 4)}[
    bits.blockFrom (slotDraw (Fin 4) 2 exactBits.masked) 0 seed = none] ≤ 2 * 0 :=
  exactBits.failure bits bits_permitted

-- Where the profile permits, the masked block is the block of the decoder.
example (seed : Fin 2 → Fin 4) :
    bits.blockFrom (slotDraw (Fin 4) 2 exactBits.masked) 0 seed =
      bits.blockFrom (slotDraw (Fin 4) 2 exactBits.decode) 0 seed :=
  exactBits.masked_blockFrom seed bits bits_permitted 0

/-- The chance of a chunk below four with a property: the chunks with it, out of four. -/
theorem chance (property : Fin 4 → Prop) [DecidablePred property] :
    Pr{let chunk ← $ᵗ (Fin 4)}[property chunk] =
      ((Finset.univ.filter property).card : ENNReal) / 4 := by
  rw [SampleableType.prEvent_uniformSample, Fintype.card_fin]
  rfl

-- The residue by reduction from chunks below four is not exact: zero has two chunks of four,
-- a half, and a uniform residue is zero with a third. So the hypothesis that the size divides
-- the bound is needed.
example : ¬ SlotWithin (Fin 4) (reduction 4 size rank) 1 := fun within => by
  have zero := within true 0
  rw [chance, ranked_chance size rank, one_mul,
    show (Finset.univ.filter fun chunk : Fin 4 => reduction 4 size rank true chunk = some 0).card
      = 2 by decide] at zero
  have real := (ENNReal.toReal_le_toReal (by simp [ENNReal.div_eq_top]) (by simp)).mpr zero
  norm_num [ENNReal.toReal_div, ENNReal.toReal_inv] at real

/-! ## The wide decoder -/

/-- Chunks below sixteen, reduced: three times four is at most sixteen, so both types are
within one plus a quarter. -/
noncomputable abbrev wideBoth : Profile Bool Slot :=
  Profile.wide 16 size rank (fun _ => true) 2 (fun kind _ => by cases kind <;> decide) 2

example : wideBoth.ratio = 1 + 1 / 4 := by
  rw [Profile.wide_ratio]
  norm_num

-- Both types are supported, so the pair is permitted and never misses.
example : Pr{let seed ← $ᵗ (Fin 2 → Fin 16)}[
    pair.blockFrom (slotDraw (Fin 16) 2 wideBoth.masked) 0 seed = none] ≤ 2 * 0 :=
  wideBoth.failure pair ⟨rfl, fun _ => ⟨rfl, fun _ => trivial⟩⟩

/-- One byte, read as a number below 256 and reduced: three times sixty-four is at most 256,
so a residue is within one plus one sixty-fourth. -/
noncomputable abbrev oneByte : Profile Bool Slot :=
  (Profile.wide (256 ^ 1) size rank (fun _ => true) 6 (fun kind _ => by cases kind <;> decide)
    1).carry (Fin 1 → Fin 256) finFunctionFinEquiv

example : oneByte.Chunk = (Fin 1 → Fin 256) := rfl
example : oneByte.ratio = 1 + 1 / 64 := by
  rw [show oneByte.ratio = (Profile.wide (256 ^ 1) size rank (fun _ => true) 6
    (fun kind _ => by cases kind <;> decide) 1).ratio from rfl, Profile.wide_ratio]
  norm_num

-- The byte 200 is the residue two, and the byte 255 the residue zero.
example : oneByte.decode true ![200] = some 2 := by decide
example : oneByte.decode true ![255] = some 0 := by decide

/-! ## Where the coins of a block come from -/

-- From the line under the exact profile, two bits miss with at most the capacity times its
-- miss, which is none.
example : Pr{let drawn ← (CoinSource.line exactBits).block bits}[drawn = none] ≤ 2 * 0 :=
  CoinSource.failure (.line exactBits) bits bits_permitted

-- A channel permits every block, the pair too, and misses never.
example : Pr{let drawn ← (CoinSource.channel : CoinSource Bool Slot).block pair}[drawn = none] ≤
    0 :=
  CoinSource.failure .channel pair trivial

-- The line under the exact profile does not permit the pair.
example : ¬ (CoinSource.line exactBits).permits pair := fun allowed =>
  absurd (allowed.2 0).1 (by decide)

end DemonstrandumTests.Theory.Transport.Profile
