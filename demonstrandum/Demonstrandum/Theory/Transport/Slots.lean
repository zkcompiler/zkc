module

public import Demonstrandum.Theory.Interaction

/-!
# Slots: the coins of a block from one answer

A cell answers a block with one seed, and a block may have several coins, each of a type of
its own that an earlier coin of the block may select. A seed of slots is a number of chunks,
its capacity: the coin at an index of a block is decoded from the chunk at that index, at the
coin's own type (`slotDraw`). A coin past the capacity has no slot, and a slot that decodes
to no coin is a rejection by the verifier.

What a decoder costs is measured on one slot. Its bias (`SlotWithin`) bounds the chance of
each coin from a uniform chunk by a multiple of its chance under a uniform coin of the type.
Its miss (`slotMiss`) is the chance that a uniform chunk decodes to no coin at a type. A
decoder by rejection misses and has no bias above one; a decoder by reduction has a bias and
does not miss.

The coins that a block may have are bounded statically (`Hearing.coinsAtMost`): a block of
every branch has at most a number of coins, and a heard value opens a new block. Where that
number is at most the capacity and the decoder never misses, the coins of a block are always
drawn (`Hearing.blockFrom_slotDraw_isSome_of_coinsAtMost`): no block runs past the slots.

SKELETON: real for the draw, the bias and the miss of a slot and the static bound. Owed, at
the end: that a block of slots is within the bias to the power of the capacity of uniform
coins, and so the drawing of slots as a `Drawing`; and the bound of the chance that a block
within the capacity is not drawn by the misses of its slots.
-/

namespace Demonstrandum

open OracleSpec OracleComp

variable {CoinType : Type} {Coin : CoinType → Type}

@[expose] public section

/-- The draw of a coin of a block from a seed of slots: the coin at an index is decoded from
the slot at that index, at the coin's own type. An index past the capacity has no slot, and
gives no coin. -/
def slotDraw (Chunk : Type) (capacity : Nat)
    (decode : (type : CoinType) → Chunk → Option (Coin type)) :
    Nat → (type : CoinType) → (Fin capacity → Chunk) → Option (Coin type) :=
  fun index type seed =>
    if inside : index < capacity then decode type (seed ⟨index, inside⟩) else none

/-- The bias of a slot is at most a ratio: at every type, a uniform chunk decodes to each
coin with at most the ratio times the chance of that coin under a uniform coin of the type. -/
def SlotWithin [∀ type, SampleableType (Coin type)] (Chunk : Type) [SampleableType Chunk]
    (decode : (type : CoinType) → Chunk → Option (Coin type)) (ratio : ENNReal) : Prop :=
  ∀ type value, Pr{let chunk ← $ᵗ Chunk}[decode type chunk = some value] ≤
    ratio * Pr{let drawn ← $ᵗ (Coin type)}[drawn = value]

/-- The miss of a slot at a type: the chance that a uniform chunk decodes to no coin. -/
noncomputable def slotMiss (Chunk : Type) [SampleableType Chunk]
    (decode : (type : CoinType) → Chunk → Option (Coin type)) (type : CoinType) : ENNReal :=
  Pr{let chunk ← $ᵗ Chunk}[decode type chunk = none]

/-- The coins of a block, bounded statically: no block of any branch has more coins than the
width. `remaining` is the number of coins still allowed in the open block, and a heard value
opens a new block of the width. -/
def Hearing.coinsWithin {Message Transcript : Type} :
    Hearing Message CoinType Coin Transcript → (width remaining : Nat) → Prop
  | .done _, _, _ => True
  | .reject, _, _ => True
  | .hear next, width, _ => ∀ message, (next message).coinsWithin width width
  | .coin _ _, _, 0 => False
  | .coin _ next, width, remaining + 1 => ∀ value, (next value).coinsWithin width remaining

/-- No block of any branch of a hearing process has more coins than the width. -/
def Hearing.coinsAtMost {Message Transcript : Type}
    (hearing : Hearing Message CoinType Coin Transcript) (width : Nat) : Prop :=
  hearing.coinsWithin width width

end

public section

theorem slotDraw_of_lt {Chunk : Type} {capacity index : Nat}
    (decode : (type : CoinType) → Chunk → Option (Coin type)) (type : CoinType)
    (seed : Fin capacity → Chunk) (inside : index < capacity) :
    slotDraw Chunk capacity decode index type seed = decode type (seed ⟨index, inside⟩) := by
  simp [slotDraw, inside]

/-- An index past the capacity gives no coin, whatever the seed. -/
theorem slotDraw_of_le {Chunk : Type} {capacity index : Nat}
    (decode : (type : CoinType) → Chunk → Option (Coin type)) (type : CoinType)
    (seed : Fin capacity → Chunk) (past : capacity ≤ index) :
    slotDraw Chunk capacity decode index type seed = none := by
  simp [slotDraw, Nat.not_lt.mpr past]

/-- A slot within a ratio is within every larger ratio. -/
theorem SlotWithin.mono [∀ type, SampleableType (Coin type)] {Chunk : Type}
    [SampleableType Chunk] {decode : (type : CoinType) → Chunk → Option (Coin type)}
    {ratio larger : ENNReal} (within : SlotWithin Chunk decode ratio) (le : ratio ≤ larger) :
    SlotWithin Chunk decode larger := fun type value =>
  (within type value).trans (mul_le_mul_left le _)

/-- A static bound holds at a larger width and with more coins left in the open block. -/
theorem Hearing.coinsWithin_mono {Message Transcript : Type} :
    (hearing : Hearing Message CoinType Coin Transcript) →
      {width remaining width' remaining' : Nat} → hearing.coinsWithin width remaining →
        width ≤ width' → remaining ≤ remaining' → hearing.coinsWithin width' remaining'
  | .done _, _, _, _, _, _, _, _ => trivial
  | .reject, _, _, _, _, _, _, _ => trivial
  | .hear next, _, _, _, _, held, wider, _ => fun message =>
    coinsWithin_mono (next message) (held message) wider wider
  | .coin _ next, _, _ + 1, _, _ + 1, held, wider, more => fun value =>
    coinsWithin_mono (next value) (held value) wider (Nat.le_of_succ_le_succ more)
  | .coin _ _, _, _ + 1, _, 0, _, _, more => absurd more (Nat.not_succ_le_zero _)
  | .coin _ _, _, 0, _, _, held, _, _ => held.elim

/-- The static bound at a width holds at every larger width. -/
theorem Hearing.coinsAtMost.mono {Message Transcript : Type}
    {hearing : Hearing Message CoinType Coin Transcript} {width larger : Nat}
    (held : hearing.coinsAtMost width) (le : width ≤ larger) : hearing.coinsAtMost larger :=
  hearing.coinsWithin_mono held le le

/-- With a decoder that never misses, a block with no more coins left than the slots after
its next index is always drawn. -/
theorem Hearing.blockFrom_slotDraw_isSome {Message Transcript Chunk : Type} {capacity : Nat}
    {decode : (type : CoinType) → Chunk → Option (Coin type)}
    (total : ∀ type chunk, (decode type chunk).isSome) (seed : Fin capacity → Chunk) :
    (hearing : Hearing Message CoinType Coin Transcript) → {width remaining index : Nat} →
      hearing.coinsWithin width remaining → index + remaining ≤ capacity →
        (hearing.blockFrom (slotDraw Chunk capacity decode) index seed).isSome
  | .done _, _, _, _, _, _ => rfl
  | .reject, _, _, _, _, _ => rfl
  | .hear _, _, _, _, _, _ => rfl
  | .coin _ _, _, 0, _, held, _ => held.elim
  | .coin type next, _, remaining + 1, index, held, fits => by
    have inside : index < capacity := by omega
    obtain ⟨value, decoded⟩ := Option.isSome_iff_exists.mp (total type (seed ⟨index, inside⟩))
    have rest := blockFrom_slotDraw_isSome total seed (next value) (index := index + 1)
      (held value) (by omega)
    obtain ⟨found, rest⟩ := Option.isSome_iff_exists.mp rest
    simp [Hearing.blockFrom, slotDraw_of_lt decode type seed inside, decoded, rest]

/-- With a decoder that never misses and a static bound within the capacity, the coins of a
block are always drawn: no block runs past the slots. -/
theorem Hearing.blockFrom_slotDraw_isSome_of_coinsAtMost {Message Transcript Chunk : Type}
    {capacity width : Nat} {decode : (type : CoinType) → Chunk → Option (Coin type)}
    (total : ∀ type chunk, (decode type chunk).isSome)
    {hearing : Hearing Message CoinType Coin Transcript} (fits : hearing.coinsAtMost width)
    (narrow : width ≤ capacity) (seed : Fin capacity → Chunk) :
    (hearing.blockFrom (slotDraw Chunk capacity decode) 0 seed).isSome :=
  hearing.blockFrom_slotDraw_isSome total seed fits (by omega)

end

/-! ## Owed -/

public section

set_option warn.sorry false in
/-- A block of slots is within the bias to the power of the capacity of uniform coins. The
slots are independent and uniform, so a block of coins at most the capacity is drawn with the
product of the chances of its coins from their slots, each at most the ratio times its chance
under a uniform coin; a block longer than the capacity is never drawn, which adds nothing.
The ratio is at least one so that a shorter block is within it too. A hearing process that
does not stand at a coin draws no coin, and is within any ratio of at least one.

HOLE(slots.within): an induction over the block, with the uniform seed split at its first
slot into a uniform chunk and a uniform seed of one slot fewer. -/
theorem slotDraw_within [∀ type, SampleableType (Coin type)] (Chunk : Type)
    [SampleableType Chunk] (capacity : Nat)
    (decode : (type : CoinType) → Chunk → Option (Coin type)) (ratio : ENNReal)
    (one : 1 ≤ ratio) (each : SlotWithin Chunk decode ratio) {Message Transcript : Type}
    (hearing : Hearing Message CoinType Coin Transcript) :
    DrawWithin (slotDraw Chunk capacity decode) (ratio ^ capacity) hearing := sorry

/-- The drawing of slots: the seed of a cell is a seed of slots, the coin at an index of a
block is decoded from the slot at that index, and the ratio is the bias of a slot to the
power of the capacity. -/
@[expose] noncomputable def Drawing.slots [∀ type, SampleableType (Coin type)] (Chunk : Type)
    [SampleableType Chunk] (capacity : Nat)
    (decode : (type : CoinType) → Chunk → Option (Coin type)) (ratio : ENNReal)
    (one : 1 ≤ ratio) (each : SlotWithin Chunk decode ratio) : Drawing CoinType Coin where
  Seed := Fin capacity → Chunk
  draw := slotDraw Chunk capacity decode
  ratio := ratio ^ capacity
  within := fun hearing _ => slotDraw_within Chunk capacity decode ratio one each hearing

set_option warn.sorry false in
/-- The honest failure of a block of slots: where no block has more coins than a width within
the capacity, a uniform seed gives no coins with at most the width times the largest miss of
a slot. The block fails only where one of its slots misses, at the type that the coins before
it select, and each slot is uniform whatever the slots before it are.

HOLE(slots.failure): a union bound over the slots of the block, with the uniform seed split
at its first slot. -/
theorem slotDraw_failure (Chunk : Type) [SampleableType Chunk] (capacity : Nat)
    (decode : (type : CoinType) → Chunk → Option (Coin type)) (largestMiss : ENNReal)
    (misses : ∀ type, slotMiss Chunk decode type ≤ largestMiss) {Message Transcript : Type}
    (hearing : Hearing Message CoinType Coin Transcript) (width : Nat)
    (narrow : width ≤ capacity) (fits : hearing.coinsAtMost width) :
    Pr{let seed ← $ᵗ (Fin capacity → Chunk)}[
      hearing.blockFrom (slotDraw Chunk capacity decode) 0 seed = none] ≤
      width * largestMiss := sorry

end

end Demonstrandum
