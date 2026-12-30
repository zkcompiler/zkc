module

public import Demonstrandum.Theory.Transport.Slots
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.EvalDist.ProbabilityBounds

/-!
# Profiles: which coins a line draws from slots

A profile is what a line promises about the coins it draws: the chunk of a slot, the capacity
of a block, the coin types it supports, a decoder of a chunk at each type, and the bias and the
miss of a slot at the supported types (`Profile`). What a profile permits over a hearing process
is the static bound of `Hearing.permits` at its capacity, with the supported types as the ones
that are ok (`Profile.permits`).

The decoder of a profile is masked (`Profile.masked`): at a type that the profile does not
support, it decodes no coin. So a coin type outside a profile is a miss of the verifier at run
time, not an error of typing, and the masked decoder is within the bias of the profile at every
type (`Profile.masked_within`), which is what a drawing from slots asks of its decoder
(`Drawing.slots`).
Where the profile permits a hearing process, the masked decoder draws exactly what the decoder
draws (`Profile.masked_blockFrom`), and a block misses with at most the capacity times the miss
of a slot (`Profile.failure`).

A profile over one chunk carries over to another chunk in bijection with it (`Profile.carry`):
a decoder of a number below a power of 256 is a decoder of that many bytes.
-/

namespace Demonstrandum

open OracleSpec OracleComp

variable {CoinType : Type} {Coin : CoinType → Type}

@[expose] public section

/-- A profile of coins drawn from slots: the chunk of a slot, the capacity of a block, the coin
types it supports, a decoder of a chunk at each type, the bias and the miss of a slot at the
supported types, and the bias at least one so that a shorter block is within its power. -/
structure Profile (CoinType : Type) (Coin : CoinType → Type)
    [∀ type, SampleableType (Coin type)] where
  Chunk : Type
  [sampleable : SampleableType Chunk]
  capacity : Nat
  supports : CoinType → Bool
  decode : (type : CoinType) → Chunk → Option (Coin type)
  ratio : ENNReal
  miss : ENNReal
  one : 1 ≤ ratio
  biased : ∀ type, supports type = true → ∀ value,
    Pr{let chunk ← $ᵗ Chunk}[decode type chunk = some value] ≤
      ratio * Pr{let drawn ← $ᵗ (Coin type)}[drawn = value]
  missed : ∀ type, supports type = true → slotMiss Chunk decode type ≤ miss

attribute [instance] Profile.sampleable

variable [∀ type, SampleableType (Coin type)]

/-- The masked decoder of a profile: the decoder at a supported type, and no coin at another. -/
def Profile.masked (profile : Profile CoinType Coin) :
    (type : CoinType) → profile.Chunk → Option (Coin type) :=
  fun type chunk => if profile.supports type then profile.decode type chunk else none

/-- What a profile permits over a hearing process: no block of any branch has more coins than
the capacity, each of a supported type. -/
def Profile.permits {Message Transcript : Type} (profile : Profile CoinType Coin)
    (hearing : Hearing Message CoinType Coin Transcript) : Prop :=
  hearing.permits (fun type => profile.supports type = true) profile.capacity

/-- A profile carried to another chunk in bijection with its own: a chunk is decoded as its
image. -/
def Profile.carry (profile : Profile CoinType Coin) (Chunk : Type) [SampleableType Chunk]
    (bijection : Chunk ≃ profile.Chunk) : Profile CoinType Coin where
  Chunk := Chunk
  capacity := profile.capacity
  supports := profile.supports
  decode := fun type chunk => profile.decode type (bijection chunk)
  ratio := profile.ratio
  miss := profile.miss
  one := profile.one
  biased := fun type supported value => by
    rw [SampleableType.prEvent_uniformSample_equiv bijection
      (fun chunk => profile.decode type chunk = some value)]
    exact profile.biased type supported value
  missed := fun type supported => by
    change Pr{let chunk ← $ᵗ Chunk}[profile.decode type (bijection chunk) = none] ≤ _
    rw [SampleableType.prEvent_uniformSample_equiv bijection
      (fun chunk => profile.decode type chunk = none)]
    exact profile.missed type supported

end

public section

/-- The masked decoder is within the bias of the profile at every type: at a type that the
profile does not support it decodes no coin, which adds nothing. -/
theorem Profile.masked_within [∀ type, SampleableType (Coin type)]
    (profile : Profile CoinType Coin) :
    SlotWithin profile.Chunk profile.masked profile.ratio := fun type value => by
  by_cases supported : profile.supports type = true
  · simpa only [Profile.masked, supported, ite_true] using profile.biased type supported value
  refine le_trans (le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ ?_)) zero_le
  intro chunk _
  simp [Profile.masked, supported]

/-- Where a profile permits a hearing process, its masked decoder draws exactly what its
decoder draws: every coin that the process may say is of a supported type. -/
theorem Profile.masked_blockFrom [∀ type, SampleableType (Coin type)]
    (profile : Profile CoinType Coin) {Message Transcript : Type} {capacity : Nat}
    (seed : Fin capacity → profile.Chunk) :
    (hearing : Hearing Message CoinType Coin Transcript) → {width remaining : Nat} →
      hearing.permitsWithin (fun type => profile.supports type = true) width remaining →
      (index : Nat) →
      hearing.blockFrom (slotDraw profile.Chunk capacity profile.masked) index seed =
        hearing.blockFrom (slotDraw profile.Chunk capacity profile.decode) index seed
  | .done _, _, _, _, _ => rfl
  | .reject, _, _, _, _ => rfl
  | .hear _, _, _, _, _ => rfl
  | .coin _ _, _, 0, held, _ => held.elim
  | .coin type next, _, _ + 1, held, index => by
    have same : slotDraw profile.Chunk capacity profile.masked index type seed =
        slotDraw profile.Chunk capacity profile.decode index type seed := by
      simp [slotDraw, Profile.masked, held.1]
    rw [Hearing.blockFrom, Hearing.blockFrom, same]
    cases slotDraw profile.Chunk capacity profile.decode index type seed with
    | none => rfl
    | some value => simp only [profile.masked_blockFrom seed (next value) (held.2 value)]

/-- The masked decoder misses at a supported type exactly as the decoder does. -/
theorem Profile.masked_miss [∀ type, SampleableType (Coin type)]
    (profile : Profile CoinType Coin) {type : CoinType} (supported : profile.supports type = true) :
    slotMiss profile.Chunk profile.masked type = slotMiss profile.Chunk profile.decode type := by
  simp only [slotMiss, Profile.masked, supported, ite_true]

/-- **The miss of a block of a profile.** Where a profile permits a hearing process, a uniform
seed of the capacity gives no coins for the block at which the process stands with at most the
capacity times the miss of a slot. -/
theorem Profile.failure [∀ type, SampleableType (Coin type)] (profile : Profile CoinType Coin)
    {Message Transcript : Type} (hearing : Hearing Message CoinType Coin Transcript)
    (allowed : profile.permits hearing) :
    Pr{let seed ← $ᵗ (Fin profile.capacity → profile.Chunk)}[
      hearing.blockFrom (slotDraw profile.Chunk profile.capacity profile.masked) 0 seed = none] ≤
      profile.capacity * profile.miss :=
  slotDraw_failure_of_permits profile.Chunk profile.capacity profile.masked
    (fun type => profile.supports type = true) profile.miss
    (fun type supported => (profile.masked_miss supported).trans_le
      (profile.missed type supported))
    hearing le_rfl allowed

end

end Demonstrandum
