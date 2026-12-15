module

public import Demonstrandum.Theory.Interaction
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.EvalDist.ProbabilityBounds
import Mathlib.Data.Fin.Tuple.Basic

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

What a profile permits over a hearing process is bounded statically (`Hearing.permits`): a
block of every branch has at most a number of coins, each of a type that is ok, and a heard
value opens a new block. A later coin's type may depend on an earlier coin of the same block, so
what is permitted is a predicate over the process, not a list of types. The static bound on the
coins of a block alone (`Hearing.coinsAtMost`) is what is permitted where every type is ok.
Where the width is at most the capacity and the decoder never misses, the coins of a block are
always drawn (`Hearing.blockFrom_slotDraw_isSome_of_permits`): no block runs past the slots.

The slot at an index within the capacity of a uniform seed is a uniform chunk, so a uniform seed
gives no coin there exactly as often as the decoder misses (`slotDraw_miss`). The miss of a block
is local (`slotDraw_failure`): where a block is permitted with a number of coins left within the
capacity and each type that is ok misses with at most a chance, a uniform seed gives no coins with
at most that number times the chance. A type that is not ok bounds nothing: a decoder may miss at
it always, and a coin type wider than every slot is such a type.

SKELETON: real for the draw, the bias and the miss of a slot, the static bound and the miss of a
block. Owed, at the end: that a block of slots is within the bias to the power of the capacity
of uniform coins, and so the drawing of slots as a `Drawing`.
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

/-- What a profile permits over a hearing process: no block of any branch has more coins than
the width, and every coin is of a type that is ok. `remaining` is the number of coins still
allowed in the open block, and a heard value opens a new block of the width. -/
def Hearing.permitsWithin {Message Transcript : Type} (ok : CoinType → Prop) :
    Hearing Message CoinType Coin Transcript → (width remaining : Nat) → Prop
  | .done _, _, _ => True
  | .reject, _, _ => True
  | .hear next, width, _ => ∀ message, (next message).permitsWithin ok width width
  | .coin _ _, _, 0 => False
  | .coin type next, width, remaining + 1 =>
    ok type ∧ ∀ value, (next value).permitsWithin ok width remaining

/-- What a profile permits over a hearing process: no block of any branch has more coins than
the width, each of a type that is ok. -/
def Hearing.permits {Message Transcript : Type} (ok : CoinType → Prop)
    (hearing : Hearing Message CoinType Coin Transcript) (width : Nat) : Prop :=
  hearing.permitsWithin ok width width

/-- No block of any branch of a hearing process has more coins than the width: what is
permitted where every type is ok. -/
def Hearing.coinsAtMost {Message Transcript : Type}
    (hearing : Hearing Message CoinType Coin Transcript) (width : Nat) : Prop :=
  hearing.permits (fun _ => True) width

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

/-- What is permitted stays permitted at a larger width, with more coins left in the open block
and with more types that are ok. -/
theorem Hearing.permitsWithin_mono {Message Transcript : Type} {ok ok' : CoinType → Prop}
    (wider : ∀ type, ok type → ok' type) :
    (hearing : Hearing Message CoinType Coin Transcript) →
      {width remaining width' remaining' : Nat} → hearing.permitsWithin ok width remaining →
        width ≤ width' → remaining ≤ remaining' → hearing.permitsWithin ok' width' remaining'
  | .done _, _, _, _, _, _, _, _ => trivial
  | .reject, _, _, _, _, _, _, _ => trivial
  | .hear next, _, _, _, _, held, larger, _ => fun message =>
    permitsWithin_mono wider (next message) (held message) larger larger
  | .coin type next, _, _ + 1, _, _ + 1, held, larger, more =>
    ⟨wider type held.1, fun value =>
      permitsWithin_mono wider (next value) (held.2 value) larger (Nat.le_of_succ_le_succ more)⟩
  | .coin _ _, _, _ + 1, _, 0, _, _, more => absurd more (Nat.not_succ_le_zero _)
  | .coin _ _, _, 0, _, _, held, _, _ => held.elim

/-- What is permitted at a width is permitted at every larger width. -/
theorem Hearing.permits.mono {Message Transcript : Type} {ok : CoinType → Prop}
    {hearing : Hearing Message CoinType Coin Transcript} {width larger : Nat}
    (held : hearing.permits ok width) (le : width ≤ larger) : hearing.permits ok larger :=
  hearing.permitsWithin_mono (fun _ held => held) held le le

/-- The static bound at a width holds at every larger width. -/
theorem Hearing.coinsAtMost.mono {Message Transcript : Type}
    {hearing : Hearing Message CoinType Coin Transcript} {width larger : Nat}
    (held : hearing.coinsAtMost width) (le : width ≤ larger) : hearing.coinsAtMost larger :=
  Hearing.permits.mono held le

/-- What a profile permits is within the static bound of the same width. -/
theorem Hearing.permits.coinsAtMost {Message Transcript : Type} {ok : CoinType → Prop}
    {hearing : Hearing Message CoinType Coin Transcript} {width : Nat}
    (held : hearing.permits ok width) : hearing.coinsAtMost width :=
  hearing.permitsWithin_mono (fun _ _ => trivial) held le_rfl le_rfl

/-- With a decoder that never misses, a block with no more coins left than the slots after
its next index is always drawn. -/
theorem Hearing.blockFrom_slotDraw_isSome {Message Transcript Chunk : Type} {capacity : Nat}
    {decode : (type : CoinType) → Chunk → Option (Coin type)} {ok : CoinType → Prop}
    (total : ∀ type chunk, (decode type chunk).isSome) (seed : Fin capacity → Chunk) :
    (hearing : Hearing Message CoinType Coin Transcript) → {width remaining index : Nat} →
      hearing.permitsWithin ok width remaining → index + remaining ≤ capacity →
        (hearing.blockFrom (slotDraw Chunk capacity decode) index seed).isSome
  | .done _, _, _, _, _, _ => rfl
  | .reject, _, _, _, _, _ => rfl
  | .hear _, _, _, _, _, _ => rfl
  | .coin _ _, _, 0, _, held, _ => held.elim
  | .coin type next, _, remaining + 1, index, held, fits => by
    have inside : index < capacity := by omega
    obtain ⟨value, decoded⟩ := Option.isSome_iff_exists.mp (total type (seed ⟨index, inside⟩))
    have rest := blockFrom_slotDraw_isSome total seed (next value) (index := index + 1)
      (held.2 value) (by omega)
    obtain ⟨found, rest⟩ := Option.isSome_iff_exists.mp rest
    simp [Hearing.blockFrom, slotDraw_of_lt decode type seed inside, decoded, rest]

/-- With a decoder that never misses and a width within the capacity, the coins of a block
that a profile permits are always drawn: no block runs past the slots. -/
theorem Hearing.blockFrom_slotDraw_isSome_of_permits {Message Transcript Chunk : Type}
    {capacity width : Nat} {decode : (type : CoinType) → Chunk → Option (Coin type)}
    {ok : CoinType → Prop} (total : ∀ type chunk, (decode type chunk).isSome)
    {hearing : Hearing Message CoinType Coin Transcript} (fits : hearing.permits ok width)
    (narrow : width ≤ capacity) (seed : Fin capacity → Chunk) :
    (hearing.blockFrom (slotDraw Chunk capacity decode) 0 seed).isSome :=
  hearing.blockFrom_slotDraw_isSome total seed fits (by omega)

/-- A seed of one slot more, read from its second slot, is the seed of the rest. -/
theorem slotDraw_cons {Chunk : Type} {capacity : Nat}
    (decode : (type : CoinType) → Chunk → Option (Coin type)) (first : Chunk)
    (rest : Fin capacity → Chunk) (index : Nat) (type : CoinType) :
    slotDraw Chunk (capacity + 1) decode (index + 1) type (Fin.cons first rest) =
      slotDraw Chunk capacity decode index type rest := by
  by_cases inside : index < capacity
  · rw [slotDraw_of_lt _ _ _ (Nat.succ_lt_succ inside), slotDraw_of_lt _ _ _ inside]
    exact congrArg (decode type)
      (Fin.cons_succ (α := fun _ : Fin (capacity + 1) => Chunk) first rest ⟨index, inside⟩)
  rw [slotDraw_of_le _ _ _ (by omega), slotDraw_of_le _ _ _ (by omega)]

/-- A block drawn from the second slot of a seed of one slot more is the block drawn from the
first slot of the rest. -/
theorem Hearing.blockFrom_slotDraw_cons {Message Transcript Chunk : Type} {capacity : Nat}
    (decode : (type : CoinType) → Chunk → Option (Coin type)) (first : Chunk)
    (rest : Fin capacity → Chunk) (hearing : Hearing Message CoinType Coin Transcript)
    (index : Nat) :
    hearing.blockFrom (slotDraw Chunk (capacity + 1) decode) (index + 1) (Fin.cons first rest) =
      hearing.blockFrom (slotDraw Chunk capacity decode) index rest := by
  induction hearing generalizing index with
  | done | reject | hear => rfl
  | coin type next ih =>
    rw [Hearing.blockFrom, Hearing.blockFrom, slotDraw_cons]
    cases slotDraw Chunk capacity decode index type rest with
    | none => rfl
    | some value => simp only [ih value]

/-- Where the first slot decodes to a coin, the block misses exactly where the block after that
coin misses from the rest of the seed. -/
theorem Hearing.blockFrom_slotDraw_none_cons {Message Transcript Chunk : Type} {capacity : Nat}
    (decode : (type : CoinType) → Chunk → Option (Coin type)) (first : Chunk)
    (rest : Fin capacity → Chunk) {type : CoinType}
    (next : Coin type → Hearing Message CoinType Coin Transcript) {value : Coin type}
    (decoded : decode type first = some value) :
    (Hearing.coin type next).blockFrom (slotDraw Chunk (capacity + 1) decode) 0
        (Fin.cons first rest) = none ↔
      (next value).blockFrom (slotDraw Chunk capacity decode) 0 rest = none := by
  rw [Hearing.blockFrom, slotDraw_of_lt _ _ _ (Nat.zero_lt_succ capacity)]
  have head : (Fin.cons first rest : Fin (capacity + 1) → Chunk) ⟨0, Nat.zero_lt_succ capacity⟩ =
      first := Fin.cons_zero (α := fun _ : Fin (capacity + 1) => Chunk) first rest
  rw [head, decoded]
  simp only [Hearing.blockFrom_slotDraw_cons]
  cases (next value).blockFrom (slotDraw Chunk capacity decode) 0 rest <;> simp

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

end

public section

/-- An event of a first draw is not changed by a second draw that it does not read. -/
theorem prEvent_bind_unused {α β : Type} (first : ProbComp α) (second : ProbComp β)
    (event : α → Prop) :
    Pr{let x ← first; let _ ← second}[event x] = Pr{let x ← first}[event x] := by
  have drop : ∀ x, Pr{let _ ← second}[event x] = Pr{let y ← (pure x : ProbComp α)}[event y] :=
    fun x => by
      rw [map_eq_bind_pure_comp]
      exact OracleComp.prEvent_bind_const _ _
  simpa only [prEvent_norm] using prEvent_bind_congr_of_forall first (fun _ => second)
    (fun x => (pure x : ProbComp α)) (fun x _ => event x) (fun _ y => event y) drop

/-- **The miss of a slot at an index within the capacity**: a uniform seed gives no coin there
exactly as often as a uniform chunk decodes to none, since the slot at that index of a uniform
seed is a uniform chunk, whatever the other slots are. -/
theorem slotDraw_miss (Chunk : Type) [SampleableType Chunk] (capacity : Nat)
    (decode : (type : CoinType) → Chunk → Option (Coin type)) {index : Nat}
    (inside : index < capacity) (type : CoinType) :
    Pr{let seed ← $ᵗ (Fin capacity → Chunk)}[slotDraw Chunk capacity decode index type seed = none] =
      slotMiss Chunk decode type := by
  obtain ⟨others, rfl⟩ : ∃ others, capacity = others + 1 := ⟨capacity - 1, by omega⟩
  have split := SampleableType.prEvent_uniformSample_pair_of_bijective
    (g := fun (chunk : Chunk) (rest : Fin others → Chunk) =>
      (Fin.insertNth (⟨index, inside⟩ : Fin (others + 1)) chunk rest : Fin (others + 1) → Chunk))
    (Fin.insertNthEquiv (fun _ : Fin (others + 1) => Chunk) ⟨index, inside⟩).bijective
    (fun seed => slotDraw Chunk (others + 1) decode index type seed = none)
  rw [← split]
  simp only [slotDraw_of_lt decode type _ inside, Fin.insertNth_apply_same]
  exact prEvent_bind_unused _ _ (fun chunk => decode type chunk = none)

/-- **The miss of a block of slots.** Where a profile permits a block with a number of coins left
within the capacity, and each type that is ok misses with at most a chance, a uniform seed gives
no coins with at most that number times the chance. The block misses only where one of its slots
misses, at the type that the coins before it select, and each slot is uniform whatever the slots
before it are. The types that are not ok bound nothing. -/
theorem slotDraw_failure (Chunk : Type) [SampleableType Chunk]
    (decode : (type : CoinType) → Chunk → Option (Coin type)) (ok : CoinType → Prop)
    (miss : ENNReal) (misses : ∀ type, ok type → slotMiss Chunk decode type ≤ miss)
    {Message Transcript : Type} :
    (hearing : Hearing Message CoinType Coin Transcript) → {capacity width remaining : Nat} →
      remaining ≤ capacity → hearing.permitsWithin ok width remaining →
      Pr{let seed ← $ᵗ (Fin capacity → Chunk)}[
        hearing.blockFrom (slotDraw Chunk capacity decode) 0 seed = none] ≤ remaining * miss
  | .done _, _, _, _, _, _ => by
    refine le_trans (le_of_eq ((SampleableType.prEvent_uniformSample_eq_zero_iff _).mpr ?_)) zero_le
    intro seed; simp [Hearing.blockFrom]
  | .reject, _, _, _, _, _ => by
    refine le_trans (le_of_eq ((SampleableType.prEvent_uniformSample_eq_zero_iff _).mpr ?_)) zero_le
    intro seed; simp [Hearing.blockFrom]
  | .hear _, _, _, _, _, _ => by
    refine le_trans (le_of_eq ((SampleableType.prEvent_uniformSample_eq_zero_iff _).mpr ?_)) zero_le
    intro seed; simp [Hearing.blockFrom]
  | .coin _ _, _, _, 0, _, held => held.elim
  | .coin _ _, 0, _, _ + 1, fits, _ => absurd fits (Nat.not_succ_le_zero _)
  | .coin type next, capacity + 1, width, remaining + 1, fits, held => by
    obtain ⟨here, rest⟩ := held
    let event := fun seed : Fin (capacity + 1) → Chunk =>
      (Hearing.coin type next).blockFrom (slotDraw Chunk (capacity + 1) decode) 0 seed = none
    let draw := fun first : Chunk => do
      let others ← ($ᵗ (Fin capacity → Chunk) : ProbComp _)
      pure (Fin.cons first others : Fin (capacity + 1) → Chunk)
    have split : Pr{let seed ← $ᵗ Chunk >>= draw}[event seed] =
        Pr{let seed ← $ᵗ (Fin (capacity + 1) → Chunk)}[event seed] := by
      simpa only [draw, prEvent_norm] using
        SampleableType.prEvent_uniformSample_pair_of_bijective
          (g := fun (first : Chunk) (others : Fin capacity → Chunk) =>
            (Fin.cons first others : Fin (capacity + 1) → Chunk))
          (Fin.consEquiv (fun _ : Fin (capacity + 1) => Chunk)).bijective event
    change Pr{let seed ← $ᵗ (Fin (capacity + 1) → Chunk)}[event seed] ≤ _
    rw [← split, Nat.cast_succ, add_mul, one_mul, add_comm _ miss]
    refine le_trans (prEvent_bind_le_prEvent_add _ draw (fun first => decode type first = none)
      event ?_) (add_le_add (misses type here) le_rfl)
    intro first decodes
    obtain ⟨value, decoded⟩ := Option.ne_none_iff_exists'.mp decodes
    have same : ∀ others : Fin capacity → Chunk, event (Fin.cons first others) ↔
        (next value).blockFrom (slotDraw Chunk capacity decode) 0 others = none :=
      fun others => Hearing.blockFrom_slotDraw_none_cons decode first others next decoded
    simp only [draw, prEvent_norm, same]
    exact slotDraw_failure Chunk decode ok miss misses (next value) (Nat.le_of_succ_le_succ fits)
      (rest value)

/-- The miss of a block of slots that a profile permits at a width within the capacity. -/
theorem slotDraw_failure_of_permits (Chunk : Type) [SampleableType Chunk] (capacity : Nat)
    (decode : (type : CoinType) → Chunk → Option (Coin type)) (ok : CoinType → Prop)
    (miss : ENNReal) (misses : ∀ type, ok type → slotMiss Chunk decode type ≤ miss)
    {Message Transcript : Type} (hearing : Hearing Message CoinType Coin Transcript)
    {width : Nat} (narrow : width ≤ capacity) (allowed : hearing.permits ok width) :
    Pr{let seed ← $ᵗ (Fin capacity → Chunk)}[
      hearing.blockFrom (slotDraw Chunk capacity decode) 0 seed = none] ≤ width * miss :=
  slotDraw_failure Chunk decode ok miss misses hearing narrow allowed

end

end Demonstrandum
