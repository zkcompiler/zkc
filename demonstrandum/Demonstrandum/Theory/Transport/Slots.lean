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

A block of slots is within the bias of a slot to the power of the capacity of uniform coins
(`slotDraw_within`), and so the slots are a `Drawing` (`Drawing.slots`).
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

/-! ## The bias of a block of slots

A block of slots is within the bias of a slot to the power of the capacity, by an induction
over the block in which the uniform seed is split at its first slot into a uniform chunk and a
uniform seed of one slot fewer. A later coin's type may depend on the earlier coins of the
block, so the induction is over the hearing process, at every event of the coins. -/

public section

/-- The chance of two events of the two parts of a uniform pair is the product of the chances
of the two. -/
theorem prEvent_uniform_pair {First Second : Type} [SampleableType First]
    [SampleableType Second] (first : First → Prop) (second : Second → Prop) :
    Pr{let pair ← $ᵗ (First × Second)}[first pair.1 ∧ second pair.2] =
      Pr{let one ← $ᵗ First}[first one] * Pr{let other ← $ᵗ Second}[second other] := by
  classical
  let := Fintype.ofFinite First
  let := Fintype.ofFinite Second
  rw [SampleableType.prEvent_uniformSample, ← Finset.univ_product_univ,
    Finset.filter_product first second, Finset.card_product, Fintype.card_prod, Nat.cast_mul,
    Nat.cast_mul,
    ENNReal.mul_div_mul_comm (Or.inr (ENNReal.natCast_ne_top _))
      (Or.inl (ENNReal.natCast_ne_top _)), SampleableType.prEvent_uniformSample,
    SampleableType.prEvent_uniformSample]

/-- The chances of the values that a uniform chunk decodes to sum to at most one. -/
theorem prEvent_decoded_sum_le_one {Chunk Value : Type} [SampleableType Chunk] [Fintype Value]
    (decode : Chunk → Option Value) :
    ∑ value, Pr{let chunk ← $ᵗ Chunk}[decode chunk = some value] ≤ 1 := by
  classical
  have whole : Pr{let _ ← (decode <$> ($ᵗ Chunk : ProbComp Chunk)) >>=
      fun _ => (pure () : ProbComp Unit)}[True] ≤ 1 := prEvent_le_one _
  rw [prEvent_bind_eq_sum_fintype, Fintype.sum_option] at whole
  simp only [prEvent_pure, ite_true, mul_one, prEvent_map] at whole
  exact le_add_self.trans whole

variable {Chunk Message Transcript : Type}
  (decode : (type : CoinType) → Chunk → Option (Coin type)) {capacity : Nat} {type : CoinType}
  (next : Coin type → Hearing Message CoinType Coin Transcript)
  (event : Path Message CoinType Coin → Prop)

/-- The chance of an event of a block that starts with a coin, split at the first slot: at most
the sum over the values of the coin of the chance that the first slot decodes to the value
times the chance of the event at the rest, from a seed of one slot fewer. -/
theorem slotDraw_coin_le [SampleableType Chunk] [Fintype (Coin type)] (capacity : Nat) :
    Pr{let seed ← $ᵗ (Fin (capacity + 1) → Chunk)}[∃ coins after,
        Hearing.blockFrom (slotDraw Chunk (capacity + 1) decode) 0 (.coin type next) seed =
          some (coins, after) ∧ event coins] ≤
      ∑ value, Pr{let chunk ← $ᵗ Chunk}[decode type chunk = some value] *
        Pr{let seed ← $ᵗ (Fin capacity → Chunk)}[∃ coins after,
          Hearing.blockFrom (slotDraw Chunk capacity decode) 0 (next value) seed =
            some (coins, after) ∧ event (.coin type value :: coins)] := by
  let split := Fin.consEquiv (fun _ : Fin (capacity + 1) => Chunk)
  let both := fun (value : Coin type) (parts : Chunk × (Fin capacity → Chunk)) =>
    decode type parts.1 = some value ∧ ∃ coins after,
      Hearing.blockFrom (slotDraw Chunk capacity decode) 0 (next value) parts.2 =
        some (coins, after) ∧ event (.coin type value :: coins)
  rw [← SampleableType.prEvent_uniformSample_equiv split]
  refine (prEvent_mono _ _ _ ?_).trans
    ((prEvent_exists_finset_le Finset.univ _ both).trans_eq ?_)
  · rintro ⟨chunk, rest⟩ ⟨coins, after, found, holds⟩
    change Hearing.blockFrom (slotDraw Chunk (capacity + 1) decode) 0 (.coin type next)
      (Fin.cons chunk rest) = _ at found
    rw [Hearing.blockFrom, slotDraw_of_lt _ _ _ (Nat.zero_lt_succ capacity)] at found
    have first : (Fin.cons chunk rest : Fin (capacity + 1) → Chunk)
        ⟨0, Nat.zero_lt_succ capacity⟩ = chunk :=
      Fin.cons_zero (α := fun _ : Fin (capacity + 1) => Chunk) chunk rest
    rw [first] at found
    cases decoded : decode type chunk with
    | none => simp [decoded] at found
    | some value =>
      simp only [decoded, Hearing.blockFrom_slotDraw_cons] at found
      cases later : (next value).blockFrom (slotDraw Chunk capacity decode) 0 rest with
      | none => simp [later] at found
      | some pair =>
        cases pair
        simp only [later, Option.some.injEq, Prod.mk.injEq] at found
        obtain ⟨rfl, rfl⟩ := found
        exact ⟨value, Finset.mem_univ _, decoded, _, _, later, holds⟩
  · exact Finset.sum_congr rfl fun value _ =>
      prEvent_uniform_pair (fun chunk => decode type chunk = some value)
        (fun rest => ∃ coins after,
          Hearing.blockFrom (slotDraw Chunk capacity decode) 0 (next value) rest =
            some (coins, after) ∧ event (.coin type value :: coins))

/-- The chance of an event of a block that starts with a coin, under uniform coins: the sum
over the values of the coin of the chance of the value times the chance of the event at the
rest. -/
theorem Hearing.block_coin_prEvent [∀ type, SampleableType (Coin type)]
    [Fintype (Coin type)] :
    Pr{let drawn ← Hearing.block (.coin type next)}[event drawn.1] =
      ∑ value, Pr{let drawn ← $ᵗ (Coin type)}[drawn = value] *
        Pr{let drawn ← (next value).block}[event (.coin type value :: drawn.1)] := by
  simp only [Hearing.block]
  rw [prEvent_bind_eq_sum_fintype]
  refine Finset.sum_congr rfl (fun value _ => ?_)
  congr 1
  let prepend :=
    fun rest : Path Message CoinType Coin × Hearing Message CoinType Coin Transcript =>
      (.coin type value :: rest.1, rest.2)
  change Pr{let drawn ← (next value).block >>= (pure ∘ prepend)}[event drawn.1] = _
  rw [← map_eq_bind_pure_comp, prEvent_map]

variable [SampleableType Chunk] [∀ type, SampleableType (Coin type)]

/-- A block of slots that starts with a coin: the ratio of the first slot at the coin's type
and the ratio of the rest multiply. -/
theorem DrawWithin.slots_coin {ratio tailRatio : ENNReal}
    (head : ∀ value, Pr{let chunk ← $ᵗ Chunk}[decode type chunk = some value] ≤
      ratio * Pr{let drawn ← $ᵗ (Coin type)}[drawn = value])
    (tail : ∀ value, DrawWithin (slotDraw Chunk capacity decode) tailRatio (next value)) :
    DrawWithin (slotDraw Chunk (capacity + 1) decode) (ratio * tailRatio) (.coin type next) := by
  classical
  let := Fintype.ofFinite (Coin type)
  intro event
  rw [Hearing.block_coin_prEvent]
  refine (slotDraw_coin_le decode next event capacity).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun value _ => ?_
  exact (mul_le_mul' (head value) (tail value _)).trans_eq (mul_mul_mul_comm _ _ _ _)

/-- A hearing process that does not stand at a coin draws no coin, and its slots are within
any ratio of at least one. -/
theorem DrawWithin.slots_of_not_atCoin {ratio : ENNReal}
    {hearing : Hearing Message CoinType Coin Transcript} (one : 1 ≤ ratio)
    (stands : hearing.atCoin = false) :
    DrawWithin (slotDraw Chunk capacity decode) ratio hearing := by
  classical
  intro event
  have drawn : hearing.block = pure ([], hearing) := by
    cases hearing <;> first | rfl | cases stands
  rw [drawn, prEvent_pure]
  by_cases holds : event []
  · simp only [holds, ite_true, mul_one]
    exact (prEvent_le_one _).trans one
  · rw [prEvent_eq_zero_of_forall_not]
    · exact zero_le
    · intro seed
      have same : hearing.blockFrom (slotDraw Chunk capacity decode) 0 seed =
          some ([], hearing) := by
        cases hearing <;> first | rfl | cases stands
      simp [same, holds]

/-- A block that starts with a coin is never drawn from a seed of no slot. -/
theorem DrawWithin.slots_of_no_slot (ratio : ENNReal) :
    DrawWithin (slotDraw Chunk 0 decode) ratio (.coin type next) := by
  intro event
  rw [prEvent_eq_zero_of_forall_not]
  · exact zero_le
  · intro seed
    simp [Hearing.blockFrom, slotDraw]

end

public section

/-- A block of slots is within the bias to the power of the capacity of uniform coins. The
slots are independent and uniform, so a block of coins at most the capacity is drawn with the
product of the chances of its coins from their slots, each at most the ratio times its chance
under a uniform coin; a block longer than the capacity is never drawn, which adds nothing.
The ratio is at least one so that a shorter block is within it too. A hearing process that
does not stand at a coin draws no coin, and is within any ratio of at least one. -/
theorem slotDraw_within [∀ type, SampleableType (Coin type)] (Chunk : Type)
    [SampleableType Chunk] (capacity : Nat)
    (decode : (type : CoinType) → Chunk → Option (Coin type)) (ratio : ENNReal)
    (one : 1 ≤ ratio) (each : SlotWithin Chunk decode ratio) {Message Transcript : Type}
    (hearing : Hearing Message CoinType Coin Transcript) :
    DrawWithin (slotDraw Chunk capacity decode) (ratio ^ capacity) hearing := by
  induction capacity generalizing hearing with
  | zero =>
    cases hearing with
    | coin type next => exact DrawWithin.slots_of_no_slot decode next _
    | _ => exact DrawWithin.slots_of_not_atCoin decode (one_le_pow₀ one) rfl
  | succ capacity step =>
    cases hearing with
    | coin type next =>
      rw [pow_succ']
      exact DrawWithin.slots_coin decode next (each type) fun value => step (next value)
    | _ => exact DrawWithin.slots_of_not_atCoin decode (one_le_pow₀ one) rfl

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
