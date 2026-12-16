module

public import Demonstrandum.Bridge.Reading
public import Demonstrandum.Bridge.Address
public import Demonstrandum.Theory.Interaction.Reads
public import Demonstrandum.Theory.Transport.Slots
public import Demonstrandum.Theory.Transport.Stream
public import Demonstrandum.Semantics.Spec.Format
public import Demonstrandum.Bridge.UniformRead

/-!
# A program heard over chunks of bytes

Deployed code hears a proof as chunks of bytes. A node of a verifier's program that hears
reads its chunk at its own type, and hears it only where the chunk is exactly one value of
the type (`chunkReader`). A coin of a block is read from a slot of bytes of a seed, at its
own type (`slotCoin`). These are the reader and the decoder that the line of a verifier uses;
nothing here is about a package or a wrapper.

The program heard over chunks is the program heard over universal values, read node by node
(`hearingOfBy_reads`): a chunk that reads at a node is the universal form of its value
there, and a chunk that does not read is a rejection. The reading is strict at both readers, so
an end of the program with no result is a rejection at both, and whether the program ends with
a verdict on every path is a fact about the program (`EndsByVerdict`), at no reader. So a round-by-round record that an
author writes over values is a record over chunks (`RoundByRound.ofReads`), and no type is
written on the wire.

The interaction of a hearing program and a decision in hand, over chunks
(`chunkInteraction`), the cell that the line asks at a root and at the naturals of a run
(`taggedLine`, the address of `Demonstrandum.Bridge.Address` at the tag, the naturals and the
claim's bytes) and what is read of what a player gives (`taggedRead`) are what the equation of a
verifier's run is stated with. The claim of the line is the tag with the claim: the interaction
of the line is the interaction of the claim, read through the second projection. Two lists of
naturals give no common cell (`taggedLine_naturals`).

A bounded coin is read from the low bytes of a slot, as many as its bits need, kept to those
bits, and a value not below the size is rejected. So a slot of uniform bytes misses a bounded
coin with the share of the values of its bits that are not below the size (`slotMiss_bounded`):
never where the size is a power of two (`slotMiss_bounded_pow`), and with a chance below one half
(`slotMiss_bounded_lt_half`). Each value below the size has the chance of one value of the bits
(`slotHit_bounded`), at most its chance under a uniform coin of the size.

A slot of uniform bytes is within the ratio one of a uniform coin at every coin type of a
vocabulary with no primitive coin type (`slotCoin_within`): the read of such a type takes a
fixed number of bytes and gives every coin with one chance (`readCoin_uniform`, over
`Demonstrandum.Bridge.UniformRead`).

SKELETON: real. Owed and not stated: the bias of a slot with a primitive coin type, from a law
of the format of its coins, and the miss of a slot at a coin type that is not bounded.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {vocabulary : Vocabulary}

/-- The reader of chunks of bytes at a profile: a chunk is read at the type of the node, and
only where it is exactly one value of the type. -/
def chunkReader (I : Interpretation vocabulary) (profile : Nat) : Reader I (List UInt8) :=
  fun type chunk =>
    match readValue I.formats profile type chunk with
    | some (value, []) => some value
    | _ => none

/-- A node of a program heard by a reader is the node heard over universal values, read by
the universal form of what the reader reads. -/
def hearingAtBy_reads (I : Interpretation vocabulary) {Other α : Type} (read : Reader I Other)
    (operation : Operation I)
    {heard : El I.carrier operation.reply →
      Hearing Other (CoinTypeOf vocabulary) (CoinOf I) α}
    {next : El I.carrier operation.reply →
      Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) α}
    (reads : ∀ reply, Hearing.Reads (heard reply) (next reply)) :
    Hearing.Reads (hearingAtBy I read operation heard) (hearingAt I operation next) := by
  unfold hearingAt hearingAtBy
  split
  · refine .hear (fun other => (read operation.reply other).map (encode I.carrier operation.reply))
      (fun other message found => ?_) (fun other refused => ?_)
    · cases value : read operation.reply other with
      | none => rw [value] at found; cases found
      | some reply =>
        rw [value] at found
        cases found
        simp only [decode_encode]
        exact reads reply
    · cases value : read operation.reply other with
      | none => rfl
      | some reply => rw [value] at refused; cases refused
  · split
    · rename_i coin
      obtain ⟨declaration, naturals, types, admitted, arguments⟩ := operation
      have same := declaration_of_key Core.coin declaration naturals types admitted rfl coin
      subst same
      exact .coin reads
    · exact .reject

/-- A program heard by a reader is the program heard over universal values, read node by
node. -/
def hearingOfBy_reads (I : Interpretation vocabulary) {Other α : Type} (read : Reader I Other)
    (process : Process I α) :
    Hearing.Reads (hearingOfBy I read process) (hearingOf I process) :=
  OracleComp.construct
    (C := fun process => Hearing.Reads (hearingOfBy I read process) (hearingOf I process))
    (fun result => .done result)
    (fun asked after reads =>
      match asked, after, reads with
      | .inl operation, _, reads => hearingAtBy_reads I read operation reads
      | .inr _, _, _ => .reject)
    process

/-- Whether a process ends with a verdict on every path: every end of it is its value or a
rejection, and none is a stop or a fault. The strict hearing reads a stop as a rejection, and
the run of code does not reject there, so a statement that equates the two asks this of the
program that hears. -/
def EndsByVerdict {I : Interpretation vocabulary} {α : Type} : Process I α → Prop :=
  OracleComp.construct (C := fun _ => Prop) (fun _ => True)
    fun asked _ after =>
      match asked with
      | .inl _ => ∀ reply, after reply
      | .inr which => which = .reject

/-- The coin of a type from a slot of a seed, a number of bytes. -/
def slotCoin (I : Interpretation vocabulary) (width : Nat) (type : CoinTypeOf vocabulary)
    (slot : Fin width → Fin 256) : Option (CoinOf I type) :=
  (readCoin I.formats vocabulary.coinType type.val
    (List.ofFn fun byte => (slot byte).val.toUInt8)).map (·.1)

/-- The interaction over chunks of a program that hears and draws and of a decision, both in
hand: the hearing of a claim is the program's, read over chunks, and a transcript is accepted
where the decision of the claim and the transcript does not reject. -/
def chunkInteraction (I : Interpretation vocabulary) (profile : Nat) (hearing decision : Resolved)
    (naturals : List Nat) (claim : GroundTy) :
    Interaction (List UInt8) (CoinTypeOf vocabulary) (CoinOf I) (El I.carrier claim)
      (Val I.carrier) Unit where
  hearing stated := hearingOfBy I (chunkReader I profile)
    (meaning I hearing naturals [encode I.carrier claim stated])
  accepts stated transcript _ :=
    meaning I decision naturals [encode I.carrier claim stated, transcript] ≠ exit .reject

/-- The same interaction over universal values, which an author reasons about. -/
def valueInteraction (I : Interpretation vocabulary) (hearing decision : Resolved)
    (naturals : List Nat) (claim : GroundTy) :
    Interaction (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (El I.carrier claim)
      (Val I.carrier) Unit where
  hearing stated := hearingOf I (meaning I hearing naturals [encode I.carrier claim stated])
  accepts stated transcript _ :=
    meaning I decision naturals [encode I.carrier claim stated, transcript] ≠ exit .reject

/-- The cell of a tagged claim and the chunks heard, at a root and at the naturals of a run:
the frame of the root, the frame of the input, which is the frames of the tag, of the naturals
and of the claim's bytes, and the frames of the chunks. -/
def taggedLine (I : Interpretation vocabulary) (root : ByteArray) (profile : Nat)
    (naturals : List Nat) (claim : GroundTy) :
    (List UInt8 × El I.carrier claim) × List (List UInt8) → ByteArray :=
  fun key => ⟨(addressCell root.data.toList
    (taggedInput key.1.1 naturals (writeValue I.formats profile claim key.1.2)) key.2).toArray⟩

/-- What is read of a tag, a claim and the bytes of a proof: the tag with the claim, and the
chunks of the proof where it is chunks end to end. -/
def taggedRead (I : Interpretation vocabulary) (claim : GroundTy) :
    ElAll I.carrier [.bytes, claim, .bytes] →
      (List UInt8 × El I.carrier claim) × Option (List (List UInt8)) :=
  fun given => ((given.1.data.toList, given.2.1), chunkFrames.parse given.2.2.1.data.toList)

end

public section

variable {vocabulary : Vocabulary}

/-- The cell is written injectively at a root and naturals where the claim's bytes are. -/
theorem taggedLine_injective (I : Interpretation vocabulary) (root : ByteArray) (profile : Nat)
    (naturals : List Nat) (claim : GroundTy)
    (written : Function.Injective (writeValue I.formats profile claim)) :
    Function.Injective (taggedLine I root profile naturals claim) := by
  intro first second same
  have bytes := congrArg (fun line : ByteArray => line.data.toList) same
  simp only [taggedLine, List.toList_toArray] at bytes
  have parts := framedLine_injective_at chunkFrames chunkFrames chunkFrames root.data.toList
    (a₁ := (taggedInput first.1.1 naturals (writeValue I.formats profile claim first.1.2),
      first.2))
    (a₂ := (taggedInput second.1.1 naturals (writeValue I.formats profile claim second.1.2),
      second.2))
    bytes
  obtain ⟨tags, _, claims⟩ := taggedInput_injective (Prod.mk.inj parts).1
  exact Prod.ext (Prod.ext tags (written claims)) (Prod.mk.inj parts).2

/-- Two lists of naturals give no common cell at one root, whatever the tags, the claims and
the chunks heard: one verifier at two lists of naturals asks two different cells. -/
theorem taggedLine_naturals (I : Interpretation vocabulary) (root : ByteArray) (profile : Nat)
    {naturals naturals' : List Nat} (different : naturals ≠ naturals') (claim : GroundTy)
    (key key' : (List UInt8 × El I.carrier claim) × List (List UInt8)) :
    taggedLine I root profile naturals claim key ≠
      taggedLine I root profile naturals' claim key' := by
  intro same
  have bytes := congrArg (fun line : ByteArray => line.data.toList) same
  simp only [taggedLine, List.toList_toArray] at bytes
  have parts := framedLine_injective_at chunkFrames chunkFrames chunkFrames root.data.toList
    (a₁ := (taggedInput key.1.1 naturals (writeValue I.formats profile claim key.1.2), key.2))
    (a₂ := (taggedInput key'.1.1 naturals' (writeValue I.formats profile claim key'.1.2),
      key'.2))
    bytes
  exact different (taggedInput_injective (Prod.mk.inj parts).1).2.1

/-! ## The miss of a slot at a bounded coin -/

/-- A natural is below two to the power of its number of bits. -/
theorem lt_two_pow_bitLength (value : Nat) : value < 2 ^ bitLength value := by
  unfold bitLength
  split
  · simp_all
  · exact Nat.lt_log2_self

/-- A natural that is not zero is at least two to the power of one less than its number of
bits. -/
theorem two_pow_bitLength_le {value : Nat} (positive : value ≠ 0) :
    2 ^ (bitLength value - 1) ≤ value := by
  unfold bitLength
  simp only [positive, ↓reduceIte, Nat.add_sub_cancel]
  exact Nat.log2_self_le positive

/-- A natural of a number of bytes, read from the front of bytes that start with that many bytes
of a slot, is their value with the low byte first, and the bytes after them are left. -/
theorem readLittleEndian_ofFn (count : Nat) (low : Fin count → Fin 256) (rest : List UInt8) :
    readLittleEndian count (List.ofFn (fun byte => (low byte).val.toUInt8) ++ rest) =
      some ((finFunctionFinEquiv low : Nat), rest) := by
  induction count generalizing rest with
  | zero => simp [readLittleEndian]
  | succ count ih =>
    rw [List.ofFn_succ, List.cons_append, readLittleEndian, ih (fun byte => low byte.succ)]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
    rw [UInt8.toNat_ofNat_of_lt' (low 0).isLt, finFunctionFinEquiv_apply, finFunctionFinEquiv_apply,
      Fin.sum_univ_succ]
    simp [pow_succ, Finset.mul_sum, mul_comm, mul_left_comm]

/-- The bytes that a bounded coin reads span a power of two that is at least the power of two of
its bits. -/
private theorem range_split (bits count : Nat) (room : bits ≤ 8 * count) :
    2 ^ (8 * count - bits) * 2 ^ bits = 256 ^ count := by
  rw [← pow_add, Nat.sub_add_cancel room, pow_mul]
  norm_num

/-- A slot of `count` bytes and `rest` more, from the value of its first `count` bytes, split
into its quotient and its residue below two to the power of `bits`, and the bytes after them. -/
private def slotSplit (bits count rest : Nat) (room : bits ≤ 8 * count) :
    (Fin (2 ^ (8 * count - bits)) × Fin (2 ^ bits)) × (Fin rest → Fin 256) ≃
      (Fin (count + rest) → Fin 256) :=
  (((finProdFinEquiv.trans (finCongr (range_split bits count room))).trans
    finFunctionFinEquiv.symm).prodCongr (Equiv.refl _)).trans (Fin.appendEquiv count rest)

/-- The bounded coin of a slot is the residue of the value of the bytes that it reads, below two
to the power of its bits, where that residue is below the size, and none otherwise. -/
private theorem slotCoin_slotSplit (I : Interpretation vocabulary) {size bits count : Nat}
    (rest : Nat) (positive : 0 < size) (bitsIs : bitLength (size - 1) = bits)
    (countIs : (bits + 7) / 8 = count) (room : bits ≤ 8 * count)
    (split : (Fin (2 ^ (8 * count - bits)) × Fin (2 ^ bits)) × (Fin rest → Fin 256)) :
    slotCoin I (count + rest)
        (⟨.bounded size, by simpa [GroundTy.isCoin] using positive⟩ : CoinTypeOf vocabulary)
        (slotSplit bits count rest room split) =
      if below : split.1.2.val < size then some (⟨split.1.2.val, below⟩ : Fin size) else none := by
  have bytes : (fun byte => (slotSplit bits count rest room split byte).val.toUInt8) =
      Fin.append (fun byte => (finFunctionFinEquiv.symm (finCongr (range_split bits count room)
        (finProdFinEquiv split.1)) byte).val.toUInt8) (fun byte => (split.2 byte).val.toUInt8) := by
    funext byte
    refine Fin.addCases (fun low => ?_) (fun high => ?_) byte
    · simp [slotSplit, Fin.append_left]
    · simp [slotSplit, Fin.append_right]
  unfold slotCoin
  rw [bytes, List.ofFn_fin_append]
  simp only [readCoin]
  unfold readBelow
  simp only [bitsIs, countIs]
  rw [readLittleEndian_ofFn, Equiv.apply_symm_apply]
  simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
  have residue : (split.1.2.val + 2 ^ bits * split.1.1.val) % 2 ^ bits = split.1.2.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt split.1.2.isLt]
  simp only [residue]
  split <;> rfl

/-- **The miss of a slot at a bounded coin**: a slot of uniform bytes, wide enough for the bytes
that the coin reads, misses a coin below a size with the share of the values of its bits that
are not below the size. The value of the bytes read is uniform below a power of two that the
power of two of the bits divides, so its residue below the latter is uniform, and a residue not
below the size is rejected. -/
theorem slotMiss_bounded (I : Interpretation vocabulary) (width size : Nat) (positive : 0 < size)
    (fits : (bitLength (size - 1) + 7) / 8 ≤ width) :
    slotMiss (Fin width → Fin 256) (slotCoin I width)
        (⟨.bounded size, by simpa [GroundTy.isCoin] using positive⟩ : CoinTypeOf vocabulary) =
      ((2 ^ bitLength (size - 1) - size : Nat) : ENNReal) /
        ((2 ^ bitLength (size - 1) : Nat) : ENNReal) := by
  obtain ⟨rest, rfl⟩ : ∃ rest, width = (bitLength (size - 1) + 7) / 8 + rest :=
    ⟨_, (Nat.add_sub_cancel' fits).symm⟩
  unfold slotMiss
  rw [← SampleableType.prEvent_uniformSample_equiv (slotSplit (bitLength (size - 1))
    ((bitLength (size - 1) + 7) / 8) rest (by omega))]
  simp only [slotCoin_slotSplit I rest positive rfl rfl]
  rw [prEvent_congr _ _ (fun split => size ≤ split.1.2.val) fun split => by
    split
    · rename_i below
      simp only [reduceCtorEq, false_iff, not_le]
      exact below
    · exact ⟨fun _ => by omega, fun _ => rfl⟩]
  rw [SampleableType.prEvent_uniformSample_prod]
  dsimp only
  refine (prEvent_bind_unused _ _ (fun first : Fin (2 ^ (8 * ((bitLength (size - 1) + 7) / 8) -
    bitLength (size - 1))) × Fin (2 ^ bitLength (size - 1)) => size ≤ first.2.val)).trans ?_
  rw [SampleableType.prEvent_uniformSample_prod]
  dsimp only
  erw [OracleComp.prEvent_bind_const]
  rw [SampleableType.prEvent_uniformSample, Fintype.card_fin]
  congr 2
  have whole := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 ^ bitLength (size - 1))))) (fun value => value.val < size)
  rw [Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin] at whole
  have below := lt_two_pow_bitLength (size - 1)
  simp only [not_lt] at whole
  omega

/-- **Each value of a slot at a bounded coin**: a slot of uniform bytes, wide enough for the
bytes that the coin reads, gives each value below the size with the chance of one value of its
bits. That is at most the chance of the value under a uniform coin below the size, so a slot is
within the ratio one of a uniform coin at a bounded coin type. -/
theorem slotHit_bounded (I : Interpretation vocabulary) (width size : Nat) (positive : 0 < size)
    (fits : (bitLength (size - 1) + 7) / 8 ≤ width) (value : Fin size) :
    Pr{let slot ← $ᵗ (Fin width → Fin 256)}[slotCoin I width
        (⟨.bounded size, by simpa [GroundTy.isCoin] using positive⟩ : CoinTypeOf vocabulary) slot =
          some value] =
      ((2 ^ bitLength (size - 1) : Nat) : ENNReal)⁻¹ := by
  obtain ⟨rest, rfl⟩ : ∃ rest, width = (bitLength (size - 1) + 7) / 8 + rest :=
    ⟨_, (Nat.add_sub_cancel' fits).symm⟩
  have fitsValue : value.val < 2 ^ bitLength (size - 1) :=
    lt_of_lt_of_le value.isLt (by have := lt_two_pow_bitLength (size - 1); omega)
  rw [← SampleableType.prEvent_uniformSample_equiv (slotSplit (bitLength (size - 1))
    ((bitLength (size - 1) + 7) / 8) rest (by omega))]
  simp only [slotCoin_slotSplit I rest positive rfl rfl]
  rw [prEvent_congr _ _ (fun split => split.1.2 = ⟨value.val, fitsValue⟩) fun split => by
    split
    · rename_i below
      simp only [Fin.ext_iff]
      exact ⟨fun same => congrArg Fin.val (Option.some.inj same : (⟨_, below⟩ : Fin size) = value),
        fun same => congrArg some (Fin.ext same : (⟨_, below⟩ : Fin size) = value)⟩
    · rename_i above
      simp only [reduceCtorEq, false_iff, Fin.ext_iff]
      exact fun same => above (same ▸ value.isLt)]
  rw [SampleableType.prEvent_uniformSample_prod]
  dsimp only
  refine (prEvent_bind_unused _ _ (fun first : Fin (2 ^ (8 * ((bitLength (size - 1) + 7) / 8) -
    bitLength (size - 1))) × Fin (2 ^ bitLength (size - 1)) =>
      first.2 = ⟨value.val, fitsValue⟩)).trans ?_
  rw [SampleableType.prEvent_uniformSample_prod]
  dsimp only
  erw [OracleComp.prEvent_bind_const]
  rw [SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_fin]

/-- Where the size of a bounded coin is a power of two, a slot never misses it. -/
theorem slotMiss_bounded_pow (I : Interpretation vocabulary) (width exponent : Nat)
    (fits : (bitLength (2 ^ exponent - 1) + 7) / 8 ≤ width) :
    slotMiss (Fin width → Fin 256) (slotCoin I width)
        (⟨.bounded (2 ^ exponent), by simp [GroundTy.isCoin]⟩ : CoinTypeOf vocabulary) = 0 := by
  rw [slotMiss_bounded I width (2 ^ exponent) (Nat.two_pow_pos _) fits]
  have within : 2 ^ bitLength (2 ^ exponent - 1) ≤ 2 ^ exponent := by
    by_cases zero : 2 ^ exponent - 1 = 0
    · simp only [zero, bitLength, ↓reduceIte, pow_zero]
      exact Nat.one_le_two_pow
    · have low := two_pow_bitLength_le zero
      have shorter : bitLength (2 ^ exponent - 1) - 1 < exponent :=
        (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).mp (by omega)
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
  simp [Nat.sub_eq_zero_of_le within]

/-- A slot misses a bounded coin with a chance below one half. -/
theorem slotMiss_bounded_lt_half (I : Interpretation vocabulary) (width size : Nat)
    (positive : 0 < size) (fits : (bitLength (size - 1) + 7) / 8 ≤ width) :
    slotMiss (Fin width → Fin 256) (slotCoin I width)
        (⟨.bounded size, by simpa [GroundTy.isCoin] using positive⟩ : CoinTypeOf vocabulary) <
      1 / 2 := by
  rw [slotMiss_bounded I width size positive fits]
  have twice : 2 * (2 ^ bitLength (size - 1) - size) < 2 ^ bitLength (size - 1) := by
    by_cases one : size - 1 = 0
    · simp only [one, bitLength, ↓reduceIte, pow_zero]
      omega
    · have low := two_pow_bitLength_le one
      have high := lt_two_pow_bitLength (size - 1)
      have double : 2 ^ bitLength (size - 1) = 2 * 2 ^ (bitLength (size - 1) - 1) := by
        rw [← pow_succ']
        congr 1
        unfold bitLength
        simp [one]
      omega
  have positiveRange : ((2 ^ bitLength (size - 1) : Nat) : ENNReal) ≠ 0 := by
    norm_cast
    exact (Nat.two_pow_pos _).ne'
  rw [ENNReal.div_lt_iff (Or.inl positiveRange) (Or.inl (ENNReal.natCast_ne_top _)), one_div,
    ← ENNReal.div_eq_inv_mul,
    ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_cast
  omega

end

/-! ## The bias of a slot

Every read of a coin type with no primitive part takes a fixed number of bytes and gives every
coin of the type with one chance (`readCoin_uniform`), by an induction over the type: a bounded
natural by the chance of each value of its bits, a Boolean as a natural below two, and a sequence
and a tuple as reads of their parts from bytes that do not overlap. -/

public section

variable {vocabulary : Vocabulary}

/-- Where a natural of a number of bytes is read, the bytes are that number more than the bytes
left. -/
theorem readLittleEndian_length {count : Nat} {bytes rest : List UInt8} {value : Nat}
    (read : readLittleEndian count bytes = some (value, rest)) :
    bytes.length = count + rest.length := by
  induction count generalizing value bytes with
  | zero =>
    simp only [readLittleEndian, Option.some.injEq, Prod.mk.injEq] at read
    simp [read.2]
  | succ count step =>
    cases bytes with
    | nil => contradiction
    | cons byte bytes =>
      rw [readLittleEndian] at read
      obtain ⟨⟨high, after⟩, earlier, joined⟩ := Option.map_eq_some_iff.mp read
      have same : after = rest := congrArg Prod.snd joined
      subst same
      rw [List.length_cons, step earlier]
      omega

/-- The read of a natural below a size takes the bytes that its bits need and gives every value
below the size with the chance of one value of the bits. -/
theorem readBelow_uniform (I : Interpretation vocabulary) (size : Nat) (positive : 0 < size) :
    UniformRead (Value := Fin size) (readBelow size) ((bitLength (size - 1) + 7) / 8)
      ((2 ^ bitLength (size - 1) : Nat) : ENNReal)⁻¹ := by
  refine ⟨fun slot => (readBelow size (slotAsBytes slot)).map Prod.fst, ?_, ?_, ?_⟩
  · intro slot rest
    dsimp only
    unfold readBelow slotAsBytes
    dsimp only
    have alone := readLittleEndian_ofFn _ slot []
    rw [List.append_nil] at alone
    simp only [readLittleEndian_ofFn, alone]
    split <;> rfl
  · intro bytes value rest found
    change readBelow size bytes = _ at found
    unfold readBelow at found
    dsimp only at found
    split at found
    · rename_i natural after read
      split at found
      · exact (congrArg List.length (congrArg Prod.snd (Option.some.inj found)) :
          after.length = rest.length) ▸ readLittleEndian_length read
      · contradiction
    · contradiction
  · intro value
    exact slotHit_bounded I _ size positive le_rfl value

/-- The read of a Boolean coin is the read of a natural below two, one for true. -/
theorem readCoin_bool {carrier : Carriers} (formats : Formats carrier) (coin : Key → Bool) :
    (readCoin formats coin .bool : Reading Bool) =
      fun bytes => (readBelow 2 bytes).map fun found => (finTwoEquiv found.1, found.2) := by
  funext bytes
  cases bytes with
  | nil => rfl
  | cons byte rest =>
    have small : byte.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
    change some (byte.toNat % 2 == 1, rest) = Option.map _
      (if below : byte.toNat % 2 < 2 then some ((⟨byte.toNat % 2, below⟩ : Fin 2), rest)
        else none)
    rw [dite_eq_left small]
    rfl

/-- The read of the coins of a tuple is the read of the first and then of the others, from the
bytes that the first leaves. -/
theorem readCoinAll_cons {carrier : Carriers} (formats : Formats carrier) (coin : Key → Bool)
    (type : GroundTy) (rest : List GroundTy) :
    (readCoinAll formats coin (type :: rest) :
      Reading (El carrier type × ElAll carrier rest)) =
      fun bytes => (readCoin formats coin type bytes).bind fun head =>
        (readCoinAll formats coin rest head.2).map fun tail => ((head.1, tail.1), tail.2) := by
  funext bytes
  rw [readCoinAll]
  cases readCoin formats coin type bytes with
  | none => rfl
  | some head =>
    simp only [Option.bind_some]
    cases readCoinAll formats coin rest head.2 <;> rfl

mutual

/-- The read of a coin type of a vocabulary with no primitive coin type takes a fixed number of
bytes and gives every coin of the type with one chance. -/
theorem readCoin_uniform (I : Interpretation vocabulary)
    (plain : ∀ key, vocabulary.coinType key = false) :
    (type : GroundTy) → type.isCoin vocabulary.coinType = true →
      ∃ count chance,
        UniformRead (readCoin I.formats vocabulary.coinType type) count chance
  | .bool, _ => by
    change ∃ count chance, UniformRead (Value := Bool) _ count chance
    rw [readCoin_bool]
    exact ⟨_, _, (readBelow_uniform I 2 (by decide)).map finTwoEquiv⟩
  | .bounded size, isCoin =>
    ⟨_, _, readBelow_uniform I size (by simpa [GroundTy.isCoin] using isCoin)⟩
  | .primitive key, isCoin => by simp [GroundTy.isCoin, plain] at isCoin
  | .sequence length item, isCoin => by
    have items := fun position : Fin length =>
      readCoin_uniform I plain (item position) (everyPosition_eq_true.mp isCoin position)
    choose counts chances uniform using items
    exact ⟨_, _, UniformRead.collect length
      (fun position => readCoin I.formats vocabulary.coinType (item position)) counts chances
      uniform⟩
  | .tuple items, isCoin => readCoinAll_uniform I plain items isCoin
  | .nat, isCoin | .bytes, isCoin | .variant _, isCoin | .handle _ _ _, isCoin => by
    contradiction
termination_by structural type => type

/-- The read of the coins of a tuple of coin types takes a fixed number of bytes and gives every
tuple of coins with one chance. -/
theorem readCoinAll_uniform (I : Interpretation vocabulary)
    (plain : ∀ key, vocabulary.coinType key = false) :
    (types : List GroundTy) → GroundTy.isCoinAll vocabulary.coinType types = true →
      ∃ count chance,
        UniformRead (readCoinAll I.formats vocabulary.coinType types) count chance
  | [], _ => ⟨0, 1, UniformRead.of_subsingleton ()⟩
  | type :: rest, isCoin => by
    simp only [GroundTy.isCoinAll, Bool.and_eq_true] at isCoin
    obtain ⟨_, _, first⟩ := readCoin_uniform I plain type isCoin.1
    obtain ⟨_, _, others⟩ := readCoinAll_uniform I plain rest isCoin.2
    rw [readCoinAll_cons]
    exact ⟨_, _, first.pair others⟩
termination_by structural types => types

end

/-- A slot of uniform bytes is within the ratio one of a uniform coin, at every coin type of
a vocabulary with no primitive coin type: a Boolean is the parity of a byte, a bounded natural
is kept only where the bits read are below the bound, and the parts of a sequence and of a
tuple are read from bytes of the slot that do not overlap. -/
theorem slotCoin_within (I : Interpretation vocabulary)
    [∀ type, SampleableType (CoinOf I type)] (width : Nat)
    (plain : ∀ key, vocabulary.coinType key = false) :
    SlotWithin (Fin width → Fin 256) (slotCoin I width) 1 := by
  intro type value
  have fixed : ∃ count chance, UniformRead (Value := CoinOf I type)
      (readCoin I.formats vocabulary.coinType type.val) count chance :=
    readCoin_uniform I plain type.val type.property
  obtain ⟨count, chance, uniform⟩ := fixed
  rw [one_mul]
  exact uniform.slot_le width value

end

end Demonstrandum
