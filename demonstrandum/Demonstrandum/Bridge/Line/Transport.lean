module

public import Demonstrandum.Bridge.Program.Reading
public import Demonstrandum.Bridge.Line.Address
public import Demonstrandum.Theory.Interaction.Reads
public import Demonstrandum.Theory.Transport.Slots
public import Demonstrandum.Theory.Transport.Stream
public import Demonstrandum.Theory.Transport.Reduction
public import Demonstrandum.Semantics.Spec.Format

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
(`taggedLine`, the address of `Demonstrandum.Bridge.Line.Address` at the tag, the naturals and the
claim's bytes) and what is read of what a player gives (`taggedRead`) are what the equation of a
verifier's run is stated with. The claim of the line is the tag with the claim: the interaction
of the line is the interaction of the claim, read through the second projection. Two lists of
naturals give no common cell (`taggedLine_naturals`).

A slot of bytes is one natural, the low byte first, and a coin is its residue modulo the size
of the coin's type; a slot gives a coin of a type that it supports (`slotSupports`,
`slotCoin_isSome`) and no coin of another. A slot of uniform bytes is within one plus one over
the number of values of half of its bits of a uniform coin, at every coin type
(`slotCoin_within`).

SKELETON: real.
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

/-- The coin of a type from a slot of a seed, a number of bytes: the coin that the bytes of the
slot reduce to. -/
def slotCoin (I : Interpretation vocabulary) (width : Nat) (type : CoinTypeOf vocabulary)
    (slot : Fin width → Fin 256) : Option (CoinOf I type) :=
  reducedCoin I.carrier type.val (List.ofFn fun byte => (slot byte).val.toUInt8)

/-- Whether a slot of a width gives a coin of a type. -/
def slotSupports (width : Nat) (type : CoinTypeOf vocabulary) : Bool :=
  coinReduces width type.val

/-- The ratio of the bias of a slot of a width: one plus one over the number of values of half
of the slot's bits. -/
noncomputable def slotRatio (width : Nat) : ENNReal :=
  ((16 ^ width + 1 : ℕ) : ENNReal) / ((16 ^ width : ℕ) : ENNReal)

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

end

/-! ## The decoder of a slot

A slot of bytes is one natural, the low byte first, and a coin is its residue modulo the size
of the coin's type (`Demonstrandum.reducedCoin`). The decoder is the masked decoder of the
theory's wide profile at the number of values of the slot, with half of the slot's bits as
margin, carried to bytes (`slotCoin_eq`). So a slot of uniform bytes is within one plus one
over the number of values of half of its bits of a uniform coin, at every coin type and with
no condition on the vocabulary (`slotCoin_within`), and a slot gives a coin of every type that
it supports (`slotCoin_isSome`). -/

public section

variable {vocabulary : Vocabulary}

/-- What the rule of reduction says: the size is positive, and it divides the number of values
of the bytes or is at most the number of values of half of their bits. -/
theorem reduces_iff (bytes size : Nat) :
    reduces bytes size = true ↔ 0 < size ∧ (size ∣ 256 ^ bytes ∨ size ≤ 16 ^ bytes) := by
  simp [reduces, Nat.dvd_iff_mod_eq_zero]

/-- The bytes of a slot, the low byte first, are the natural that the slot is. -/
theorem bytesNatural_ofFn (width : Nat) (slot : Fin width → Fin 256) :
    bytesNatural (List.ofFn fun byte => (slot byte).val.toUInt8) =
      (finFunctionFinEquiv slot : Nat) := by
  induction width with
  | zero => simp [bytesNatural]
  | succ width ih =>
    rw [List.ofFn_succ, bytesNatural, ih (fun byte => slot byte.succ)]
    rw [UInt8.toNat_ofNat_of_lt' (slot 0).isLt, finFunctionFinEquiv_apply,
      finFunctionFinEquiv_apply, Fin.sum_univ_succ]
    simp [pow_succ, Finset.mul_sum, mul_comm, mul_left_comm]

end

@[expose] public section

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)
  [∀ type, SampleableType (CoinOf I type)]

/-- A size of every coin type. The theory's profile asks for one at every type; the decoder
reads it at a Boolean and at a bounded natural only. -/
noncomputable def slotSize : (type : CoinTypeOf vocabulary) → Nat
  | ⟨.bool, _⟩ => 2
  | ⟨.bounded bound, _⟩ => bound
  | type => Nat.card (CoinOf I type)

/-- A rank of every coin type: a Boolean is whether the residue is one, a bounded natural is the
residue, and the rank of another type is not read. -/
noncomputable def slotRank : (type : CoinTypeOf vocabulary) → Fin (slotSize I type) ≃ CoinOf I type
  | ⟨.bool, _⟩ => finTwoEquiv
  | ⟨.bounded _, _⟩ => Equiv.refl _
  | ⟨.nat, isCoin⟩ => (Finite.equivFin (CoinOf I ⟨.nat, isCoin⟩)).symm
  | ⟨.bytes, isCoin⟩ => (Finite.equivFin (CoinOf I ⟨.bytes, isCoin⟩)).symm
  | ⟨.primitive key, isCoin⟩ => (Finite.equivFin (CoinOf I ⟨.primitive key, isCoin⟩)).symm
  | ⟨.sequence length item, isCoin⟩ =>
    (Finite.equivFin (CoinOf I ⟨.sequence length item, isCoin⟩)).symm
  | ⟨.tuple items, isCoin⟩ => (Finite.equivFin (CoinOf I ⟨.tuple items, isCoin⟩)).symm
  | ⟨.variant cases, isCoin⟩ => (Finite.equivFin (CoinOf I ⟨.variant cases, isCoin⟩)).symm
  | ⟨.handle kind naturals types, isCoin⟩ =>
    (Finite.equivFin (CoinOf I ⟨.handle kind naturals types, isCoin⟩)).symm

end

public section

variable {vocabulary : Vocabulary}

section

variable (I : Interpretation vocabulary) [∀ type, SampleableType (CoinOf I type)]

omit [∀ type, SampleableType (CoinOf I type)] in
/-- A supported size divides the number of values of the slot or leaves half of its bits. -/
theorem slotSupports_wide (width : Nat) (type : CoinTypeOf vocabulary)
    (holds : slotSupports width type = true) :
    slotSize I type ∣ 256 ^ width ∨ slotSize I type * 2 ^ (4 * width) ≤ 256 ^ width := by
  have split : (256 : Nat) ^ width = 16 ^ width * 2 ^ (4 * width) := by
    rw [Nat.pow_mul, ← Nat.mul_pow]
  obtain ⟨type, isCoin⟩ := type
  cases type <;>
    simp only [slotSupports, coinReduces, reduces_iff, Bool.false_eq_true] at holds
  · exact holds.2.imp id fun small => by rw [split]; exact Nat.mul_le_mul_right _ small
  · exact holds.2.imp id fun small => by rw [split]; exact Nat.mul_le_mul_right _ small

/-- **The profile of the line's slots**: the wide decoder by reduction at the number of values
of a slot, with half of the slot's bits as margin, carried to bytes. -/
@[expose] noncomputable def slotProfile (width capacity : Nat) :
    Profile (CoinTypeOf vocabulary) (CoinOf I) :=
  (Profile.wide (256 ^ width) (slotSize I) (slotRank I) (slotSupports width) (4 * width)
    (slotSupports_wide I width) capacity).carry (Fin width → Fin 256) finFunctionFinEquiv

/-- The ratio of the profile of the line's slots is the ratio of a slot. -/
theorem slotProfile_ratio (width capacity : Nat) :
    (slotProfile I width capacity).ratio = slotRatio width := by
  change ((2 ^ (4 * width) + 1 : ℕ) : ENNReal) / ((2 ^ (4 * width) : ℕ) : ENNReal) = _
  rw [slotRatio, Nat.pow_mul]

/-- **The decoder of a slot is the masked decoder of the profile of the line's slots.** -/
theorem slotCoin_eq (width capacity : Nat) (type : CoinTypeOf vocabulary)
    (slot : Fin width → Fin 256) :
    slotCoin I width type slot = (slotProfile I width capacity).masked type slot := by
  obtain ⟨type, isCoin⟩ := type
  cases type with
  | bool =>
    simp only [slotCoin, reducedCoin, List.length_ofFn, bytesNatural_ofFn, Profile.masked,
      slotProfile, Profile.carry, Profile.wide, slotSupports, coinReduces, reduction,
      slotSize, slotRank]
    generalize finFunctionFinEquiv slot = chunk
    by_cases fits : reduces width 2 = true
    · simp only [fits, ↓reduceIte, Nat.ofNat_pos, ↓reduceDIte]
      rcases Nat.mod_two_eq_zero_or_one chunk.val with even | odd
      · simp only [even]; rfl
      · simp only [odd]; rfl
    · simp [fits]
  | bounded bound =>
    simp only [slotCoin, reducedCoin, List.length_ofFn, bytesNatural_ofFn, Profile.masked,
      slotProfile, Profile.carry, Profile.wide, slotSupports, coinReduces, reduction,
      slotSize, slotRank]
    have positive : 0 < bound := by simpa [GroundTy.isCoin] using isCoin
    by_cases fits : reduces width bound = true
    · simp only [fits, positive, ↓reduceIte, ↓reduceDIte]
      rfl
    · simp only [fits, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true]
  | nat | bytes | primitive | sequence | tuple | variant | handle =>
    simp [slotCoin, reducedCoin, Profile.masked, slotProfile, Profile.carry, Profile.wide,
      slotSupports, coinReduces]

/-- **The bias of a slot**: a slot of uniform bytes is within the ratio of its width of a
uniform coin, at every coin type. -/
theorem slotCoin_within (width : Nat) :
    SlotWithin (Fin width → Fin 256) (slotCoin I width) (slotRatio width) := by
  have within := (slotProfile I width 0).masked_within
  rw [slotProfile_ratio] at within
  intro type value
  rw [show slotCoin I width type = (slotProfile I width 0).masked type from
    funext fun slot => slotCoin_eq I width 0 type slot]
  exact within type value

/-- The ratio of a slot is at least one. -/
theorem one_le_slotRatio (width : Nat) : 1 ≤ slotRatio width :=
  one_le_ratio (by positivity) (Nat.le_succ _)

/-- The ratio of a slot of one byte. -/
theorem slotRatio_one : slotRatio 1 = 17 / 16 := by
  norm_num [slotRatio]

/-- **The drawing of the line's slots** at a width and a capacity: the seed of a cell is a seed
of slots of bytes, the coin at an index of a block is the coin that the slot at that index
reduces to, and the ratio of a block is the ratio of a slot to the power of the capacity. -/
@[expose] noncomputable def slotDrawing (width capacity : Nat) :
    Drawing (CoinTypeOf vocabulary) (CoinOf I) :=
  Drawing.slots (Fin width → Fin 256) capacity (slotCoin I width) (slotRatio width)
    (one_le_slotRatio width) (slotCoin_within I width)

end

/-- **A slot gives a coin of every type that it supports.** -/
theorem slotCoin_isSome (I : Interpretation vocabulary) (width : Nat)
    (type : CoinTypeOf vocabulary) (holds : slotSupports width type = true)
    (slot : Fin width → Fin 256) : (slotCoin I width type slot).isSome := by
  obtain ⟨type, isCoin⟩ := type
  cases type with
  | bool =>
    simp only [slotSupports, coinReduces] at holds
    simp only [slotCoin, reducedCoin, List.length_ofFn, holds, ↓reduceIte]
    rfl
  | bounded bound =>
    simp only [slotSupports, coinReduces] at holds
    simp only [slotCoin, reducedCoin, List.length_ofFn, holds, ↓reduceDIte]
    rfl
  | nat | bytes | primitive | sequence | tuple | variant | handle =>
    simp [slotSupports, coinReduces] at holds

end

end Demonstrandum
