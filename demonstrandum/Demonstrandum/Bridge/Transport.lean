module

public import Demonstrandum.Bridge.Reading
public import Demonstrandum.Bridge.Address
public import Demonstrandum.Theory.Interaction.Reads
public import Demonstrandum.Theory.Transport.Slots
public import Demonstrandum.Theory.Transport.Stream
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
(`taggedLine`, the address of `Demonstrandum.Bridge.Address` at the tag, the naturals and the
claim's bytes) and what is read of what a player gives (`taggedRead`) are what the equation of a
verifier's run is stated with. The claim of the line is the tag with the claim: the interaction
of the line is the interaction of the claim, read through the second projection. Two lists of
naturals give no common cell (`taggedLine_naturals`).

SKELETON: real, but for the bias of a slot where the vocabulary has no primitive coin type
(`slotCoin_within`, at the end), which is owed. Owed and not stated: the bias of a slot with
a primitive coin type, from a law of the format of its coins, and the miss of a slot.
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

set_option warn.sorry false in
/-- A slot of uniform bytes is within the ratio one of a uniform coin, at every coin type of
a vocabulary with no primitive coin type: a Boolean is the parity of a byte, a bounded natural
is kept only where the bits read are below the bound, and the parts of a sequence and of a
tuple are read from bytes of the slot that do not overlap.

HOLE(slot.bias): an induction over the coin type, with the uniform bytes of the slot split at
the bytes that each part reads. With a primitive coin type it needs a law of the format of
its coins, which is not stated yet. -/
theorem slotCoin_within (I : Interpretation vocabulary)
    [∀ type, SampleableType (CoinOf I type)] (width : Nat)
    (plain : ∀ key, vocabulary.coinType key = false) :
    SlotWithin (Fin width → Fin 256) (slotCoin I width) 1 := sorry

end

end Demonstrandum
