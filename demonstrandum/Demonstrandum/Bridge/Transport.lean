module

public import Demonstrandum.Bridge.Reading
public import Demonstrandum.Bridge.Chunks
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
there, and a chunk that does not read is a rejection. So a round-by-round record that an
author writes over values is a record over chunks (`RoundByRound.ofReads`), and no type is
written on the wire.

The interaction of a hearing program and a decision in hand, over chunks
(`chunkInteraction`), the line that its cells are asked at (`chunkLine`) and what is read of
what a player gives (`chunkRead`) are what the equation of a verifier's run is stated with.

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
      Hearing Other (CoinTypeOf vocabulary) (CoinOf I) (Option α)}
    {next : El I.carrier operation.reply →
      Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Option α)}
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
    · exact .done none

/-- A program heard by a reader is the program heard over universal values, read node by
node. -/
def hearingOfBy_reads (I : Interpretation vocabulary) {Other α : Type} (read : Reader I Other)
    (process : Process I α) :
    Hearing.Reads (hearingOfBy I read process) (hearingOf I process) :=
  OracleComp.construct
    (C := fun process => Hearing.Reads (hearingOfBy I read process) (hearingOf I process))
    (fun result => .done (some result))
    (fun asked after reads =>
      match asked, after, reads with
      | .inl operation, _, reads => hearingAtBy_reads I read operation reads
      | .inr .reject, _, _ => .reject
      | .inr .stop, _, _ => .done none
      | .inr .fault, _, _ => .done none)
    process

/-- The coin of a type from a slot of a seed, a number of bytes. -/
def slotCoin (I : Interpretation vocabulary) (width : Nat) (type : CoinTypeOf vocabulary)
    (slot : Fin width → Fin 256) : Option (CoinOf I type) :=
  (readCoin I.formats vocabulary.coinType type.val
    (List.ofFn fun byte => (slot byte).val.toUInt8)).map (·.1)

/-- The interaction over chunks of a program that hears and draws and of a decision, both in
hand: the hearing of a claim is the program's, read over chunks, and a transcript is accepted
where the decision of the claim and the transcript does not reject. An end of the program
with no result is accepted, as an end with no verdict is in the game in which the verifier
does not reject a false claim, each of whose bounds is one of soundness. -/
def chunkInteraction (I : Interpretation vocabulary) (profile : Nat) (hearing decision : Resolved)
    (naturals : List Nat) (claim : GroundTy) :
    Interaction (List UInt8) (CoinTypeOf vocabulary) (CoinOf I) (El I.carrier claim)
      (Option (Val I.carrier)) Unit where
  hearing stated := hearingOfBy I (chunkReader I profile)
    (meaning I hearing naturals [encode I.carrier claim stated])
  accepts stated heard _ := ∀ transcript, heard = some transcript →
    meaning I decision naturals [encode I.carrier claim stated, transcript] ≠ exit .reject

/-- The same interaction over universal values, which an author reasons about. -/
def valueInteraction (I : Interpretation vocabulary) (hearing decision : Resolved)
    (naturals : List Nat) (claim : GroundTy) :
    Interaction (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (El I.carrier claim)
      (Option (Val I.carrier)) Unit where
  hearing stated := hearingOf I (meaning I hearing naturals [encode I.carrier claim stated])
  accepts stated heard _ := ∀ transcript, heard = some transcript →
    meaning I decision naturals [encode I.carrier claim stated, transcript] ≠ exit .reject

/-- Where the hearing over universal values never ends without a result, the hearing over
chunks never does: an end over chunks is an end over the values read. -/
theorem chunkInteraction_settled (I : Interpretation vocabulary) (profile : Nat)
    (hearing decision : Resolved) (naturals : List Nat) (claim : GroundTy)
    (settled : ∀ stated path,
      ((valueInteraction I hearing decision naturals claim).hearing stated).advance path ≠
        some (.done none))
    (stated : El I.carrier claim) (path : Path (List UInt8) (CoinTypeOf vocabulary) (CoinOf I)) :
    ((chunkInteraction I profile hearing decision naturals claim).hearing stated).advance path ≠
      some (.done none) := fun ended =>
  have ⟨translated, reached⟩ := (hearingOfBy_reads I (chunkReader I profile)
    (meaning I hearing naturals [encode I.carrier claim stated])).done_of_advance path ended
  settled stated translated reached

/-- The line of a claim and the chunks heard, as the bytes that a cell is asked at: the frame
of an identity, the frame of the claim's bytes, and the frames of the chunks. -/
def chunkLine (I : Interpretation vocabulary) (identity : ByteArray) (profile : Nat)
    (claim : GroundTy) : El I.carrier claim × List (List UInt8) → ByteArray := fun key =>
  ⟨(framedLine chunkFrames chunkFrames chunkFrames
    (identity.data.toList, writeValue I.formats profile claim key.1, key.2)).toArray⟩

/-- What is read of a tag, a claim and the bytes of a proof: the claim, and the chunks of the
proof where it is chunks end to end. -/
def chunkRead (I : Interpretation vocabulary) (claim : GroundTy) :
    ElAll I.carrier [.bytes, claim, .bytes] → El I.carrier claim × Option (List (List UInt8)) :=
  fun given => (given.2.1, chunkFrames.parse given.2.2.1.data.toList)

end

public section

variable {vocabulary : Vocabulary}

/-- The line is written injectively where the claim's bytes are. -/
theorem chunkLine_injective (I : Interpretation vocabulary) (identity : ByteArray) (profile : Nat)
    (claim : GroundTy)
    (written : Function.Injective (writeValue I.formats profile claim)) :
    Function.Injective (chunkLine I identity profile claim) := by
  intro first second same
  have bytes := congrArg (fun line : ByteArray => line.data.toList) same
  simp only [chunkLine] at bytes
  have parts := framedLine_injective_at chunkFrames chunkFrames chunkFrames
    identity.data.toList (a₁ := (writeValue I.formats profile claim first.1, first.2))
    (a₂ := (writeValue I.formats profile claim second.1, second.2)) (by simpa using bytes)
  exact Prod.ext (written (Prod.mk.inj parts).1) (Prod.mk.inj parts).2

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
