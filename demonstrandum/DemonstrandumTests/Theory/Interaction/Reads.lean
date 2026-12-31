module

import Demonstrandum.Theory.Interaction.Reads
import Demonstrandum.Theory.Interaction.Drawing
import Demonstrandum.Theory.StateRestoration.Bound
import Demonstrandum.Bridge.Line.Chunks
import DemonstrandumTests.Support.KernelRfl
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! Hearing processes read node by node. A bit is heard and then a bit is said, with a record
of soundness of error one half; heard through chunks, each read as a bit, a chunk that does
not read is a rejection, and the record, the bound on blocks and the error carry over, to a
bound of state restoration. Then a coin selects how the next chunk is read: the same chunk is
two different numbers after the two coins, which no one reader at every node gives, and a
record of soundness and an error carry along those reads. -/

namespace DemonstrandumTests.Theory.Interaction.Reads

open Demonstrandum OracleSpec OracleComp

abbrev Chunk := List UInt8

abbrev Bit (_ : Unit) : Type := Bool

/-- Whether a hearing process rejects here. -/
def rejects {Message Transcript : Type} : Hearing Message Unit Bit Transcript → Bool
  | .reject => true
  | _ => false

/-! ## A bit heard and a bit said -/

/-- A chunk of one byte, zero or one, is a bit; any other chunk is none. -/
def readBit : Chunk → Option Bool
  | [0] => some false
  | [1] => some true
  | _ => none

/-- A bit is heard and then a bit is said. The claim true holds, and a transcript is accepted
where the bit heard is the bit said. -/
def guess : Interaction Bool Unit Bit Bool (Bool × Bool) Unit where
  hearing := fun _ => .hear fun heard => .coin () fun said => .done (heard, said)
  accepts := fun _ transcript _ => transcript.1 = transcript.2

theorem oneBlock (claim : Bool) : (guess.hearing claim).blocksAtMost 1 := fun _ _ => trivial

def holds (claim : Bool) (path : Path Bool Unit Bit) (_ : Unit) : Prop :=
  claim = true ∨ ∃ bit, path = [.heard bit, .coin () bit]

/-- The record of soundness of the guess: a claim that does not hold is accepted where the
bit said is the bit heard, with one half. -/
noncomputable def sound :
    RoundByRound guess (fun claim (_ : Unit) => claim = true) (fun _ (_ : Unit) => True)
      (Backward.unit Bool Unit Bit Bool) (fun _ _ => (1 : ENNReal) / 2) where
  holds := holds
  start := fun _ _ held => ⟨(), rfl, held.resolve_right fun ⟨_, empty⟩ => by simp at empty⟩
  heard := fun _ path message _ held => ⟨(), rfl, .inl (held.resolve_right fun ⟨bit, last⟩ => by
    have := (List.append_inj' (s₂ := ([.heard bit] : Path Bool Unit Bit)) last rfl).2
    simp at this)⟩
  finish := fun claim path transcript _ _ found accepted _ => ⟨(), rfl, .inr ⟨transcript.2, by
    rcases path with _ | ⟨⟨heard⟩ | ⟨⟨⟩, bit⟩, _ | ⟨⟨heard'⟩ | ⟨⟨⟩, bit'⟩, _ | ⟨step, rest⟩⟩⟩
    all_goals simp [guess, Hearing.advance] at found
    subst found
    rw [show heard = bit' from accepted]⟩⟩
  bound := fun claim path hearing found coin => by
    rcases path with _ | ⟨⟨heard⟩ | ⟨⟨⟩, bit⟩, _ | ⟨⟨heard'⟩ | ⟨⟨⟩, bit'⟩, _ | ⟨step, rest⟩⟩⟩
    all_goals simp [guess, Hearing.advance] at found
    all_goals subst found
    all_goals simp [Hearing.atCoin] at coin
    have shape : Hearing.block (Coin := Bit) (Hearing.coin () fun bit =>
          (Hearing.done (heard, bit) : Hearing Bool Unit Bit (Bool × Bool))) =
        (fun bit => ([Path.Step.coin () bit], Hearing.done (heard, bit))) <$> ($ᵗ Bool) := by
      simp [Hearing.block]
    rw [shape, prEvent_map]
    by_cases valid : claim = true
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun bit event => ?_) zero_le
      obtain ⟨candidate, after, fresh⟩ := event
      exact fresh ⟨(), Backward.unit_along _ _ _ _, Or.inl valid⟩
    · calc _ ≤ Pr{let bit ← $ᵗ Bool}[bit = heard] := prEvent_mono _ _ _ fun bit event => by
            obtain ⟨candidate, after, fresh⟩ := event
            rcases after with held | ⟨other, same⟩
            · exact absurd ⟨(), Backward.unit_along _ _ _ _, Or.inl held⟩ fresh
            · simp only [List.cons_append, List.nil_append, List.cons.injEq,
                Path.Step.heard.injEq, Path.Step.coin.injEq, heq_eq_eq, true_and,
                and_true] at same
              exact same.2.trans same.1.symm
        _ = _ := by rw [SampleableType.prEvent_uniformSample_eq_singleton]; simp

/-- The guess heard through chunks, each read as a bit. -/
def chunks : Interaction Chunk Unit Bit Bool (Bool × Bool) Unit := guess.reading readBit

/-- The record of soundness of the guess through chunks. -/
noncomputable def soundChunks :
    RoundByRound chunks (fun claim (_ : Unit) => claim = true) (fun _ (_ : Unit) => True)
      (Backward.unit Chunk Unit Bit Bool)
      (readingError (guess.readsReading readBit) fun _ _ => (1 : ENNReal) / 2) :=
  RoundByRound.ofReads (guess.readsReading readBit) (fun _ _ _ accepted => accepted) sound

-- A path of chunks reads as a path of bits; a chunk that is no bit does not read.
example : (guess.readsReading readBit false).translate [.heard [1], .coin () false] =
    some [.heard true, .coin () false] := by kernel_rfl
example : (guess.readsReading readBit false).translate [.heard [5]] = none := by kernel_rfl
example : (guess.readsReading readBit false).translate [.heard [1, 0]] = none := by kernel_rfl
-- A path that is no path of the process does not read either.
example : (guess.readsReading readBit false).translate [.coin () false] = none := by kernel_rfl

-- The chunk that is no bit is a rejection of the interaction heard through chunks.
example : ((chunks.hearing false).advance [.heard [5]]).map rejects = some true := by kernel_rfl
example : ((chunks.hearing false).advance [.heard [0]]).map rejects = some false := by kernel_rfl

-- The predicate carried is the guess's at the bits read.
example : soundChunks.holds false [.heard [1], .coin () true] () :=
  ⟨[.heard true, .coin () true], by kernel_rfl, .inr ⟨true, rfl⟩⟩
example : ¬ soundChunks.holds false [.heard [1], .coin () false] () := by
  have read : (guess.readsReading readBit false).translate [.heard [1], .coin () false] =
      some [.heard true, .coin () false] := by kernel_rfl
  rintro ⟨translated, found, held | ⟨bit, same⟩⟩
  · cases held
  · rw [read, Option.some.injEq] at found
    subst found
    simp at same

-- The error carried: one half after a chunk that reads, nothing after one that does not.
example : readingError (guess.readsReading readBit) (fun _ _ => (1 : ENNReal) / 2) false
    [.heard [1]] = 1 / 2 := by kernel_rfl
example : readingError (guess.readsReading readBit) (fun _ _ => (1 : ENNReal) / 2) false
    [.heard [5]] = 0 := by kernel_rfl
example (claim : Bool) (path : Path Chunk Unit Bit) :
    readingError (guess.readsReading readBit) (fun _ _ => (1 : ENNReal) / 2) claim path ≤ 1 / 2 :=
  readingError_le _ (fun _ _ => le_rfl) claim path

-- The bound on blocks, carried.
example (claim : Bool) : (chunks.hearing claim).blocksAtMost 1 :=
  (guess.readsReading readBit claim).blocksAtMost (oneBlock claim)

-- The first coin of a block is the seed, and a second has no draw: a block of two is a rejection.
example (seed : Bool) : (Drawing.oneCoin Bool).draw 0 () seed = some seed := rfl
example (seed : Bool) : (Drawing.oneCoin Bool).draw 1 () seed = none := rfl
example (seed : Bool) :
    (Hearing.coin () fun _ => Hearing.coin () fun _ => .done () :
      Hearing Unit Unit Bit Unit).blockFrom (Drawing.oneCoin Bool).draw 0 seed = none := rfl

/-- The guess through chunks has a bound of state restoration, from the record carried, the
blocks carried and the error carried. -/
noncomputable example :
    Route (chunks.stateRestoration (Drawing.oneCoin Bool) (fun claim (_ : Unit) => claim = true)
      (fun _ (_ : Unit) => True) (Backward.unit Chunk Unit Bit Bool).extract) [] :=
  .ofBounded (soundChunks.stateRestoration (Drawing.oneCoin Bool) 1
    (fun claim => (guess.readsReading readBit claim).blocksAtMost (oneBlock claim)) (1 / 2)
    (readingError_le _ fun _ _ => le_rfl))

-- Along the reads, at the node after a chunk: the path read, and the rest read after it.
example : ∃ translated after, ∃ rest : Hearing.Reads
    (Hearing.coin () fun said => .done (true, said) : Hearing Chunk Unit Bit (Bool × Bool)) after,
    (guess.readsReading readBit false).translate [.heard [1]] = some translated ∧
      (guess.hearing false).advance translated = some after ∧
      ∀ more, (guess.readsReading readBit false).translate ([.heard [1]] ++ more) =
        (rest.translate more).map (translated ++ ·) :=
  ((guess.readsReading readBit false).translate_of_advance [.heard [1]]
    (by kernel_rfl)).resolve_left nofun

/-! ## The bytes of a proof, read as chunks -/

/-- The draw of a coin from a seed that is the coin. -/
def draw : Nat → (type : Unit) → Bool → Option (Bit type) := fun _ _ seed => some seed

/-- The transcript of a guarded reading of bytes with every seed the given bit. -/
def transcript (seed : Bool) (bytes : List UInt8) : Option (Bool × Bool) :=
  (Id.run (chunkFrames.guarded draw (fun _ => pure seed) (chunks.hearing false) bytes)).map (·.2)

-- The bytes of the chunk one: the bit one heard, and the seed said.
example : transcript true (chunkFrames.write [[1]]) = some (true, true) := by decide +kernel
-- The bytes of the chunk five are a chunk, which reads as no bit: a rejection.
example : transcript true (chunkFrames.write [[5]]) = none := by decide +kernel
-- Bytes that are no chunk at all.
example : transcript true [3, 1] = none := by decide +kernel

/-! ## Fewer blocks through a reading -/

/-- Two blocks, each after a heard bit. -/
def twice : Hearing Bool Unit Bit Unit :=
  .hear fun _ => .coin () fun _ => .hear fun _ => .coin () fun _ => .done ()

example : ¬ twice.blocksAtMost 1 := fun bounded => bounded false false false
-- Through a reader that reads nothing, the process rejects at once and has no block: the bound
-- carries from the process of values to the process of other values, not back.
example : (twice.reading fun _ : Chunk => (none : Option Bool)).blocksAtMost 0 := fun _ => trivial

/-! ## A coin selects how the next chunk is read -/

/-- A coin, then a number heard. -/
def selected : Hearing Nat Unit Bit (Bool × Nat) :=
  .coin () fun said => .hear fun number => .done (said, number)

/-- After the coin one a chunk is read as its length; after zero, as its first byte, and the
empty chunk as nothing. -/
def readerAt (said : Bool) : Chunk → Option Nat :=
  if said then fun chunk => some chunk.length
  else fun
    | byte :: _ => some byte.toNat
    | [] => none

/-- The coin, then a chunk, read by the reader that the coin selects. -/
def selectedChunks : Hearing Chunk Unit Bit (Bool × Nat) :=
  .coin () fun said => .hear fun chunk =>
    match readerAt said chunk with
    | some number => .done (said, number)
    | none => .reject

/-- The chunks are the numbers, read node by node. -/
def selectedReads : Hearing.Reads selectedChunks selected :=
  .coin fun said => .hear (readerAt said)
    (fun chunk number found => by simp only [found]; exact .done _)
    (fun chunk refused => by simp [refused])

-- The chunk five is the number one after the coin one, and five after zero.
example : selectedReads.translate [.coin () true, .heard [5]] =
    some [.coin () true, .heard 1] := rfl
example : selectedReads.translate [.coin () false, .heard [5]] =
    some [.coin () false, .heard 5] := rfl
-- The empty chunk is the number zero after the coin one, and a rejection after zero.
example : selectedReads.translate [.coin () true, .heard []] =
    some [.coin () true, .heard 0] := rfl
example : selectedReads.translate [.coin () false, .heard []] = none := rfl
example : (selectedChunks.advance [.coin () false, .heard []]).map rejects = some true := rfl

/-- No one reader at every node reads the chunk five as both. -/
example : ¬ ∃ read : Chunk → Option Nat, read [5] = some 1 ∧ read [5] = some 5 :=
  fun ⟨_, one, five⟩ => by rw [one] at five; cases five

example : selectedChunks.blocksAtMost 1 :=
  selectedReads.blocksAtMost fun _ _ => trivial

example : selectedChunks.atCoin = selected.atCoin := selectedReads.atCoin_eq

-- A path that ends with a chunk reads as the path before it and a number.
example : ∃ before number, selectedReads.translate [.coin () true] = some before ∧
    [.coin () true, .heard 1] = before ++ [Path.Step.heard number] :=
  selectedReads.translate_append_heard [.coin () true] (said := [5]) rfl

-- The coins of the block are read as themselves, drawn alike.
example : (fun drawn => selectedReads.translate drawn.1) <$> selectedChunks.block =
    (fun drawn => some drawn.1) <$> selected.block :=
  selectedReads.translate_block

/-- The coin and the number as an interaction that accepts where the claim is true. -/
def numbers : Interaction Nat Unit Bit Bool (Bool × Nat) Unit where
  hearing := fun _ => selected
  accepts := fun claim _ _ => claim = true

/-- The same through chunks read by the reader that the coin selects. -/
def chunkNumbers : Interaction Chunk Unit Bit Bool (Bool × Nat) Unit where
  hearing := fun _ => selectedChunks
  accepts := fun claim _ _ => claim = true

/-- A claim that does not hold is never accepted: a record of soundness with error zero. -/
noncomputable def exact :
    RoundByRound numbers (fun claim (_ : Unit) => claim = true) (fun _ (_ : Unit) => True)
      (Backward.unit Nat Unit Bit Bool) (fun _ _ => 0) where
  holds := fun claim _ _ => claim = true
  start := fun _ candidate held => ⟨candidate, rfl, held⟩
  heard := fun _ _ _ candidate held => ⟨candidate, rfl, held⟩
  finish := fun _ _ _ _ witness _ accepted _ => ⟨witness, rfl, accepted⟩
  bound := fun _ _ _ _ _ =>
    le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ lost =>
      lost.choose_spec.2 ⟨lost.choose, Backward.unit_along _ _ _ _, lost.choose_spec.1⟩)

/-- The record carried along the reads that the coin selects. -/
noncomputable def exactChunks :
    RoundByRound chunkNumbers (fun claim (_ : Unit) => claim = true) (fun _ (_ : Unit) => True)
      (Backward.unit Chunk Unit Bit Bool) (readingError (fun _ => selectedReads) fun _ _ => 0) :=
  RoundByRound.ofReads (first := numbers) (second := chunkNumbers) (fun _ => selectedReads)
    (fun _ _ _ accepted => accepted) exact

/-- An error that is the number heard after the coin. -/
def numberError (_ : Bool) : Path Nat Unit Bit → ENNReal
  | [.coin () _, .heard number] => number
  | _ => 0

-- Carried along the two readers, the chunk five has the error one after the coin one and five
-- after zero; the empty chunk after zero does not read and has no error.
example : readingError (fun _ => selectedReads) numberError false
    [.coin () true, .heard [5]] = 1 := by
  simp [readingError, show selectedReads.translate [.coin () true, .heard [5]] =
    some [.coin () true, .heard 1] from rfl, numberError]
example : readingError (fun _ => selectedReads) numberError false
    [.coin () false, .heard [5]] = 5 := by
  simp [readingError, show selectedReads.translate [.coin () false, .heard [5]] =
    some [.coin () false, .heard 5] from rfl, numberError]
example : readingError (fun _ => selectedReads) numberError false
    [.coin () false, .heard []] = 0 := by
  simp [readingError, show selectedReads.translate [.coin () false, .heard []] = none from rfl]

-- The carried predicate is the claim.
example : exactChunks.holds true [.coin () true, .heard [5]] () :=
  ⟨[.coin () true, .heard 1], rfl, rfl⟩
example : ¬ exactChunks.holds false [.coin () true, .heard [5]] () :=
  fun ⟨_, _, held⟩ => by cases held

-- The translation one step at a time: a coin, then a chunk that reads and one that does not.
example : selectedReads.translate [.coin () true, .heard [5]] =
    some [.coin () true, .heard 1] := by
  refine (Hearing.Reads.translate_coin (Coin := Bit) _ (true : Bit ()) [.heard [5]]).trans ?_
  rw [Hearing.Reads.translate_heard _ _ _ (show readerAt true [5] = some 1 from rfl)]
  simp
example : selectedReads.translate [.coin () false, .heard []] = none := by
  refine (Hearing.Reads.translate_coin (Coin := Bit) _ (false : Bit ()) [.heard []]).trans ?_
  rw [Hearing.Reads.translate_heard_none _ _ _ (show readerAt false [] = none from rfl)]
  rfl

-- Inside a block that is counted already, the bound carries too.
example : selectedChunks.blocksInside 0 :=
  selectedReads.blocks.2 0 fun _ _ => trivial

end DemonstrandumTests.Theory.Interaction.Reads
