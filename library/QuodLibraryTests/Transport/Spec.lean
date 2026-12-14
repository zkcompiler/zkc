module

public import QuodLibrary.Transport.Spec
public import Demonstrandum.Statement.Selection
public import DemonstrandumTests.Support.Unwritten
import Demonstrandum.Bridge.Chunks
import DemonstrandumTests.Support.KernelRfl

/-! The meanings of the transport unit: the guard is the parse of chunks by length, the read
and the write of a value of type `bytes` are the frame of a chunk, the slot of a seed, the
functions through an interpretation, and the hash as a random function. The library of the
unit alone is shared with the test of the run. -/

namespace QuodLibraryTests.Transport.Spec

open Demonstrandum Quod.Datum QuodLibrary.Transport OracleSpec OracleComp

/-! ## The guard is the parse of chunks -/

theorem chunkedWithin_eq :
    ∀ fuel bytes, chunkedWithin fuel bytes = (chunkFrames.parseWith fuel bytes).isSome
  | fuel, [] => by cases fuel <;> rfl
  | 0, _ :: _ => rfl
  | fuel + 1, byte :: bytes => by
    have same : nextChunk (byte :: bytes) = chunkFrames.next (byte :: bytes) := rfl
    simp only [chunkedWithin, Frames.parseWith, same]
    cases chunkFrames.next (byte :: bytes) with
    | none => rfl
    | some read => simp [chunkedWithin_eq fuel read.2]

/-- The meaning of the guard: bytes are chunks end to end where the frames of chunks parse
them. -/
theorem isChunked_eq (bytes : List UInt8) :
    isChunked bytes = (chunkFrames.parse bytes).isSome :=
  chunkedWithin_eq bytes.length bytes

example : nextChunk [2, 8, 9, 5] = some ([8, 9], [5]) := by decide
example : nextChunk [0] = some ([], []) := by decide
-- A length past the end, and no length.
example : nextChunk [3, 8] = none := by decide
example : nextChunk [] = none := by decide

example : isChunked [] = true := by decide
example : isChunked [1, 7, 0, 2, 8, 9] = true := by decide
-- A length that the bytes do not have, alone and after a chunk.
example : isChunked [5, 7] = false := by decide
example : isChunked [0, 5, 7] = false := by decide
example : isChunked [1, 7, 0, 2, 8, 9] = (chunkFrames.parse [1, 7, 0, 2, 8, 9]).isSome :=
  isChunked_eq _
example : isChunked [0, 5, 7] = (chunkFrames.parse [0, 5, 7]).isSome := isChunked_eq _

/-! ## A value of type `bytes` is a chunk -/

-- The read of a value of type `bytes` is the read of the frame of a chunk, and its write is
-- the frame of the chunk, at every format, profile and bytes.
example {carrier : Carriers} (formats : Formats carrier) (profile : Nat) (bytes : List UInt8) :
    readValue formats profile .bytes bytes =
      (chunkFrames.next bytes).map fun read => (⟨read.1.toArray⟩, read.2) := by
  simp only [readValue, chunkFrames]
  cases Quod.Datum.Bytes.readNatural bytes with
  | none => rfl
  | some read =>
    obtain ⟨length, rest⟩ := read
    by_cases fits : length ≤ rest.length <;> simp [fits]

example {carrier : Carriers} (formats : Formats carrier) (profile : Nat) (value : ByteArray) :
    writeValue formats profile .bytes value = chunkFrames.frame value.data.toList := rfl

/-! ## The slot of a seed -/

/-- Two slots of one byte. -/
def twoSlots : Seed 1 2 := ![![3], ![200]]

example : slotAt twoSlots 0 = some [3] := by decide
example : slotAt twoSlots 1 = some [200] := by decide
-- Past the capacity, and a seed with no slot.
example : slotAt twoSlots 2 = none := by decide
example : slotAt (fun position => nomatch position : Seed 1 0) 0 = none := by decide

-- A seed is a value of the type of a seed, at any widths, capacities and static values.
example : Seed 1 1 = El (fun _ => Unit) ((seed 1 1).eval [] [] []) := seed_values _ 1 1 [] []
example : Seed 3 0 = El (fun _ => Unit) ((seed 3 0).eval [4] [] []) := seed_values _ 3 0 [4] []

@[expose] public section

/-! ## The library of the unit alone -/

/-- The library of the transport unit, at a width and a capacity of the seed. -/
def library (width capacity : Nat) (checked : (vocabulary width capacity).check = .ok ()) :
    Library (vocabulary width capacity) where
  checked := checked
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  units := [entry _ width capacity]
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty rfl
  supplied := rfl

/-- One byte a slot, and one slot. -/
def wide : Library (vocabulary 1 1) := library 1 1 (by decide +kernel)

/-- One byte a slot, and no slot. -/
def empty : Library (vocabulary 1 0) := library 1 0 (by decide +kernel)

end

abbrev W := wide.interpretation

/-! ## The functions through the interpretation -/

def bytes {carrier : Carriers} (values : List UInt8) : Val carrier := .bytes ⟨values.toArray⟩

/-- The universal form of the seed of one slot of one byte. -/
def oneSlot {carrier : Carriers} (byte : Nat) : Val carrier := .sequence #[.sequence #[.nat byte]]

example : W.apply chunked.key ⟨[], []⟩ [bytes [1, 7, 0]] = .ok (.bool true) := by kernel_rfl
example : W.apply chunked.key ⟨[], []⟩ [bytes [1]] = .ok (.bool false) := by kernel_rfl
example : W.apply concat.key ⟨[], []⟩ [bytes [1, 7], bytes [0]] = .ok (bytes [1, 7, 0]) := by
  kernel_rfl
example : W.apply same.key ⟨[], []⟩ [bytes [1, 7], bytes [1, 7]] = .ok (.bool true) := by
  kernel_rfl
example : W.apply same.key ⟨[], []⟩ [bytes [1, 7], bytes [7, 1]] = .ok (.bool false) := by
  kernel_rfl
-- The slot at the first position gives its byte and the next position; past the capacity
-- the first case.
example : W.apply slot.key ⟨[1, 1], []⟩ [oneSlot 5, .nat 0] =
    .ok (.inject 1 (.tuple [bytes [5], .nat 1])) := by
  kernel_rfl
example : W.apply slot.key ⟨[1, 1], []⟩ [oneSlot 5, .nat 1] = .ok (.inject 0 (.tuple [])) := by
  kernel_rfl
-- Refused: a seed of another width than the static naturals say does not read, a fault.
example : W.apply slot.key ⟨[2, 1], []⟩ [oneSlot 5, .nat 0] = .error .fault := by kernel_rfl

/-! ## The hash as a random function -/

public section

/-- The hash of the library `wide` is in scope of its vocabulary, shared with the test of the
goal of a scheme over the line. -/
theorem found : (vocabulary 1 1).operationInScope? (hash 1 1).key = some (hash 1 1) := by
  decide +kernel

end

def asks (line : ByteArray) : Operation W := ⟨hash 1 1, [], [], by decide +kernel, (line, ())⟩

-- The port asks the random function at the bytes of the line.
example (line : ByteArray) : ((linePort W found).project ⟨asks line, rfl⟩).val = line := by
  kernel_rfl

noncomputable def sampling : Sampling W :=
  ⟨fun _ h => absurd h (by simp [Vocabulary.coinType, Vocabulary.type?, vocabulary])⟩

noncomputable def assembly : Assembly (vocabulary 1 1) :=
  ⟨wide, sampling, [oracle W found (key% "line") (key% "line.queries")]⟩

example : assembly.valid = true := by decide +kernel

-- Refused: a second random function on the same port, which routes the hash twice.
example : (⟨wide, sampling, [oracle W found (key% "line") (key% "line.queries"),
    oracle W found (key% "other") (key% "other.queries")]⟩ : Assembly _).valid = false := by
  decide +kernel

end QuodLibraryTests.Transport.Spec
