module

import Demonstrandum.Bridge.Line.Chunks
import Demonstrandum.Theory.Transport.Stream

/-! Chunks by length: what reads as a list of chunks and what does not, roots of which one
is the front of the other, and the reading of a proof as a hearing hears it. The cell of a
block is a table that notes each key it is asked at, so a test sees which cells a reader
asked. -/

namespace DemonstrandumTests.Bridge.Line.Chunks

open Demonstrandum

/-! ## Chunks -/

example : chunkFrames.write [[7], [], [8, 9]] = [1, 7, 0, 2, 8, 9] := by decide
example : chunkFrames.parse [1, 7, 0, 2, 8, 9] = some [[7], [], [8, 9]] := by decide
example : chunkFrames.parse [] = some [] := by decide
-- A length that the bytes do not have.
example : chunkFrames.parse [5, 7] = none := by decide
-- A chunk, and then a length that the bytes do not have.
example : chunkFrames.parse [0, 5, 7] = none := by decide

/-! ## Roots of two lengths -/

-- One root is the front of the other. Written bare before the rest of a line they have a
-- line in common; as frames they have none, whatever the claims and the messages.
example : [1] ++ [0, 7] = [1, 0] ++ [(7 : UInt8)] := rfl

example (key key' : List UInt8 × List (List UInt8)) :
    framedLine chunkFrames chunkFrames chunkFrames ([1], key) ≠
      framedLine chunkFrames chunkFrames chunkFrames ([1, 0], key') :=
  framedLine_apart chunkFrames chunkFrames chunkFrames (by decide) key key'

example : framedLine chunkFrames chunkFrames chunkFrames ([1], [0, 7], [[9]]) =
    [1, 1, 2, 0, 7, 1, 9] := by decide

/-! ## Reading as a hearing hears -/

/-- The keys that a table was asked at, in order. -/
abbrev Asked := StateM (List (List (List UInt8)))

/-- A table with one seed at every key, which notes the keys it is asked at. -/
def cell (seed : List Bool) : List (List UInt8) → Asked (List Bool) := fun before => do
  modify (· ++ [before])
  pure seed

/-- The coin of an index is the bit of the seed there. A seed with fewer bits gives none. -/
def draw : Nat → (type : Unit) → List Bool → Option Bool := fun index _ seed => seed[index]?

/-- A coin selects whether a chunk is heard. -/
def selected : Hearing (List UInt8) Unit (fun _ => Bool) (Option (List UInt8)) :=
  .coin () fun said =>
    match said with
    | true => .hear fun chunk => .done (some chunk)
    | false => .done none

/-- What a run gave: the messages and the coins along its path and the transcript, beside
the keys asked. -/
def seen (run : Option (Path (List UInt8) Unit (fun _ => Bool) × Option (List UInt8)) ×
    List (List (List UInt8))) :=
  (run.1.map fun read => (Path.messages read.1, read.1.length, read.2), run.2)

-- The coin is one: one chunk is read, after one cell at the key of nothing heard.
example : seen ((stream draw (cell [true]) chunkFrames.next selected [] none [1, 7]).run []) =
    (some ([[7]], 2, some [7]), [[]]) := by decide +kernel
-- The coin is zero: no chunk is read, and bytes left over are a rejection.
example : seen ((stream draw (cell [false]) chunkFrames.next selected [] none []).run []) =
    (some ([], 1, none), [[]]) := by decide +kernel
example : seen ((stream draw (cell [false]) chunkFrames.next selected [] none [1, 7]).run []) =
    (none, [[]]) := by decide +kernel

-- On the frames of a list the reader is the replay of the list.
example : stream draw (cell [true]) chunkFrames.next selected [] none (chunkFrames.write [[7]]) =
    replay draw (cell [true]) selected [] [[7]] :=
  (stream_write chunkFrames draw (cell [true]) selected).1 [] [[7]]

/-- A chunk, two coins of one block, and a second chunk. -/
def twice : Hearing (List UInt8) Unit (fun _ => Bool) (List UInt8 × Bool × Bool × List UInt8) :=
  .hear fun first => .coin () fun one => .coin () fun other => .hear fun second =>
    .done (first, one, other, second)

/-- What a run of `twice` gave. -/
def seenTwice (run : Option (Path (List UInt8) Unit (fun _ => Bool) ×
    (List UInt8 × Bool × Bool × List UInt8)) × List (List (List UInt8))) :=
  (run.1.map (·.2), run.2)

-- Two coins of one block come from one cell, by their index in the block.
example : seenTwice ((stream draw (cell [true, false]) chunkFrames.next twice [] none
    [1, 7, 1, 8]).run []) = (some ([7], true, false, [8]), [[[7]]]) := by decide +kernel
-- A seed with a bit for one coin gives no second coin.
example : seenTwice ((stream draw (cell [true]) chunkFrames.next twice [] none
    [1, 7, 1, 8]).run []) = (none, [[[7]]]) := by decide +kernel

-- Bytes that are a chunk and then no chunk. The reader that reads as it hears has asked a
-- cell before it meets the bad byte; the guarded reader asks none, as the replay does, which
-- is given no list.
example : seenTwice ((stream draw (cell [true, false]) chunkFrames.next twice [] none
    [0, 5, 7]).run []) = (none, [[[]]]) := by decide +kernel
example : seenTwice ((chunkFrames.guarded draw (cell [true, false]) twice [0, 5, 7]).run []) =
    (none, []) := by decide

-- The guarded reader on every input, at these: the replay of the parsed list.
example : chunkFrames.guarded draw (cell [true, false]) twice [1, 7, 1, 8] =
    replay draw (cell [true, false]) twice [] [[7], [8]] := by
  rw [Frames.guarded_eq]; rfl

end DemonstrandumTests.Bridge.Line.Chunks
