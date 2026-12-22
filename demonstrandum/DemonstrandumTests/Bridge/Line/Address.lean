module

import Demonstrandum.Bridge.Line.Address

/-! The address of a cell: the bytes of an input and of a cell. Two tags with their claims'
bytes, and two lists of naturals, give two inputs. The controls: written bare, without frames,
two inputs and two lists of naturals meet. -/

namespace DemonstrandumTests.Bridge.Line.Address

open Demonstrandum

example : naturalFrames [3, 300] = [1, 3, 2, 172, 2] := by decide
example : taggedInput [7] [] [1] = [1, 7, 0, 1, 1] := by decide
example : taggedInput [7] [3] [1] = [1, 7, 2, 1, 3, 1, 1] := by decide
example : addressCell [5] (taggedInput [7] [] [1]) [[0]] = [1, 5, 5, 1, 7, 0, 1, 1, 1, 0] := by
  decide

-- A chunk heard is its frame appended.
example : addressCell [5] [6] ([[0]] ++ [[8, 8]]) = addressCell [5] [6] [[0]] ++ [2, 8, 8] :=
  addressCell_append [5] [6] [[0]] [8, 8]

example : taggedInput [7] [] [1, 2] ≠ taggedInput [7, 1] [] [2] := by decide
-- Two lists of naturals give two inputs at one tag and one claim's bytes, also where the bytes
-- of the naturals, written bare, are the same.
example : taggedInput [7] [1, 2] [1] ≠ taggedInput [7] [12] [1] := by decide
example : naturalFrames [1, 2] ≠ naturalFrames [12] := by decide
example (naturals naturals' : List Nat) (same : naturalFrames naturals = naturalFrames naturals') :
    naturals = naturals' :=
  naturalFrames_injective same

-- The controls: a tag and a claim's bytes written bare, with no frames, meet, and so does an
-- input with its naturals written bare: the natural 1 with the claim's bytes [1] and no natural
-- with the claim's bytes [1, 1]. Framed, the two inputs differ.
example : [7] ++ [1, 2] = [7, 1] ++ ([2] : List UInt8) := rfl
example : [7] ++ ([1].map Quod.Datum.Bytes.writeNatural).flatten ++ [1] =
    [7] ++ (([] : List Nat).map Quod.Datum.Bytes.writeNatural).flatten ++
      ([1, 1] : List UInt8) := by
  decide
example : taggedInput [7] [1] [1] ≠ taggedInput [7] [] [1, 1] := by decide

end DemonstrandumTests.Bridge.Line.Address
