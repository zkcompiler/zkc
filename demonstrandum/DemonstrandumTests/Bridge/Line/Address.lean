module

import Demonstrandum.Bridge.Line.Address

/-! The address of a cell: the bytes of a root, of an input and of a cell, the cell of one
public specification, tag, list of naturals, claim's bytes and list of chunks, and two purposes
of one verifier with no cell in common. The controls: written bare, without frames, two
specifications, two inputs and two lists of naturals meet. -/

namespace DemonstrandumTests.Bridge.Line.Address

open Demonstrandum

/-- A public specification with one byte in each field but the purpose. -/
def spec (purpose : List UInt8) : Public := ⟨[1], [2], [3], [4], [], purpose⟩

example : (spec [9]).root = [1, 1, 1, 2, 1, 3, 1, 4, 0, 1, 9] := by decide
example : naturalFrames [3, 300] = [1, 3, 2, 172, 2] := by decide
example : taggedInput [7] [] [1] = [1, 7, 0, 1, 1] := by decide
example : taggedInput [7] [3] [1] = [1, 7, 2, 1, 3, 1, 1] := by decide
example : addressCell [5] (taggedInput [7] [] [1]) [[0]] = [1, 5, 5, 1, 7, 0, 1, 1, 1, 0] := by
  decide

-- A chunk heard is its frame appended.
example : addressCell [5] [6] ([[0]] ++ [[8, 8]]) = addressCell [5] [6] [[0]] ++ [2, 8, 8] :=
  addressCell_append [5] [6] [[0]] [8, 8]

-- Two purposes give two roots, and no common cell at any input and chunks heard.
example : (spec [9]).root ≠ (spec [8]).root := by decide
example (input input' : List UInt8) (heard heard' : List (List UInt8)) :
    addressCell (spec [9]).root input heard ≠ addressCell (spec [8]).root input' heard' :=
  addressCell_apart (by decide) input input' heard heard'

-- One cell is the cell of one specification, tag, list of naturals, claim's bytes and chunks.
example (key key' : Public × (List UInt8 × List Nat × List UInt8) × List (List UInt8))
    (same : addressCell key.1.root (taggedInput key.2.1.1 key.2.1.2.1 key.2.1.2.2) key.2.2 =
      addressCell key'.1.root (taggedInput key'.2.1.1 key'.2.1.2.1 key'.2.1.2.2) key'.2.2) :
    key = key' :=
  addressCell_injective same

example : taggedInput [7] [] [1, 2] ≠ taggedInput [7, 1] [] [2] := by decide
-- Two lists of naturals give two inputs at one tag and one claim's bytes, also where the bytes
-- of the naturals, written bare, are the same.
example : taggedInput [7] [1, 2] [1] ≠ taggedInput [7] [12] [1] := by decide
example : naturalFrames [1, 2] ≠ naturalFrames [12] := by decide
example (naturals naturals' : List Nat) (same : naturalFrames naturals = naturalFrames naturals') :
    naturals = naturals' :=
  naturalFrames_injective same

-- The controls: the fields written bare, with no frames, of two specifications meet, and so do
-- a tag and a claim's bytes written bare, and an input with its naturals written bare: the
-- natural 1 with the claim's bytes [1] and no natural with the claim's bytes [1, 1]. Framed,
-- the two inputs differ.
example : (spec [9]).fields.flatten = (⟨[1], [2], [3], [4], [9], []⟩ : Public).fields.flatten := by
  decide
example : [7] ++ [1, 2] = [7, 1] ++ ([2] : List UInt8) := rfl
example : [7] ++ ([1].map Quod.Datum.Bytes.writeNatural).flatten ++ [1] =
    [7] ++ (([] : List Nat).map Quod.Datum.Bytes.writeNatural).flatten ++
      ([1, 1] : List UInt8) := by
  decide
example : taggedInput [7] [1] [1] ≠ taggedInput [7] [] [1, 1] := by decide

end DemonstrandumTests.Bridge.Line.Address
