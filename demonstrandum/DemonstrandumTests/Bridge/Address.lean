module

import Demonstrandum.Bridge.Address

/-! The address of a cell: the bytes of a root, of an input and of a cell, the cell of one
public specification, tag, claim's bytes and list of chunks, and two purposes of one verifier
with no cell in common. The controls: written bare, without frames, two specifications and two
inputs meet. -/

namespace DemonstrandumTests.Bridge.Address

open Demonstrandum

/-- A public specification with one byte in each field but the purpose. -/
def spec (purpose : List UInt8) : Public := ⟨[1], [2], [3], [4], [], purpose⟩

example : (spec [9]).root = [1, 1, 1, 2, 1, 3, 1, 4, 0, 1, 9] := by decide
example : taggedInput [7] [1] = [1, 7, 1, 1] := by decide
example : addressCell [5] (taggedInput [7] [1]) [[0]] = [1, 5, 4, 1, 7, 1, 1, 1, 0] := by decide

-- A chunk heard is its frame appended.
example : addressCell [5] [6] ([[0]] ++ [[8, 8]]) = addressCell [5] [6] [[0]] ++ [2, 8, 8] :=
  addressCell_append [5] [6] [[0]] [8, 8]

-- Two purposes give two roots, and no common cell at any input and chunks heard.
example : (spec [9]).root ≠ (spec [8]).root := by decide
example (input input' : List UInt8) (heard heard' : List (List UInt8)) :
    addressCell (spec [9]).root input heard ≠ addressCell (spec [8]).root input' heard' :=
  addressCell_apart (by decide) input input' heard heard'

-- One cell is the cell of one specification, tag, claim's bytes and chunks.
example (key key' : Public × (List UInt8 × List UInt8) × List (List UInt8))
    (same : addressCell key.1.root (taggedInput key.2.1.1 key.2.1.2) key.2.2 =
      addressCell key'.1.root (taggedInput key'.2.1.1 key'.2.1.2) key'.2.2) : key = key' :=
  addressCell_injective same

example : taggedInput [7] [1, 2] ≠ taggedInput [7, 1] [2] := by decide

-- The controls: the fields written bare, with no frames, of two specifications meet, and so do
-- a tag and a claim's bytes written bare.
example : (spec [9]).fields.flatten = (⟨[1], [2], [3], [4], [9], []⟩ : Public).fields.flatten := by
  decide
example : [7] ++ [1, 2] = [7, 1] ++ ([2] : List UInt8) := rfl

end DemonstrandumTests.Bridge.Address
