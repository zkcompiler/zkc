module

meta import Quod.Datum.Bytes

/-!
# Tests of the canonical bytes

Each piece is written in its stated form and read back; every sequence that the writer does not
produce is refused with the error that names why.
-/

namespace QuodTests.Datum.Bytes

open Quod.Datum.Bytes

/-- The result of reading a whole value by `reader` from the bytes `bytes`, without the version. -/
meta def readAll {α : Type} (reader : Reader α) (bytes : List UInt8) : Except ReadError α :=
  (·.1) <$> (reader.run ⟨bytes.toArray⟩).run 0

/-- Whether `result` is the value `expected`. -/
meta def gives {α : Type} [BEq α] (result : Except ReadError α) (expected : α) : Bool :=
  match result with
  | .ok value => value == expected
  | .error _ => false

/-- Whether `result` is the error `expected`. -/
meta def refuses {α : Type} (result : Except ReadError α) (expected : ReadError) : Bool :=
  match result with
  | .ok _ => false
  | .error error => error == expected

/-! ## Naturals -/

#guard (writeNat .empty 0).data == #[0]
#guard (writeNat .empty 127).data == #[127]
#guard (writeNat .empty 128).data == #[128, 1]
#guard (writeNat .empty 300).data == #[172, 2]
#guard (writeNat .empty 16384).data == #[128, 128, 1]

-- Every natural below 600, and naturals around powers of two up to 2 ^ 200, read back.
#guard (List.range 600).all fun n => gives (readAll readNat (writeNat .empty n).data.toList) n
#guard (List.range 201).all fun k =>
  [2 ^ k - 1, 2 ^ k, 2 ^ k + 1].all fun n => gives (readAll readNat (writeNat .empty n).data.toList) n

-- A longer form of a natural is refused: zero, 1 and 128 with a last digit of zero.
#guard refuses (readAll readNat [128, 0]) .longNatural
#guard refuses (readAll readNat [129, 0]) .longNatural
#guard refuses (readAll readNat [128, 129, 0]) .longNatural
-- A natural that ends before its last digit is refused.
#guard refuses (readAll readNat []) .truncated
#guard refuses (readAll readNat [128]) .truncated
#guard refuses (readAll readNat [255, 255]) .truncated

/-! ## Bytes and text -/

#guard (writeBytes .empty ⟨#[9, 8, 7]⟩).data == #[3, 9, 8, 7]
#guard gives (ByteArray.data <$> readAll readBytes [3, 9, 8, 7]) #[9, 8, 7]
#guard refuses (readAll readBytes [3, 9, 8]) .truncated

#guard (writeText .empty "aé").data == #[3, 97, 195, 169]
#guard ["", "quod", "aé", "∀ x, 証明"].all fun text =>
  gives (readAll readText (writeText .empty text).data.toList) text
-- Not UTF-8: a lone continuation byte, a byte that no encoding has, a longer form of a character.
#guard refuses (readAll readText [1, 128]) .notText
#guard refuses (readAll readText [1, 255]) .notText
#guard refuses (readAll readText [2, 192, 128]) .notText

/-! ## Lists -/

#guard (writeList writeNat .empty [1, 300, 0]).data == #[3, 1, 172, 2, 0]
#guard [[], [0], [1, 300, 0], List.range 200].all fun items =>
  gives (readAll (readList readNat) (writeList writeNat .empty items).data.toList) items
#guard gives (readAll (readList (readList readText))
    (writeList (writeList writeText) .empty [["a", "b"], [], ["c"]]).data.toList)
  [["a", "b"], [], ["c"]]
-- A count above the items there are is refused.
#guard refuses (readAll (readList readNat) [3, 1, 2]) .truncated

/-! ## Whole values -/

#guard (encode writeNat 300).data == #[version.toUInt8, 172, 2]
#guard gives (decode readNat (encode writeNat 300)) 300
#guard gives (decode readText (encode writeText "quod")) "quod"
-- Another version, and bytes after the value, are refused.
#guard refuses (decode readNat ⟨#[1, 5]⟩) (.version 1)
#guard refuses (decode readNat ⟨#[version.toUInt8, 5, 0]⟩) (.trailing 1)
#guard refuses (decode readNat ⟨#[]⟩) .truncated

end QuodTests.Datum.Bytes
