module

meta import Quod.Datum.Bytes
import QuodTests.Datum.Expect

/-!
# Tests of the canonical bytes

Each piece is written in its stated form and read back. Chosen sequences that the writer does not
produce are refused, each with the error that names why.
-/

namespace QuodTests.Datum.Bytes

open Quod.Datum.Bytes QuodTests.Datum

/-- The result of reading a whole value by `reader` from the bytes `bytes`, without the version. -/
meta def readAll {α : Type} (reader : Reader α) (bytes : List UInt8) : Except ReadError α :=
  (·.1) <$> (reader.run ⟨bytes.toArray⟩).run 0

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
-- A reader takes the bytes of its value and no more.
#guard gives ((readBytes *> readNat).run ⟨#[1, 9, 5, 7]⟩ |>.run 0) (5, 3)
#guard refuses (readAll readBytes [3, 9, 8]) .truncated

#guard (writeText .empty "aé").data == #[3, 97, 195, 169]
#guard ["", "quod", "aé", "∀ x, 証明"].all fun text =>
  gives (readAll readText (writeText .empty text).data.toList) text
-- Not UTF-8: a lone continuation byte, a byte that no encoding has, a longer form of a character
-- in two and in three bytes, a surrogate, a code point above the last one, and a character cut
-- off by the length.
#guard refuses (readAll readText [1, 128]) .notText
#guard refuses (readAll readText [1, 255]) .notText
#guard refuses (readAll readText [2, 192, 128]) .notText
#guard refuses (readAll readText [3, 224, 128, 128]) .notText
#guard refuses (readAll readText [3, 237, 160, 128]) .notText
#guard refuses (readAll readText [4, 244, 144, 128, 128]) .notText
#guard refuses (readAll readText [1, 195, 169]) .notText

/-! ## Lists -/

#guard (writeList writeNat .empty [1, 300, 0]).data == #[3, 1, 172, 2, 0]
#guard [[], [0], [1, 300, 0], List.range 200].all fun items =>
  gives (readAll (readList readNat) (writeList writeNat .empty items).data.toList) items
#guard gives (readAll (readList (readList readText))
    (writeList (writeList writeText) .empty [["a", "b"], [], ["c"]]).data.toList)
  [["a", "b"], [], ["c"]]
-- A count above the items there are is refused.
#guard refuses (readAll (readList readNat) [3, 1, 2]) .truncated
-- A count above the bytes that are left is refused before any item is read: here the count is
-- 2 ^ 35 and the reader of an item, against its contract, takes no byte.
#guard refuses (readAll (readList (pure ())) [128, 128, 128, 128, 128, 1]) .truncated

/-! ## Whole values -/

#guard (encode writeNat 300).data == #[version.toUInt8, 172, 2]
#guard gives (decode readNat (encode writeNat 300)) 300
#guard gives (decode readText (encode writeText "quod")) "quod"
-- Another version, and bytes after the value, are refused.
#guard refuses (decode readNat ⟨#[1, 5]⟩) (.version 1)
#guard refuses (decode readNat ⟨#[version.toUInt8, 5, 0]⟩) (.trailing 1)
#guard refuses (decode readNat ⟨#[]⟩) .truncated

end QuodTests.Datum.Bytes
