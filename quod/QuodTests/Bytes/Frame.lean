module

meta import Quod.Bytes.Frame
import QuodTests.Support.Expect

/-!
# Tests of the canonical bytes

Each piece is written in its stated form and read back. Chosen sequences that the writer does not
produce are refused, each with the error that names why.
-/

namespace QuodTests.Bytes.Frame

open Quod.Datum.Bytes QuodTests

/-! ## Naturals -/

#guard writeNatural 0 == [0]
#guard writeNatural 127 == [127]
#guard writeNatural 128 == [128, 1]
#guard writeNatural 300 == [172, 2]
#guard writeNatural 16384 == [128, 128, 1]

-- Every natural below 600, and naturals around powers of two up to 2 ^ 200, read back.
#guard (List.range 600).all fun n => gives (readWhole natural (writeNatural n)) n
#guard (List.range 201).all fun k =>
  [2 ^ k - 1, 2 ^ k, 2 ^ k + 1].all fun n => gives (readWhole natural (writeNatural n)) n

-- A longer form of a natural is refused: zero, 1 and 128 with a last digit of zero.
#guard refuses (readWhole natural [128, 0]) .longNatural
#guard refuses (readWhole natural [129, 0]) .longNatural
#guard refuses (readWhole natural [128, 129, 0]) .longNatural
-- A natural that ends before its last digit is refused.
#guard refuses (readWhole natural []) .truncated
#guard refuses (readWhole natural [128]) .truncated
#guard refuses (readWhole natural [255, 255]) .truncated

/-! ## Bytes and text -/

#guard writeBytes [9, 8, 7] == [3, 9, 8, 7]
#guard gives (readWhole bytes [3, 9, 8, 7]) [9, 8, 7]
-- A reader takes the bytes of its value and no more.
#guard gives ((bytes *> natural).run [1, 9, 5, 7]) (5, [7])
#guard refuses (readWhole bytes [3, 9, 8]) .truncated
-- A field of a fixed width takes that many bytes and carries their number.
#guard gives ((fun field : { value : List UInt8 // value.length = 2 } => field.val) <$>
  readWhole (fixed 2) [4, 5]) [4, 5]
#guard refuses (readWhole (fixed 2) [4]) .truncated

#guard writeText "aé" == [3, 97, 195, 169]
#guard ["", "quod", "aé", "∀ x, 証明"].all fun value =>
  gives (readWhole text (writeText value)) value
-- Not UTF-8: a lone continuation byte, a byte that no encoding has, a longer form of a character
-- in two and in three bytes, a surrogate, a code point above the last one, and a character cut
-- off by the length.
#guard refuses (readWhole text [1, 128]) .notText
#guard refuses (readWhole text [1, 255]) .notText
#guard refuses (readWhole text [2, 192, 128]) .notText
#guard refuses (readWhole text [3, 224, 128, 128]) .notText
#guard refuses (readWhole text [3, 237, 160, 128]) .notText
#guard refuses (readWhole text [4, 244, 144, 128, 128]) .notText
#guard refuses (readWhole text [1, 195, 169]) .notText

/-! ## Lists -/

#guard writeList writeNatural [1, 300, 0] == [3, 1, 172, 2, 0]
#guard [[], [0], [1, 300, 0], List.range 200].all fun values =>
  gives (readWhole (list natural) (writeList writeNatural values)) values
#guard gives (readWhole (list (list text))
    (writeList (writeList writeText) [["a", "b"], [], ["c"]]))
  [["a", "b"], [], ["c"]]
-- A count above the items there are is refused.
#guard refuses (readWhole (list natural) [3, 1, 2]) .truncated
-- A count above the bytes that are left is refused before any item is read: here the count is
-- 2 ^ 35 and the reader of an item, against its contract, takes no byte.
#guard refuses (readWhole (list (pure ())) [128, 128, 128, 128, 128, 1]) .truncated

/-! ## Whole values and items -/

-- A whole value is its bytes and nothing after them.
#guard refuses (readWhole natural [5, 0]) (.trailing 1)
-- An item that is stored or digested is the version and then the value.
#guard encode writeNatural 300 == [version.toUInt8, 172, 2]
#guard gives (decode natural (encode writeNatural 300)) 300
#guard gives (decode text (encode writeText "quod")) "quod"
-- Another version, and bytes after the value, are refused.
#guard refuses (decode natural [1, 5]) (.version 1)
#guard refuses (decode natural [version.toUInt8, 5, 0]) (.trailing 1)
#guard refuses (decode natural []) .truncated

/-! ## By the kernel

The laws of the pieces at chosen values: what is written is read back, alone and as an item. -/

example : readWhole (list natural) (writeList writeNatural [1, 300, 0]) = .ok [1, 300, 0] :=
  (list_readsBack natural_readsBack writeNatural_ne_nil).readWhole _
example : decode bytes (encode writeBytes [9, 8, 7]) = .ok [9, 8, 7] :=
  bytes_readsBack.decode _
example : decode boolean (encode writeBool true) = .ok true :=
  boolean_readsBack.decode _
example : (writeList writeNatural [1, 2] = writeList writeNatural [1, 3]) → False := fun same =>
  absurd ((list_readsBack natural_readsBack writeNatural_ne_nil).injective same) (by decide)
example : (encode writeBytes [1] = encode writeBytes [2]) → False := fun same =>
  absurd (encode_injective bytes_readsBack.injective same) (by decide)

end QuodTests.Bytes.Frame
