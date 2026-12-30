module

import Quod.Bytes.Digest.Laws
import Quod.Bytes.Digest.Pieces

/-!
# Tests of the digest in the kernel

The kernel computes SHA-256 from the packed bytes (`Sha256.packed`) at the messages of
`QuodTests.Bytes.Digest`, whose digests another implementation gives: the lengths where the
padding changes shape, those around a whole block, and 8,192 bytes. By the law
(`Sha256.packed_of`) the digests are those of `Sha256.hash`, which no compiled code computes here.
One bit of a message changed gives another digest.
-/

namespace QuodTests.Bytes.Digest.Packed

open Quod.Datum Quod.Datum.Bytes

/-- The bytes `7 * i + 3` modulo 256 for `i` below `size`. -/
def pattern (size : Nat) : List UInt8 := (List.range size).map fun i => (7 * i + 3).toUInt8

-- The empty message, and `abc`.
example : Sha256.packed (.of []) =
    0xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 := by
  decide +kernel
example : Sha256.packed (.of [97, 98, 99]) =
    0xba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad := by
  decide +kernel

-- The lengths around the end of the padding and of a block.
example : Sha256.packed (.of (pattern 1)) =
    0x084fed08b978af4d7d196a7446a86b58009e636b611db16211b65a9aadff29c5 := by
  decide +kernel
example : Sha256.packed (.of (pattern 54)) =
    0x160bbf14b458c877b7049e7cb5771dd653930f97d20bdd8ee795c16062906233 := by
  decide +kernel
example : Sha256.packed (.of (pattern 55)) =
    0xe7313d333c272e639f790978283f9eb392e843d0f29b7016828bb1daa4aac70b := by
  decide +kernel
example : Sha256.packed (.of (pattern 56)) =
    0x4324d65f3c103567f5589c710bc08f8523f929a9272e3af36fc968e52abc6c27 := by
  decide +kernel
example : Sha256.packed (.of (pattern 57)) =
    0x35df609437dcfea3279283ab79fd554e2bf78f8f7ae2de532d8ee300b09e8f73 := by
  decide +kernel
example : Sha256.packed (.of (pattern 63)) =
    0x81c80242132f230c3bd41b3e63bbcff16107339549214a99614ff26664625055 := by
  decide +kernel
example : Sha256.packed (.of (pattern 64)) =
    0x39e3d7b6b5d075d37d053ad89b24b41bef4f3c29760c84447cab3f3be1882241 := by
  decide +kernel
example : Sha256.packed (.of (pattern 65)) =
    0xaacca6ff74fdbb296d165a45cecfa04e5127bc008770fbbdd48006f2d2fae95e := by
  decide +kernel
example : Sha256.packed (.of (pattern 119)) =
    0x9ce7368e4daf32341631b492e80359dc9f594b48453cd0dd5bf0b19279cc177e := by
  decide +kernel
example : Sha256.packed (.of (pattern 120)) =
    0x7836b787757e95e58b3ca5aec90b1b004e8deba1e50e9675af9cabf1a13a04b5 := by
  decide +kernel
example : Sha256.packed (.of (pattern 127)) =
    0xa8d23e75d936f303d248888d9b165ee543f4cbafcad3c9dd2a79bd84faa11d07 := by
  decide +kernel
example : Sha256.packed (.of (pattern 128)) =
    0xd2742f1f4ac6bb7ca2b239ee18402ba8b3f9f8e652d2a72973c2b9ba11c08cf6 := by
  decide +kernel
example : Sha256.packed (.of (pattern 129)) =
    0x307f8fc2c1622b92762e818d39a185d4d667ad49a4b07ceae1f4afa008a93ec4 := by
  decide +kernel
example : Sha256.packed (.of (pattern 200)) =
    0x2c7e18c942ef065b526a2d4e5546283749cd3ddfb51d8fc71f42717363685f46 := by
  decide +kernel

-- A message whose length in bits does not fit two bytes.
example : Sha256.packed (.of (pattern 8192)) =
    0x79a68194a5a1dc354264d70a556ff0a6acf1478d589a98cbb22bbb81fe55b5e5 := by
  decide +kernel

/-- The law gives the digest of `Sha256.hash` from what the kernel computed. -/
example : number (Sha256.hash ⟨(pattern 55).toArray⟩).data.toList =
    0xe7313d333c272e639f790978283f9eb392e843d0f29b7016828bb1daa4aac70b := by
  rw [← Sha256.packed_of]
  decide +kernel

-- One bit of the last byte changed.
example : Sha256.packed (.of [97, 98, 99]) ≠ Sha256.packed (.of [97, 98, 98]) := by
  decide +kernel
-- A zero byte before the message: the same natural, another length.
example : (Packed.of [0, 97]).number = (Packed.of [97]).number ∧
    Sha256.packed (.of [0, 97]) ≠ Sha256.packed (.of [97]) := by
  decide +kernel


/-! The digest of pieces, in the kernel: that of their bytes, whatever pieces they are. -/

example : (Pieces.raw [97, 98, 99]).digest =
    0xba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad := by
  decide +kernel
example : (.natural 97 ++ (.last 1 98 ++ .raw [99]) : Pieces).digest =
    0xba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad := by
  decide +kernel

end QuodTests.Bytes.Digest.Packed
