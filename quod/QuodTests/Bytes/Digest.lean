module

meta import Quod.Bytes.Digest

/-!
# Tests of the digest

SHA-256 against the standard's examples and against another implementation (Python's `hashlib`)
at the lengths where the padding changes shape: the last length whose padding fits the block
and the first that needs another (55 and 56 bytes; 119 and 120), around a whole block (63, 64,
65), and a message of 8,192 bytes, whose length in bits does not fit two bytes.
-/

namespace QuodTests.Bytes.Digest

open Quod.Datum

/-- The bytes `7 * i + 3` modulo 256 for `i` below `size`. -/
meta def pattern (size : Nat) : ByteArray :=
  ⟨(Array.range size).map fun i => (7 * i + 3).toUInt8⟩

-- The empty message.
#guard (Digest.of "".toUTF8).hex =
  "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"

-- `abc`.
#guard (Digest.of "abc".toUTF8).hex =
  "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"

-- A message of two blocks after padding (FIPS 180-4, 448 bits).
#guard (Digest.of "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8).hex =
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"

#guard (Digest.of (pattern 55)).hex =
  "e7313d333c272e639f790978283f9eb392e843d0f29b7016828bb1daa4aac70b"

#guard (Digest.of (pattern 56)).hex =
  "4324d65f3c103567f5589c710bc08f8523f929a9272e3af36fc968e52abc6c27"

#guard (Digest.of (pattern 63)).hex =
  "81c80242132f230c3bd41b3e63bbcff16107339549214a99614ff26664625055"

#guard (Digest.of (pattern 64)).hex =
  "39e3d7b6b5d075d37d053ad89b24b41bef4f3c29760c84447cab3f3be1882241"

#guard (Digest.of (pattern 65)).hex =
  "aacca6ff74fdbb296d165a45cecfa04e5127bc008770fbbdd48006f2d2fae95e"

#guard (Digest.of (pattern 119)).hex =
  "9ce7368e4daf32341631b492e80359dc9f594b48453cd0dd5bf0b19279cc177e"

#guard (Digest.of (pattern 120)).hex =
  "7836b787757e95e58b3ca5aec90b1b004e8deba1e50e9675af9cabf1a13a04b5"

#guard (Digest.of (pattern 200)).hex =
  "2c7e18c942ef065b526a2d4e5546283749cd3ddfb51d8fc71f42717363685f46"

#guard (Digest.of (pattern 8192)).hex =
  "79a68194a5a1dc354264d70a556ff0a6acf1478d589a98cbb22bbb81fe55b5e5"

/-! A digest is written as its 32 bytes and read back; fewer bytes are refused. -/

#guard
  match (Digest.read.run (Digest.write ByteArray.empty (Digest.of "abc".toUTF8))).run 0 with
  | .ok (digest, position) => digest == Digest.of "abc".toUTF8 && position == 32
  | .error _ => false

#guard
  match (Digest.read.run (pattern 31)).run 0 with
  | .error error => error == .truncated
  | .ok _ => false

end QuodTests.Bytes.Digest
