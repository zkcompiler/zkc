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
#guard Bytes.hex (Sha256.hash "".toUTF8) =
  "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"

-- `abc`.
#guard Bytes.hex (Sha256.hash "abc".toUTF8) =
  "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"

-- A message of two blocks after padding (FIPS 180-4, 448 bits).
#guard Bytes.hex (Sha256.hash "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8) =
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"

#guard Bytes.hex (Sha256.hash (pattern 55)) =
  "e7313d333c272e639f790978283f9eb392e843d0f29b7016828bb1daa4aac70b"

#guard Bytes.hex (Sha256.hash (pattern 56)) =
  "4324d65f3c103567f5589c710bc08f8523f929a9272e3af36fc968e52abc6c27"

#guard Bytes.hex (Sha256.hash (pattern 63)) =
  "81c80242132f230c3bd41b3e63bbcff16107339549214a99614ff26664625055"

#guard Bytes.hex (Sha256.hash (pattern 64)) =
  "39e3d7b6b5d075d37d053ad89b24b41bef4f3c29760c84447cab3f3be1882241"

#guard Bytes.hex (Sha256.hash (pattern 65)) =
  "aacca6ff74fdbb296d165a45cecfa04e5127bc008770fbbdd48006f2d2fae95e"

#guard Bytes.hex (Sha256.hash (pattern 119)) =
  "9ce7368e4daf32341631b492e80359dc9f594b48453cd0dd5bf0b19279cc177e"

#guard Bytes.hex (Sha256.hash (pattern 120)) =
  "7836b787757e95e58b3ca5aec90b1b004e8deba1e50e9675af9cabf1a13a04b5"

#guard Bytes.hex (Sha256.hash (pattern 200)) =
  "2c7e18c942ef065b526a2d4e5546283749cd3ddfb51d8fc71f42717363685f46"

#guard Bytes.hex (Sha256.hash (pattern 8192)) =
  "79a68194a5a1dc354264d70a556ff0a6acf1478d589a98cbb22bbb81fe55b5e5"

/-! A digest is of a domain and bytes: the SHA-256 of the domain's name as text and then the
bytes. The following vectors separate two domains and a change in the boundary between
the name and the bytes. -/

#guard (Digest.of "a" "bc".toUTF8).hex = Bytes.hex (Sha256.hash ⟨#[1, 97, 98, 99]⟩)
#guard Digest.of "a" "bc".toUTF8 != Digest.of "b" "bc".toUTF8
#guard Digest.of "a" "bc".toUTF8 != Digest.of "ab" "c".toUTF8
#guard Digest.of "" "abc".toUTF8 != Digest.of "a" "bc".toUTF8

/-! A digest is written as its 32 bytes and read back; fewer bytes are refused. -/

#guard
  match (Digest.read.run (Digest.write ByteArray.empty (Digest.of "test" "abc".toUTF8))).run 0 with
  | .ok (digest, position) => digest == Digest.of "test" "abc".toUTF8 && position == 32
  | .error _ => false

#guard
  match (Digest.read.run (pattern 31)).run 0 with
  | .error error => error == .truncated
  | .ok _ => false

-- Read from a nonzero offset, leaving a trailing byte. At the same offset one fewer
-- byte than the fixed width must fail even when the whole input is 32 bytes long.
#guard
  match (Digest.read.run (pattern 34)).run 1 with
  | .ok (digest, position) => digest.bytes == (pattern 34).extract 1 33 && position == 33
  | .error _ => false

#guard
  match (Digest.read.run (pattern 32)).run 1 with
  | .error error => error == .truncated
  | .ok _ => false

end QuodTests.Bytes.Digest
