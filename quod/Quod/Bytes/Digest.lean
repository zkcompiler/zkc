module

public import Quod.Bytes.Packed

/-!
# The digest

A definition is identified by the digest of its canonical bytes. The digest is SHA-256
(FIPS 180-4), of the name of a domain and then the bytes: the domain says what the bytes are
the canonical bytes of, so the bytes of one kind of thing are never digested as the bytes of
another. The parts of code in hand are digested with no domain (`Digest.ofBytes`), since they
begin with the version and then say which part they are (`Quod.Codec.Digest`).

`Sha256.hash` is run as compiled code, and it is the definition to read. The kernel computes the
same function of packed bytes (`Sha256.packed` in `Quod.Bytes.Digest.Packed`, and
`Sha256.packed_of` in `Quod.Bytes.Digest.Laws`), where a digest is one natural
(`Digest.number`).

The words of the state, of the schedule and of the constants are in vectors of a fixed size and
every index is shown to be in range, so no access can fail.
-/

namespace Quod.Datum

public section

/-! ## SHA-256 -/

namespace Sha256

/-- The round constants: the first 32 bits of the fractional parts of the cube roots of the
first 64 primes. -/
private def roundConstants : Vector UInt32 64 := #v[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The initial state: the first 32 bits of the fractional parts of the square roots of the
first 8 primes. -/
private def initialState : Vector UInt32 8 := #v[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

private def rotateRight (word : UInt32) (count : UInt32) : UInt32 :=
  (word >>> count) ||| (word <<< (32 - count))

/-- The message, a byte `0x80`, zeros up to 8 bytes before a multiple of 64, and the length of
the message in bits as 8 bytes, most significant first. -/
private def pad (message : ByteArray) : ByteArray := Id.run do
  let mut out := message.push 0x80
  for _ in [0 : (119 - message.size % 64) % 64] do
    out := out.push 0
  let bits := message.size * 8
  for i in [0 : 8] do
    out := out.push (bits >>> (8 * (7 - i))).toUInt8
  return out

/-- The 64 words of the schedule of a block, which is given by its 64 bytes. -/
private def schedule (block : Fin 64 → UInt8) : Vector UInt32 64 := Id.run do
  let mut words : Vector UInt32 64 := Vector.replicate 64 0
  for inRange : i in [0 : 16] do
    have : i < 16 := inRange.upper
    let byte (j : Fin 4) : UInt32 := (block ⟨4 * i + j, by omega⟩).toUInt32
    words := words.set i ((byte 0 <<< 24) ||| (byte 1 <<< 16) ||| (byte 2 <<< 8) ||| byte 3)
  for inRange : i in [16 : 64] do
    have : 16 ≤ i := inRange.lower
    have : i < 64 := inRange.upper
    let w15 := words[i - 15]
    let w2 := words[i - 2]
    let s0 := rotateRight w15 7 ^^^ rotateRight w15 18 ^^^ (w15 >>> 3)
    let s1 := rotateRight w2 17 ^^^ rotateRight w2 19 ^^^ (w2 >>> 10)
    words := words.set i (words[i - 16] + s0 + words[i - 7] + s1)
  return words

/-- The state after a block. -/
private def compress (state : Vector UInt32 8) (block : Fin 64 → UInt8) : Vector UInt32 8 :=
  Id.run do
  let words := schedule block
  let mut a := state[0]
  let mut b := state[1]
  let mut c := state[2]
  let mut d := state[3]
  let mut e := state[4]
  let mut f := state[5]
  let mut g := state[6]
  let mut h := state[7]
  for inRange : i in [0 : 64] do
    have : i < 64 := inRange.upper
    let s1 := rotateRight e 6 ^^^ rotateRight e 11 ^^^ rotateRight e 25
    let choice := (e &&& f) ^^^ (~~~e &&& g)
    let t1 := h + s1 + choice + roundConstants[i] + words[i]
    let s0 := rotateRight a 2 ^^^ rotateRight a 13 ^^^ rotateRight a 22
    let majority := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let t2 := s0 + majority
    h := g
    g := f
    f := e
    e := d + t1
    d := c
    c := b
    b := a
    a := t1 + t2
  return #v[state[0] + a, state[1] + b, state[2] + c, state[3] + d,
    state[4] + e, state[5] + f, state[6] + g, state[7] + h]

/-- The SHA-256 of a message: 32 bytes. -/
def hash (message : ByteArray) : ByteArray := Id.run do
  let padded := pad message
  let mut state := initialState
  for inRange : block in [0 : padded.size / 64] do
    have : block < padded.size / 64 := inRange.upper
    state := compress state fun j => padded[64 * block + j.val]'(by omega)
  let mut out := ByteArray.emptyWithCapacity 32
  for word in state do
    for i in [0 : 4] do
      out := out.push (word >>> (8 * (3 - i).toUInt32)).toUInt8
  return out

/-- The output loop writes four bytes for each of the eight words. -/
theorem size_hash (message : ByteArray) : (hash message).size = 32 := by
  simp [hash]
  generalize List.foldl _ initialState _ = state
  rw [← Vector.foldl_toList]
  have n : 32 = (ByteArray.emptyWithCapacity 32).size + state.toList.length * 4 := by
    rw [Vector.length_toList]
    rfl
  conv => rhs; rw [n]
  generalize ByteArray.emptyWithCapacity 32 = out
  induction state.toList generalizing out with
  | nil => rfl
  | cons word rest ih =>
    rw [List.foldl_cons, ih]
    simp [List.range']
    omega

/-- **Two different sequences of bytes with one SHA-256.** -/
@[expose] def Collide (first second : List UInt8) : Prop :=
  first ≠ second ∧ hash ⟨first.toArray⟩ = hash ⟨second.toArray⟩

end Sha256

/-! ## Digests -/

/-- Bytes in hexadecimal, two digits a byte, in lower case. -/
def Bytes.hex (bytes : ByteArray) : String :=
  String.ofList (bytes.data.toList.flatMap fun (byte : UInt8) =>
    [Nat.digitChar (byte >>> 4).toNat, Nat.digitChar (byte &&& 15).toNat])

/-- A digest occupies exactly 32 bytes. Its writer omits a length field. -/
structure Digest where private mk ::
  bytes : ByteArray
  size : bytes.size = 32
  deriving BEq, Hashable, ReflBEq, LawfulBEq

namespace Digest

theorem ext {left right : Digest} (same : left.bytes = right.bytes) : left = right := by
  cases left
  cases right
  cases same
  rfl

/-- The digest of canonical bytes in a domain: the SHA-256 of the domain's name, written as
text with its length, and then the bytes. Two domains never digest the same sequence: the
name with its length is a prefix that no other name's is. The bytes become an array only here,
as the input of the hash. -/
def of (domain : String) (canonical : List UInt8) : Digest :=
  ⟨Sha256.hash ⟨(Bytes.writeText domain ++ canonical).toArray⟩, Sha256.size_hash _⟩

/-- The digest of bytes with no domain, their SHA-256 alone: for bytes that say themselves what
they are the bytes of. -/
def ofBytes (bytes : List UInt8) : Digest :=
  ⟨Sha256.hash ⟨bytes.toArray⟩, Sha256.size_hash _⟩

/-- The digest in hexadecimal, 64 digits in lower case. -/
def hex (digest : Digest) : String :=
  Bytes.hex digest.bytes

/-- The bytes of a digest: its 32 bytes, with no length. -/
@[expose] def write (digest : Digest) : List UInt8 :=
  digest.bytes.data.toList

/-- The digest as one natural, the first byte highest: the number that its hexadecimal digits
write. -/
@[expose] def number (digest : Digest) : Nat :=
  Bytes.number digest.write

/-- A digest: the next 32 bytes. -/
def read : Bytes.Reader Digest :=
  (fun data => ⟨⟨data.val.toArray⟩, by simp [ByteArray.size, data.property]⟩) <$> Bytes.fixed 32

/-- The bytes of a digest are its 32 bytes. -/
theorem length_write (digest : Digest) : digest.write.length = 32 := by
  rw [write, Array.length_toList]
  exact digest.size

theorem write_ne_nil (digest : Digest) : digest.write ≠ [] :=
  List.ne_nil_of_length_pos (by rw [length_write]; decide)

/-- A digest is read back from its bytes. -/
theorem read_write : Bytes.ReadsBack read write := fun digest rest => by
  simp only [read, StateT.run_map, Bytes.fixed_write _ rest (length_write digest)]
  exact congrArg (fun digest' : Digest => Except.ok (digest', rest)) (ext rfl)

end Digest

end

end Quod.Datum
