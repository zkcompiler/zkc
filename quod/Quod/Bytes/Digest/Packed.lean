module

public import Quod.Bytes.Packed

/-!
# SHA-256 of packed bytes

SHA-256 (FIPS 180-4) as the kernel computes it fast: of packed bytes (`Quod.Bytes.Packed`), the 32
bytes of the output as one natural (`Sha256.packed`). It is the function `Sha256.hash` of
`Quod.Bytes.Digest` (`Sha256.packed_of`, in `Quod.Bytes.Digest.Laws`), which is the one that is
compiled and the one to read.

What makes it fast is how the kernel computes. The functions are the kernel's own on naturals, by
name, with no instance to unfold. The rounds are the recursor of a list applied to the list of the
constants. The eight words of the state are eight arguments. The window of sixteen words of the
schedule is one natural of 512 bits, the oldest word highest, and a round shifts it by a word. A
rotation shifts the natural that holds the word twice. A sum is cut to 32 bits once, at its end.
-/

namespace Quod.Datum.Sha256

open Bytes

@[expose] public noncomputable section

/-- The round constants, as naturals: the first 32 bits of the fractional parts of the cube roots
of the first 64 primes. -/
def packedConstants : List Nat := [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The low 32 bits of a natural. -/
@[reducible] def low (value : Nat) : Nat := Nat.mod value 0x100000000

/-- A word twice in one natural of 64 bits: its low 32 bits after a shift right by at most 32 are
the word rotated right. -/
@[reducible] def twice (word : Nat) : Nat := Nat.mul word 0x100000001

/-- Three shifts of a natural, added bit by bit without carry. -/
@[reducible] def shifts (value first second third : Nat) : Nat :=
  Nat.xor (Nat.xor (Nat.shiftRight value first) (Nat.shiftRight value second))
    (Nat.shiftRight value third)

/-- What follows a state of eight words. -/
abbrev Following := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat

/-- The rounds of a list of constants, from a window of sixteen words of the schedule and a state,
and what follows the state after them. -/
def packedRounds (constants : List Nat) (next : Following) : Nat → Following :=
  List.rec (motive := fun _ => Nat → Following) (fun _ => next)
    (fun constant _ rounds window a b c d e f g h =>
      evaluated (twice e) fun ee => evaluated (twice a) fun aa =>
      evaluated (Nat.add (Nat.add (Nat.add h (shifts ee 6 11 25))
          (Nat.xor g (Nat.land e (Nat.xor f g))))
        (Nat.add constant (Nat.shiftRight window 480))) fun t1 =>
      evaluated (low (Nat.add d t1)) fun e' =>
      evaluated (low (Nat.add t1 (Nat.add (shifts aa 2 13 22)
        (Nat.xor (Nat.land a (Nat.xor b c)) (Nat.land b c))))) fun a' =>
      evaluated (twice (low (Nat.shiftRight window 448))) fun w1 =>
      evaluated (twice (low (Nat.shiftRight window 32))) fun w14 =>
      evaluated (Nat.add (Nat.shiftLeft (Nat.mod window (Nat.pow 2 480)) 32)
        (low (Nat.add (Nat.add (Nat.shiftRight window 480) (shifts w1 7 18 35))
          (Nat.add (Nat.shiftRight window 192) (shifts w14 17 19 42))))) fun window' =>
      rounds window' a' a b c e' e f g)
    constants

/-- Eight words as one natural, the first highest. -/
def packedWords : Following := fun a b c d e f g h =>
  [b, c, d, e, f, g, h].foldl (fun high word => Nat.add (Nat.mul high 0x100000000) word) a

/-- The state after the last `count` blocks of a padded message, as one natural. -/
def packedBlocks : (count : Nat) → (padded : Nat) → Following
  | 0, _ => packedWords
  | count + 1, padded => fun a b c d e f g h =>
    evaluated (Nat.mod (Nat.shiftRight padded (Nat.mul 512 count)) (Nat.pow 2 512)) fun window =>
      packedRounds packedConstants (fun a' b' c' d' e' f' g' h' =>
        evaluated (low (Nat.add a a')) fun a => evaluated (low (Nat.add b b')) fun b =>
        evaluated (low (Nat.add c c')) fun c => evaluated (low (Nat.add d d')) fun d =>
        evaluated (low (Nat.add e e')) fun e => evaluated (low (Nat.add f f')) fun f =>
        evaluated (low (Nat.add g g')) fun g => evaluated (low (Nat.add h h')) fun h =>
        packedBlocks count padded a b c d e f g h) window a b c d e f g h

/-- The SHA-256 of packed bytes: its 32 bytes as one natural. The message is padded in one step, by
the byte `0x80`, the zeros and the length in bits as 8 bytes. -/
def packed : Packed → Nat
  | ⟨message, length⟩ =>
    evaluated (Nat.mod (Nat.sub 119 (Nat.mod length 64)) 64) fun zeros =>
    evaluated (Nat.add
      (Nat.shiftLeft (Nat.add (Nat.mul message 256) 128) (Nat.mul 8 (Nat.add zeros 8)))
      (Nat.mod (Nat.mul length 8) (Nat.pow 2 64))) fun padded =>
    evaluated (Nat.div (Nat.add (Nat.add length zeros) 9) 64) fun count =>
      packedBlocks count padded 0x6a09e667 0xbb67ae85 0x3c6ef372 0xa54ff53a
        0x510e527f 0x9b05688c 0x1f83d9ab 0x5be0cd19

end

end Quod.Datum.Sha256
