module

public import Mathlib.Data.ZMod.Basic
public import QuodLibrary.Arithmetic.Spec.Presented

/-!
# The residues whose power by an order is one

**The group of a use is the residues modulo a number whose power by another, the order, is one**
(`Element`). It is written additively: the sum of two elements is the product of their residues, and
the multiple of an element by a scalar is the power of its residue. The scalars are the integers
modulo the order. A power is computed by squaring (`power`), and is the power (`power_eq`).

**Neither number is asked to be a prime**, nor the order to divide the modulus less one. The laws of
a group with its scalars hold at any two that are not zero (`QuodLibrary.PrimeGroup.Module`). The
number of elements can be another than the order. That it is the order, and that a scalar has an
inverse, are facts about two numbers that are written in the deployment: a theorem that needs one
proves it of the numbers that it names, or takes it as a premise.

**The format.** An element is its residue in a number of bytes, the low byte first. A read takes
that many bytes, and refuses a natural that is not below the modulus and one whose power by the
order is not one. So what reads is an element of the group, and an element has one sequence of bytes
(`QuodLibrary.PrimeGroup.Format`).
-/

namespace QuodLibrary.PrimeGroup

open Demonstrandum (bytesNatural)
open QuodLibrary.Arithmetic (naturalBytes)

@[expose] public section

/-! ## A power by squaring -/

/-- The power of a natural modulo another, at an exponent of at most so many bits: the square of the
power by half the exponent, and once more the natural where the exponent is odd. -/
def powerWithin (modulus base : Nat) : (bits exponent : Nat) → Nat
  | 0, _ => 1 % modulus
  | bits + 1, exponent =>
    let half := powerWithin modulus base bits (exponent / 2)
    let square := half * half % modulus
    if exponent % 2 = 1 then square * base % modulus else square

/-- The power of a natural modulo another. -/
def power (modulus base exponent : Nat) : Nat :=
  powerWithin modulus base (exponent.log2 + 1) exponent

theorem powerWithin_eq (modulus base : Nat) : (bits exponent : Nat) → exponent < 2 ^ bits →
    powerWithin modulus base bits exponent = base ^ exponent % modulus
  | 0, exponent, below => by
    obtain rfl : exponent = 0 := by simpa using below
    simp [powerWithin]
  | bits + 1, exponent, below => by
    have half := powerWithin_eq modulus base bits (exponent / 2)
      (Nat.div_lt_of_lt_mul (by rwa [Nat.pow_succ, Nat.mul_comm] at below))
    have square : base ^ (exponent / 2) * base ^ (exponent / 2) = base ^ (2 * (exponent / 2)) := by
      rw [← pow_add]
      congr 1
      omega
    simp only [powerWithin, half, ← Nat.mul_mod, square]
    split
    · next odd =>
      rw [Nat.mod_mul_mod, ← pow_succ]
      congr 2
      omega
    · congr 2
      omega

/-- **What is computed is the power.** -/
theorem power_eq (modulus base exponent : Nat) :
    power modulus base exponent = base ^ exponent % modulus :=
  powerWithin_eq modulus base _ exponent Nat.lt_log2_self

/-! ## The elements -/

/-- **An element of the group**: a residue modulo a number whose power by the order is one. -/
structure Element (modulus order : Nat) where
  residue : Nat
  below : residue < modulus
  member : residue ^ order % modulus = 1 % modulus
  deriving DecidableEq

namespace Element

variable {modulus order : Nat}

@[ext] theorem ext {x y : Element modulus order} (same : x.residue = y.residue) : x = y := by
  cases x
  cases y
  cases same
  rfl

/-- The sum of two elements: the product of their residues. -/
instance : Add (Element modulus order) where
  add x y := {
    residue := x.residue * y.residue % modulus
    below := Nat.mod_lt _ (Nat.zero_lt_of_lt x.below)
    member := by
      rw [← Nat.pow_mod, Nat.mul_pow, Nat.mul_mod, x.member, y.member, ← Nat.mul_mod,
        Nat.one_mul] }

/-- The multiple of an element by a natural: the power of its residue. -/
def scale (scalar : Nat) (x : Element modulus order) : Element modulus order where
  residue := power modulus x.residue scalar
  below := by
    rw [power_eq]
    exact Nat.mod_lt _ (Nat.zero_lt_of_lt x.below)
  member := by
    rw [power_eq, ← Nat.pow_mod, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul, Nat.pow_mod, x.member,
      ← Nat.pow_mod, Nat.one_pow]

/-- The multiple of an element by a scalar. -/
instance : SMul (ZMod order) (Element modulus order) := ⟨fun scalar => scale scalar.val⟩

/-- The element of the residue one, which is the zero of the group. -/
instance [NeZero modulus] : Zero (Element modulus order) where
  zero := {
    residue := 1 % modulus
    below := Nat.mod_lt _ (Nat.pos_of_neZero modulus)
    member := by rw [← Nat.pow_mod, Nat.one_pow] }

/-! ## The format -/

/-- The bytes of an element: its residue in a number of bytes, the low byte first. -/
def write (width : Nat) (x : Element modulus order) : List UInt8 := naturalBytes width x.residue

/-- An element from the front of bytes, with the bytes after it. Nothing where the bytes are fewer
than those of an element, where the natural that they are is not below the modulus, and where its
power by the order is not one. -/
def read (width : Nat) (bytes : List UInt8) : Option (Element modulus order × List UInt8) :=
  if (bytes.take width).length = width then
    if inside : bytesNatural (bytes.take width) < modulus ∧
        power modulus (bytesNatural (bytes.take width)) order = 1 % modulus then
      some (⟨_, inside.1, by rw [← power_eq]; exact inside.2⟩, bytes.drop width)
    else none
  else none

end Element

end

end QuodLibrary.PrimeGroup
