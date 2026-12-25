module

public import QuodLibrary.Arithmetic.Spec.Presented
public import Mathlib.Data.ZMod.Basic

/-!
# The integers modulo a number, presented

An integer modulo a positive number is ranked at its residue (`residues`), and presented in any
number of bytes that holds the residues (`residuesIn`). Modulo a prime this is the presentation
of a prime field.
-/

namespace QuodLibrary.Arithmetic

open Demonstrandum

@[expose] public section

/-- The integers modulo a positive number, each at its residue. -/
def residues (modulus : Nat) [NeZero modulus] : Ranked (ZMod modulus) where
  size := modulus
  value := ZMod.finEquiv modulus
  rank := (ZMod.finEquiv modulus).symm
  value_rank := (ZMod.finEquiv modulus).apply_symm_apply
  rank_value := (ZMod.finEquiv modulus).symm_apply_apply

/-- The integers modulo a positive number, presented in a number of bytes that holds every
residue. -/
def residuesIn (modulus width : Nat) [NeZero modulus] (fits : modulus ≤ 256 ^ width) :
    Presented (ZMod modulus) where
  ranked := residues modulus
  width := width
  fits := fits

end

end QuodLibrary.Arithmetic
