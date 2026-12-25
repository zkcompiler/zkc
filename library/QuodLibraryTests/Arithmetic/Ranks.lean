module

import QuodLibrary.Arithmetic.Format
import QuodLibraryTests.Support.Primes
import QuodLibrary.Transport.Spec
import Demonstrandum.Statement.Assembly
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Unwritten

/-! The coin of a field from the bytes of a slot, at the integers modulo a number of 255 bits and at
those modulo one of 31 bits, each ranked by its residue: the bytes that a slot needs, the coin
that bytes give, and what the registry of an assembly answers where the library ranks the field
and where it does not. -/

namespace QuodLibraryTests.Arithmetic.Ranks

open Demonstrandum Quod.Datum QuodLibrary
open QuodLibraryTests.Primes
open QuodLibrary.Arithmetic (Presented carrier inhabited equal ranks)

/-! ## The bytes that a slot needs -/

-- At 255 bits a slot takes 64 bytes and no fewer, and at 31 bits it takes 8 and no fewer.
example : reduces 64 large = true := by decide +kernel
example : reduces 63 large = false := by decide +kernel
example : reduces 32 large = false := by decide +kernel
example : reduces 8 small = true := by decide +kernel
example : reduces 7 small = false := by decide +kernel
example : reduces 4 small = false := by decide +kernel

/-! ## The field ranked -/

/-- The type of field elements. -/
def field : GroundTy := .primitive key% "field"

example : coinReduces (ranks _ largeField).sizes 64 field = true := by decide +kernel
example : coinReduces (ranks _ largeField).sizes 63 field = false := by decide +kernel
example : coinReduces (ranks _ smallField).sizes 8 field = true := by decide +kernel
example : coinReduces (ranks _ smallField).sizes 7 field = false := by decide +kernel
-- The law of the unit gives the same from the number of elements alone.
example : coinReduces (ranks _ largeField).sizes 64 field = true :=
  (QuodLibrary.Arithmetic.coinReduces_field _ largeField 64).trans (by decide +kernel)
example : rankedCoin (carrier (ZMod large)) (ranks _ largeField) field = some largeField.ranked :=
  QuodLibrary.Arithmetic.rankedCoin_field _ largeField
-- Another primitive type has no coin at any of these widths, and a field that is not ranked none.
example : coinReduces (ranks _ largeField).sizes 64 (.primitive key% "other") = false := by
  decide +kernel
example : coinReduces (Ranks.none (carrier (ZMod large))).sizes 64 field = false := by
  decide +kernel

/-- The residue of the field element that bytes reduce to. -/
def residue {n : Nat} (presented : Presented (ZMod n)) (bytes : List UInt8) : Option Nat :=
  (reducedCoin (carrier (ZMod n)) (ranks _ presented) field bytes).map
    fun value => (presented.ranked.rank value).val

-- Sixty-four bytes of 255 are `2 ^ 512 - 1`, and the coin is that modulo the size; the low byte is
-- the first. Sixty-three bytes give no coin.
example : residue largeField (List.replicate 64 255) = some ((2 ^ 512 - 1) % large) := by
  decide +kernel
example : residue largeField (1 :: List.replicate 63 0) = some 1 := by decide +kernel
example : residue largeField (List.replicate 63 0 ++ [1]) = some (2 ^ 504 % large) := by
  decide +kernel
example : residue largeField (List.replicate 63 255) = none := by decide +kernel
example : residue smallField (List.replicate 8 255) = some ((2 ^ 64 - 1) % small) := by
  decide +kernel

/-! ## The registry of an assembly -/

/-- The declarations of the arithmetic unit and of the line's, at one slot of a width. -/
def vocabulary (width : Nat) : Vocabulary :=
  { Transport.vocabulary width 1 with
    types := Arithmetic.vocabulary.types
    functions := Arithmetic.vocabulary.functions ++ (Transport.vocabulary width 1).functions }

variable (F : Type) [Field F] [DecidableEq F]

/-- The library of the two units at one slot of a width, over a field with ranks. -/
def library (width : Nat) (checked : (vocabulary width).check = .ok ())
    (ranks : Ranks (carrier F)) : Library (vocabulary width) where
  checked := checked
  carrier := carrier F
  inhabited := inhabited F
  units := [Arithmetic.entry F, Transport.entry _ width 1]
  equal := equal F
  formats := DemonstrandumTests.unwritten _
  ranks := ranks
  readers := ReadersAligned.empty rfl
  supplied := rfl

/-- **The registry of an assembly takes the sizes from the ranks of its library**: over the line
at one slot of 64 bytes, it draws a coin of the field where the slot reduces to the number of the
field's values that the library ranks. -/
theorem drawn (checked) (ranks : Ranks (carrier F)) (sampling) :
    (Assembly.mk (library F 64 checked ranks) sampling []).deployments.decodes
      (Transport.lineDeployment [1] 0 64 1) field = coinReduces ranks.sizes 64 field := by
  kernel_rfl

-- So it draws one of the field of 31 bits ranked, and none where the library ranks nothing.
example (checked) (sampling) :
    (Assembly.mk (library (ZMod small) 64 checked (ranks _ smallField)) sampling
      []).deployments.decodes (Transport.lineDeployment [1] 0 64 1) field = true :=
  (drawn _ checked _ sampling).trans (by decide +kernel)
example (checked) (sampling) :
    (Assembly.mk (library (ZMod small) 64 checked (Ranks.none _)) sampling
      []).deployments.decodes (Transport.lineDeployment [1] 0 64 1) field = false :=
  (drawn _ checked _ sampling).trans (by decide +kernel)
-- The vocabulary of the two units is checked, so there is such a library.
example : (vocabulary 64).check = .ok () := by decide +kernel

end QuodLibraryTests.Arithmetic.Ranks
