module

import QuodLibrary.Arithmetic.Format
import QuodLibraryTests.Support.Primes
import Demonstrandum.Semantics.Format
import DemonstrandumTests.Support.KernelRfl

/-! The format of a field element at a prime of 255 bits, in 32 bytes, and at one of 31 bits, in 4:
the bytes of an element, the bytes that are refused, the two laws applied, and the core functions
of the formats at an interpretation of the unit. A reader that reduces what it reads in place of
refusing it is the control: it reads back what is written and accepts a second sequence of bytes
for one element. -/

namespace QuodLibraryTests.Arithmetic.Format

open Demonstrandum Quod.Datum QuodLibrary.Arithmetic QuodLibraryTests.Primes

/-! ## The bytes of an element -/

example : largeField.write 1 = 1 :: List.replicate 31 0 := by decide +kernel
example : largeField.write (-1) = 236 :: (List.replicate 30 255 ++ [127]) := by decide +kernel
-- The low byte is first: 258 is the bytes 2 and 1.
example : smallField.write 258 = [2, 1, 0, 0] := by decide +kernel
example : smallField.write (-1) = [254, 255, 255, 127] := by decide +kernel
-- An element has a number of bytes that holds every rank, and 31 bytes do not hold 255 bits.
example : ¬ large ≤ 256 ^ 31 := by decide +kernel

/-! ## What reads and what is refused -/

/-- The rank of the element read and the bytes after it. -/
def reads {n : Nat} (presented : Presented (ZMod n)) (bytes : List UInt8) :
    Option (Nat × List UInt8) :=
  (presented.read bytes).map fun (value, rest) => ((presented.ranked.rank value).val, rest)

-- The last rank reads, and the number of elements does not: neither that natural, whose residue is
-- zero, nor the next, nor the largest natural in the bytes.
example : reads largeField (236 :: (List.replicate 30 255 ++ [127])) = some (large - 1, []) := by
  decide +kernel
example : reads largeField (237 :: (List.replicate 30 255 ++ [127])) = none := by decide +kernel
example : reads largeField (238 :: (List.replicate 30 255 ++ [127])) = none := by decide +kernel
example : reads largeField (List.replicate 32 255) = none := by decide +kernel
example : reads smallField [254, 255, 255, 127] = some (small - 1, []) := by decide +kernel
example : reads smallField [255, 255, 255, 127] = none := by decide +kernel
-- Fewer bytes than those of an element are refused, and bytes past them are left.
example : reads largeField (List.replicate 31 0) = none := by decide +kernel
example : reads smallField [2, 1, 0, 0, 9, 8] = some (258, [9, 8]) := by decide +kernel

/-! ## The two laws -/

example (profile : Nat) : (formats _ largeField).readsBack profile := formats_readsBack _ _ profile
example (profile : Nat) : (formats _ largeField).canonical profile := formats_canonical _ _ profile

/-- The formats that write as the field's and read a natural at or above the number of elements as
its residue. -/
def reducing : Formats (fun _ => ZMod small) where
  write _ _ value := ⟨(smallField.write value).toArray⟩
  read _ _ bytes :=
    if smallField.width ≤ bytes.size then
      some ((bytesNatural (bytes.data.toList.take 4) : ZMod small),
        ⟨(bytes.data.toList.drop 4).toArray⟩)
    else none

-- **The refusal is needed**: that reader gives zero at the bytes of the number of elements, which
-- are not the bytes of zero, so an element has two sequences of bytes there.
example : ¬ reducing.canonical 0 := fun canonical =>
  absurd (canonical key% "field" ⟨#[255, 255, 255, 127]⟩ 0 .empty (by decide +kernel))
    (by decide +kernel)

/-! ## The core functions of the formats -/

/-- The interpretation of the unit at the integers modulo the prime of 31 bits. -/
def interpretation : Interpretation vocabulary where
  checked := rfl
  carrier := carrier (ZMod small)
  inhabited := inhabited (ZMod small)
  functions := ((entry (ZMod small)).functions)
  equal := equal (ZMod small)
  formats := formats _ smallField
  ranks := ranks _ smallField
  readers := ReadersAligned.empty rfl

/-- A write of a value of a type through the core function, at a profile. -/
def write (profile : Nat) (type : GroundTy) (value : Val interpretation.carrier) :
    Except Ending (Val interpretation.carrier) :=
  interpretation.apply Core.formatWrite.key ⟨[profile], [fun _ => type]⟩ [value]

/-- A read of a value of a type through the core function, at a profile. -/
def read (profile : Nat) (type : GroundTy) (bytes : Array UInt8) :
    Except Ending (Val interpretation.carrier) :=
  interpretation.apply Core.formatRead.key ⟨[profile], [fun _ => type]⟩ [.bytes ⟨bytes⟩]

/-- A field element as a value of code. -/
def element (value : ZMod small) : Val interpretation.carrier := .primitive key% "field" value

/-- A pair of field elements. -/
def pair : GroundTy := .tuple [.primitive key% "field", .primitive key% "field"]

-- Two elements are their bytes in order, with nothing between them, at every profile.
example : write 0 pair (.tuple [element 258, element 1]) =
    .ok (.bytes ⟨#[2, 1, 0, 0, 1, 0, 0, 0]⟩) := by kernel_rfl
example : write 7 pair (.tuple [element 258, element 1]) =
    .ok (.bytes ⟨#[2, 1, 0, 0, 1, 0, 0, 0]⟩) := by kernel_rfl
example : read 0 pair #[2, 1, 0, 0, 1, 0, 0, 0, 9] =
    .ok (.inject 1 (.tuple [.tuple [element 258, element 1], .bytes ⟨#[9]⟩])) := by kernel_rfl
-- Refused where the second of the two is the number of elements, and where a byte is missing.
example : read 0 pair #[2, 1, 0, 0, 255, 255, 255, 127] = .ok (.inject 0 (.tuple [])) := by
  kernel_rfl
example : read 0 pair #[2, 1, 0, 0, 1, 0, 0] = .ok (.inject 0 (.tuple [])) := by kernel_rfl

end QuodLibraryTests.Arithmetic.Format
