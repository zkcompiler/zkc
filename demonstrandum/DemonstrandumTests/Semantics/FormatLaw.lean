module

import Demonstrandum.Semantics.Format
import DemonstrandumTests.Support.Trits

/-! The laws of the formats at real formats of the primitive types: the formats of trits read back
what they write, so a value of a type that holds trits is read from its bytes and two values are not
written alike; and they accept nothing but what they write, so bytes from which a value is read are
its bytes, and a value has one sequence of bytes. The controls are formats that write every trit as
zero, and a type that is no data. -/

namespace DemonstrandumTests.Semantics.FormatLaw

open Demonstrandum Quod.Datum

/-- A type of data with every form of data in it, trits among them. -/
def mixed : GroundTy :=
  .tuple [.bool, .nat, .bounded 5, .bytes, .primitive key% "trit",
    .sequence 2 (fun _ => .primitive key% "word"), .variant [.bool, .primitive key% "trit"]]

/-! ## What is written reads back -/

-- A value is read from its bytes, whatever bytes follow them, and two values are not written alike.
example (value : El (fun _ => Fin 3) mixed) (rest : List UInt8) :
    readValue trits 1 mixed (writeValue trits 1 mixed value ++ rest) = some (value, rest) :=
  readValue_writeValue trits 1 (trits_readsBack 1) mixed rfl value rest
example : Function.Injective (writeValue trits 1 mixed) :=
  writeValue_injective trits 1 (trits_readsBack 1) rfl

/-- Formats that write every trit as the byte of zero, and read as the formats of trits. -/
def flat : Formats (fun _ => Fin 3) :=
  { trits with write := fun profile _ _ => ⟨#[tritByte profile 0]⟩ }

/-- A Boolean and a trit, and the value of the two at a trit. -/
def marked : GroundTy := .tuple [.bool, .primitive key% "trit"]
def holding (trit : Fin 3) : El (fun _ => Fin 3) marked := (true, trit, ())

-- **That the formats read back is needed**: at formats that write every trit as zero, one is read
-- as zero in the tuple that holds it, and it is written as zero is.
example : readValue flat 1 marked (writeValue flat 1 marked (holding 1)) = some (holding 0, []) :=
  rfl
example : ¬ Function.Injective (writeValue flat 1 marked) := fun injective =>
  absurd (congrArg (fun value : Bool × Fin 3 × Unit => value.2.1)
    (@injective (holding 1) (holding 0) rfl)) (by decide)

-- **That the type is data is needed**: a handle is written as no bytes, and is not read.
example : writeValue trits 1 (.handle key% "tree" [] []) ⟨0⟩ = [] ∧
    readValue trits 1 (.handle key% "tree" [] []) [] = none := ⟨rfl, rfl⟩

/-! ## What a read accepts -/

-- Bytes from which a value is read are its bytes, followed by the bytes that are left.
example (bytes : List UInt8) (value : El (fun _ => Fin 3) mixed) (rest : List UInt8)
    (read : readValue trits 1 mixed bytes = some (value, rest)) :
    bytes = writeValue trits 1 mixed value ++ rest :=
  readValue_canonical trits 1 (trits_canonical 1) mixed bytes value rest read

-- Two byte strings from which the same value is read, with the same bytes after it, are the
-- same.
example (first second : List UInt8) (value : El (fun _ => Fin 3) mixed) (rest : List UInt8)
    (readFirst : readValue trits 1 mixed first = some (value, rest))
    (readSecond : readValue trits 1 mixed second = some (value, rest)) : first = second :=
  readValue_injective trits 1 (trits_canonical 1) mixed first second value rest readFirst
    readSecond

end DemonstrandumTests.Semantics.FormatLaw
