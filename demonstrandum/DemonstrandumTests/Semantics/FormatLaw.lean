module

import Demonstrandum.Semantics.Format
import DemonstrandumTests.Support.Trits

/-! The laws of the formats at real formats of the primitive types: the formats of trits accept
nothing but what they write, so bytes from which a value of a type that holds trits is read are
its bytes, and a value has one sequence of bytes. -/

namespace DemonstrandumTests.Semantics.FormatLaw

open Demonstrandum Quod.Datum

/-- A type of data with every form of data in it, trits among them. -/
def mixed : GroundTy :=
  .tuple [.bool, .nat, .bounded 5, .bytes, .primitive key% "trit",
    .sequence 2 (fun _ => .primitive key% "word"), .variant [.bool, .primitive key% "trit"]]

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
