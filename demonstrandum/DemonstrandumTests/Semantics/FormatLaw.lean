module

import Demonstrandum.Semantics.Format
import DemonstrandumTests.Trits

/-! The law of the formats at real formats of the primitive types: the formats of trits read
back what they write at every profile, so a value of a type of data that holds trits is read
back from its bytes, followed by any bytes, and two values with the same bytes are the same
value. -/

namespace DemonstrandumTests.Semantics.FormatLaw

open Demonstrandum Quod.Datum

/-- A type of data with every form of data in it, trits among them. -/
def mixed : GroundTy :=
  .tuple [.bool, .nat, .bounded 5, .bytes, .primitive key% "trit",
    .sequence 2 (fun _ => .primitive key% "word"), .variant [.bool, .primitive key% "trit"]]

/-- The static values of a format of the mixed type at profile 1. -/
def mixedStatics : Statics := ⟨[1], [fun _ => mixed]⟩

example : isData mixed = true := rfl

-- What is written is read back, with any bytes after it.
example (value : El (fun _ => Fin 3) mixed) (rest : ByteArray) :
    let written : ByteArray := formatWrite _ trits mixedStatics (value, ())
    formatRead _ trits mixedStatics (written ++ rest, ()) =
      (Sum.inr (Sum.inl (value, rest, ())) :
        Result (fun _ => Fin 3) mixedStatics Core.formatRead.result) :=
  formatRead_formatWrite trits mixedStatics (trits_readsBack 1) rfl value rest

-- Two values with the same bytes are the same value.
example (first second : El (fun _ => Fin 3) mixed)
    (same : formatWrite _ trits mixedStatics (first, ()) =
      formatWrite _ trits mixedStatics (second, ())) : first = second :=
  formatWrite_injective trits mixedStatics (trits_readsBack 1) rfl first second same

/-! ## The writer of a natural is the datum's -/

-- The digits of 300 are what the datum writes after no bytes.
example : (Quod.Datum.Bytes.writeNat .empty 300).data.toList = [172, 2] := by
  rw [Demonstrandum.data_writeNat]
  rfl

end DemonstrandumTests.Semantics.FormatLaw
