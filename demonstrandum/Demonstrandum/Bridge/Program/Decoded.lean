module

public import Demonstrandum.Bridge.Program.Reading
import Demonstrandum.Semantics.Checked.Reads

/-!
# What a value reads as

Reading a value at a type loses nothing: a value in the universal form that reads at a type is the
universal form of what is read. The proof is the one that checked code has of its values
(`Demonstrandum.encode_of_decode`), which the layers above the bridges reach here.
-/

namespace Demonstrandum

open Quod.Datum

public section

/-- **A value that reads at a type is the universal form of what is read.** -/
theorem encode_of_read {carrier : Carriers} {type : GroundTy} {value : Val carrier}
    {typed : El carrier type} (read : decode carrier type value = some typed) :
    value = encode carrier type typed :=
  (encode_of_decode carrier type value typed read).symm

end

end Demonstrandum
