module

public import QuodLibrary.Digest.Spec
public import Demonstrandum.Semantics.Spec.Interpretation
public import Demonstrandum.Statement.Supplied
import QuodLibrary.Digest.Format

/-!
# A digest that is said, as the unit of a hash supplies it

The type at the key that the unit declares has the digests as its values and their bytes as its
format (`supplied`). At carriers that hold it, the function that packs gives the digest of the bytes
that it takes, and the one that unpacks gives the bytes again (`functionsAt`). Both give a value at
every argument, and each undoes the other.
-/

namespace QuodLibrary.Digest

open Quod.Datum Demonstrandum

@[expose] public section

/-- The digests of a width at the key of their type. No coin is drawn of one, so they are not
ranked. -/
def supplied (names : Names) (width : Nat) : SuppliedType :=
  .ofFormat names.type (Digest width) write (read width) (by exact read_write)
    (by exact fun _ _ _ => write_of_read) none

section Meanings

variable {names : Names} {width : Nat} {carrier : Carriers}

/-- The meaning of the function that packs, at carriers that hold the digests. -/
def packingAt (held : Digest width = carrier names.type) :
    FunctionMeaning carrier (names.packing width) :=
  .total fun statics (bytes, ()) =>
    cast held (cast (digest_values carrier width statics.values.naturals
      statics.values.families).symm bytes)

/-- The meaning of the function that unpacks, at carriers that hold the digests. -/
def unpackingAt (held : Digest width = carrier names.type) :
    FunctionMeaning carrier (names.unpacking width) :=
  .total fun statics (said, ()) =>
    cast (digest_values carrier width statics.values.naturals statics.values.families)
      (cast held.symm said)

/-- The meanings of the two. -/
def functionsAt (held : Digest width = carrier names.type) :
    FunctionMeanings carrier (names.functions width) :=
  (packingAt held, unpackingAt held, ())

end Meanings

end

end QuodLibrary.Digest
