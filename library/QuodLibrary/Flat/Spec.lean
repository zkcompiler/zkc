module

public import QuodLibrary.Digest.Spec.Supplied
public import QuodLibrary.Flat.Datum
public import Demonstrandum.Statement.Ownership
public import Demonstrandum.Statement.Ideal.RandomOracle

/-!
# The unit of the flat hash at a use, and its hash as a random function

The unit of the flat hash at the key of a use (`entry`) declares under that key the hash and the
type of a digest that is said with its two functions, whose meanings are those of
`QuodLibrary.Digest.functionsAt`. Two uses of the flat hash are two units, each named by the key of
its use.

The hash is asked at the bytes of a whole payload and answers a digest. It is a port of the
operation (`port`), whose name (`payloadPort`) names the unit that owns the hash at the use.
`oracle` is the random function installed under an instance name and a charge. There is no domain
tag or concrete hash function in this model.
-/

@[expose] public section

namespace QuodLibrary.Flat

open Quod.Datum Demonstrandum
open QuodLibrary.Digest (digest_values functionsAt)

/-! ## The unit at a use -/

/-- The record of the unit at the key of a use, over carriers that hold the digests at the key of
the type of one that is said. -/
def entry (carrier : Carriers) (use : Key) (width : Nat)
    (held : Digest width = carrier (names use).type) : UnitSpec carrier where
  declarations := declarations use width
  functions := functionsAt held

/-! ## The hash as a random function -/

/-- The port of the hash of a payload at the key of a use, owned by `owner`: the operation, asked
at the bytes. -/
def payloadPort (owner : UnitName) (use : Key) (width : Nat) : PortName :=
  ⟨owner, (payloadHash use width).key, key% "flat.payload.bytes"⟩

variable {v : Vocabulary} (I : Interpretation v) {use : Key} {width : Nat}
  (found : v.operationInScope? (payloadHash use width).key = some (payloadHash use width))

/-- **The port of the flat hash**: the hash of a payload, asked at its bytes. -/
def port : Ideal.Port I [(payloadHash use width).key] (List UInt8) (Digest width) where
  project op := by
    obtain ⟨⟨d, ns, ts, admitted, args⟩, inside⟩ := op
    have same := declaration_of_key (payloadHash use width) d ns ts admitted found inside
    subst d
    exact ⟨(show ByteArray × Unit from args).1.data.toList, digest_values I.carrier width ns _⟩

/-- The random function of the flat hash at a use, installed under an instance name and a charge:
the class of its queries. -/
def oracle (instanceName charge : Key) : Ideal.Recipe I :=
  .oracle instanceName charge [payloadPort (declarations use width).name use width] (port I found)

end QuodLibrary.Flat

end
