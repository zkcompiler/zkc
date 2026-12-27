module

public import Quod.Datum.Joined
public import Quod.Datum.Selection
public import Quod.Datum.Unit

/-!
# A digest, as a hash replies it and as it is said

A hash of the library replies `width` bytes, each a natural below 256 (`digest`). Code hashes these
again and keeps them.

**A digest that is said is a value of a primitive type** (`Names.said`), which the unit of the hash
declares and whose format is the bytes of the digest, in order (`QuodLibrary.Digest.supplied`). So a
commitment and the evidence of an occurrence take a byte of a proof for each byte of a digest. A
sequence of bounded naturals takes two for each byte from 128 up.

The unit declares the type, of which no coin is drawn, and two functions, which are total: one packs
the bytes that a hash replied, the other gives the bytes of what was heard (`Names.functions`). The
three have their keys under the key of the use (`Names.within`), so the digests of two uses are of
two types. No key has the width. So the signature of a check, which has the type by its key, does
not tell the bytes of a digest, and what its header declares does.

The code of a commitment is over what its unit declares and over the types and the functions that
the kind mentions (`joined`), in the order of keys that a vocabulary has.
-/

namespace QuodLibrary.Digest

open Quod.Datum

@[expose] public section

/-- No static argument. -/
def noStatics : StaticArgs := ⟨[], []⟩

/-- A digest as a hash replies it: `width` bytes, each a natural below 256. -/
def digest (width : Nat) : Ty := .sequence (.bounded (.literal 256)) (.literal width)

/-- The keys of what a unit declares of its digests: the type of a digest that is said, the function
that packs the bytes of a digest, and the function that gives them again. -/
structure Names where
  type : Key
  pack : Key
  unpack : Key

namespace Names

/-- Three keys under the key of a use. None of them tells the width of the digests, so neither does
a signature with the type. -/
def within (use type pack unpack : Key) : Names :=
  ⟨Key.within use type, Key.within use pack, Key.within use unpack⟩

variable (names : Names) (width : Nat)

/-- The type of a digest that is said. -/
def said : Ty := .primitive names.type

/-- The declaration of that type. No coin is drawn of it. -/
def declared : TypeDecl := ⟨names.type, false⟩

/-- The digest that is said, of its bytes. -/
def packing : FunctionDecl := ⟨names.pack, ⟨0, []⟩, [digest width], names.said, false, false⟩

/-- The bytes of a digest that is said. -/
def unpacking : FunctionDecl := ⟨names.unpack, ⟨0, []⟩, [names.said], digest width, false, false⟩

/-- The two functions. -/
def functions : List FunctionDecl := [names.packing width, names.unpacking width]

end Names

/-- What a unit declares with the types and the functions that a kind mentions, each list in
increasing order of keys. A kind whose items are digests that the same use says mentions the type
that the unit declares: this vocabulary then has one key twice, and code over it does not check.
Digests of another use are items as any other, so two kinds can each have the digests of the other's
use for items. -/
def joined (own : Vocabulary) (types : List TypeDecl) (functions : List FunctionDecl) :
    Vocabulary :=
  { own with
    types := orderBy (·.key.code) (own.types ++ types)
    functions := orderBy (·.key.code) (own.functions ++ functions) }

end

end QuodLibrary.Digest
