module

public import Quod.Datum.Scheme
public import Quod.Store.Link

/-!
# The tag of a scheme

A scheme names its entries by digest, and its tag is the digest of what the verifier's entry
reaches in a store, with the scheme's naturals. It is apart from the scheme's record: a scheme
in hand, which is what a statement reads, needs no store and no digest.
-/

namespace Quod.Datum

public section

/-- The tag: the digest of what `verify` reaches and of the scheme's naturals. Both entry
definitions take it as their first parameter, as bytes; it is not among the scheme's
naturals, which it digests. A verifier's key is not in the tag: the transcript line absorbs
it. None where the store lacks an item that `verify` reaches: a scheme with an item missing
has no tag.

What is digested, in the domain of a scheme's tag, is the digests that are reached, in the
order of the walk, and then the naturals, each list with its length. -/
def Scheme.tag (store : Store) (scheme : Scheme Digest) : Option Digest :=
  (store.reach scheme.verify).map fun reached =>
    .of "scheme.tag" (Bytes.encode
      (fun out => Bytes.writeList Bytes.writeNat (Bytes.writeList Digest.write out reached))
      scheme.naturals)

end

end Quod.Datum
