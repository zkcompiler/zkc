module

public import Quod.Datum.Link

/-!
# Schemes, goals, manifests

A scheme is two linked entry definitions, `prove` and `verify`, at static arguments, with the
goals it claims. A goal is data; one function of the formal side gives its statement.

SKELETON: the data is real. Owed: canonical bytes (HOLE(datum.scheme.bytes)); the tag
(HOLE(datum.scheme.tag)); the fields of a bound.
-/

namespace Quod.Datum

public section

/-- A property that a goal claims. -/
inductive Property where
  | completeness
  | soundness
  | knowledge
  | honestVerifierZeroKnowledge
  | zeroKnowledge
  | unforgeability

/-- A goal. -/
structure Goal where
  property : Property
  /-- The relation: a definition from a claim, the payloads its handles name and a witness to a
  Boolean; code for statements only. -/
  relation : Digest
  /-- For a property with a constructed algorithm: its code part, and the key of the theory's
  general construction. -/
  construction : Option (Digest × Key)
  /-- For unforgeability: the definition that generates the keys. -/
  keys : Option Digest

/-- A scheme. -/
structure Scheme where
  verify : Digest
  prove : Digest
  /-- The scheme's naturals: the static arguments of both entry definitions. -/
  naturals : List Nat
  goals : List Goal

set_option warn.sorry false in
/-- The tag: the digest of what `verify` reaches and of the scheme's static arguments. -/
def Scheme.tag (store : Store) (scheme : Scheme) : Digest := sorry

/-- A goal of a release with what closes it, by name: the declaration that states it, the
theorem of that statement, and the registry entries that the theorem leaves open. -/
structure Closed where
  goal : Goal
  claim : String
  proof : String
  hypotheses : List String

/-- What a release says of itself. -/
structure Manifest where
  tag : Digest
  /-- The digest of what `prove` reaches. -/
  prover : Digest
  goals : List Closed

end

end Quod.Datum
