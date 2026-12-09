module

public import Quod.Datum.Link

/-!
# Schemes, goals, manifests

A scheme is two linked entry definitions, `prove` and `verify`, at static arguments, with the
goals it claims. A goal is data; one function of the formal side gives its statement. Both
hold code by digest where they have bytes, and in hand where a statement speaks of them: one
shape, with the way code is held as its parameter.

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

/-- A goal. `Code` is how the goal holds code: by digest, in a manifest and in bytes; in hand
(`Resolved`), in the statement that the formal side gives of it. -/
structure Goal (Code : Type) where
  property : Property
  /-- The relation: a definition from a claim, the payloads its handles name and a witness to a
  Boolean; code for statements only. -/
  relation : Code
  /-- For a property with a constructed algorithm: its code part, and the key of the theory's
  general construction. -/
  construction : Option (Code × Key)
  /-- For unforgeability: the definition that generates the keys. -/
  keys : Option Code
  /-- For a claim under computational assumptions: for each, the code part of the reduction
  and the key of the problem that it solves. A reduction is code, as an extractor is. -/
  reductions : List (Code × Key) := []

/-- A scheme. -/
structure Scheme (Code : Type) where
  verify : Code
  prove : Code
  /-- The scheme's naturals: the static arguments of both entry definitions. -/
  naturals : List Nat
  goals : List (Goal Code)

set_option warn.sorry false in
/-- The tag: the digest of what `verify` reaches and of the scheme's static arguments. -/
def Scheme.tag (store : Store) (scheme : Scheme Digest) : Digest := sorry

/-- A goal of a release with what closes it, by name: the declaration that states it, the
theorem of that statement, and the registry entries that the theorem leaves open. -/
structure ClosedGoal where
  goal : Goal Digest
  claim : String
  proof : String
  hypotheses : List String

/-- What a release says of itself. -/
structure Manifest where
  tag : Digest
  /-- The digest of what `prove` reaches. -/
  prover : Digest
  goals : List ClosedGoal

end

end Quod.Datum
