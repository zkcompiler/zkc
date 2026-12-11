module

public import Quod.Datum.Scheme
public import Quod.Datum.Digest

/-!
# The manifest of a release

What a release says of itself: the tag of its scheme, the digest of what its prover reaches,
and each goal with what closes it.
-/

namespace Quod.Datum

public section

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
