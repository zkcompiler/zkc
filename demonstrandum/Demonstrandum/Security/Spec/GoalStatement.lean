module

public import Demonstrandum.Security.Spec.World

/-!
# The statement of a goal

One function gives the proposition that a goal claims of a scheme's entry definitions. The
gate compares the type of a goal's theorem with its value; a reader of a release reads this
function and the games it names, and nothing of a proof.

SKELETON: the types are real. HOLE(security.goal): the games and the body.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- What the entry definitions of a scheme mean, and the code items that its goals name. -/
structure EntryMeanings (I : Interpretation) where
  prove : Meaning I
  verify : Meaning I
  /-- The meaning of a code item that a goal names by digest: a relation, a key generator. -/
  item : Digest → Option (Meaning I)

/-- A hypothesis that a theorem may leave open: an entry of the registry. -/
structure RegistryEntry where
  name : String
  statement : Prop

set_option warn.sorry false in
/-- The proposition that `goal` claims of `scheme`, in the world `world`, with error `bound`. -/
def GoalStatement (I : Interpretation) {handled : Operation I → Prop} (world : World I handled)
    (scheme : Scheme) (goal : Goal) (entries : EntryMeanings I) (bound : ENNReal) : Prop :=
  sorry

end

end Demonstrandum
