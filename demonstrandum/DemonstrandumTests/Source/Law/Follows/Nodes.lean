module

import Demonstrandum.Source.Law.Follows.Nodes

/-!
The premise of `Law.follows_shared_quiet`, that the meaning of an action is a value or an end at
once, holds of every expression.
-/

namespace DemonstrandumTests.Source.Law.Follows.Nodes

open Demonstrandum Demonstrandum.Source Quod.Datum

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-- An expression is a value or an end. -/
example (bench : Bench I) (indices : List Nat) (values : List (Val I.carrier)) (type : Ty)
    (value : Expression) :
    ∃ outcome, actionMeaning bench indices values (.compute type value) = orEnd outcome :=
  ⟨_, rfl⟩

end DemonstrandumTests.Source.Law.Follows.Nodes
