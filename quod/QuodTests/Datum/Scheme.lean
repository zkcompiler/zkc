module

import Quod.Datum.Scheme

/-!
# Tests of goals

A goal names its property by key, and the statement of a goal is a function of that key. So
a module that imports the datum finds which property a key is by evaluation, as this one
does.
-/

namespace QuodTests.Datum.Scheme

open Quod.Datum

-- Each property is the key of its name.
example : Property.completeness = key% "completeness" := rfl
example : Property.soundness = key% "soundness" := rfl
example : Property.knowledge = key% "knowledge" := rfl
example : Property.honestVerifierZeroKnowledge = key% "honestVerifierZeroKnowledge" := rfl
example : Property.zeroKnowledge = key% "zeroKnowledge" := rfl
example : Property.unforgeability = key% "unforgeability" := rfl
example : Property.strongUnforgeability = key% "strongUnforgeability" := rfl

-- Two properties are told apart by the kernel.
example : Property.soundness ≠ Property.knowledge := by decide
example : Property.unforgeability ≠ Property.strongUnforgeability := by decide

/-- A choice by the property of a goal, as the statement of a goal makes it. -/
def needsConstruction (goal : Goal Unit) : Bool :=
  goal.property = Property.knowledge || goal.property = Property.zeroKnowledge

example : needsConstruction ⟨Property.knowledge, (), none, [], .ratio (.literal 0) (.literal 1)⟩ =
    true := by decide
example : needsConstruction ⟨Property.soundness, (), none, [], .ratio (.literal 0) (.literal 1)⟩ =
    false := by decide

end QuodTests.Datum.Scheme
