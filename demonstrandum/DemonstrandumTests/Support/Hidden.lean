module

import DemonstrandumTests.Support.RestsOn

/-!
A published definition under a body that this module keeps to itself, for the test of what a
digest of a statement covers (`DemonstrandumTests.Statement.Catalogue`). The two statements say
something else where the body of `low` is another, and a module that imports this one sees `low` and
not that a statement rests on it.
-/

namespace DemonstrandumTests.Support.Hidden

public section

/-- One more than a number. -/
@[expose] def low (number : Nat) : Nat := number + 1

/-- The same, in a body that no other module sees. -/
def hidden (number : Nat) : Nat := low number

/-- The same, in a body that every module sees. -/
@[expose] def shown (number : Nat) : Nat := hidden number

theorem stated (number : Nat) : hidden number = number + 1 := by rfl
theorem above (number : Nat) : shown number = number + 1 := by rfl

end

-- In this module every body is seen, and each statement has its digest.
#stated_apart stated above

end DemonstrandumTests.Support.Hidden
