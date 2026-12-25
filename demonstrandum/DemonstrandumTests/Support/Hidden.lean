module

import DemonstrandumTests.Support.RestsOn

/-!
A published definition under a body that this module keeps to itself, for the test of what a
digest of a statement covers (`DemonstrandumTests.Statement.Catalogue`). The statements say
something else where the body of `low` is another, and a module that imports this one sees `low` and
not that a statement rests on it. The body is that of a number, of a proposition, or of an instance.
One statement reaches it through a name below that of a library that a digest covers by name, and one
through what two theorems state, and through nothing else.
-/

namespace DemonstrandumTests.Support.Hidden

public section

/-- One more than a number. -/
@[expose] def low (number : Nat) : Nat := number + 1

/-- The same, in a body that no other module sees. -/
def hidden (number : Nat) : Nat := low number

/-- The same, in a body that every module sees. -/
@[expose] def shown (number : Nat) : Nat := hidden number

/-- A proposition about a number, in a body that no other module sees. -/
def Holds (number : Nat) : Prop := number = low 0

/-- A number for each type. -/
class Marked (type : Type) where
  number : Nat

/-- The number of a type, in a body that no other module sees. -/
@[no_expose] instance marked : Marked Nat := ⟨low 0⟩

theorem stated (number : Nat) : hidden number = number + 1 := by rfl
theorem above (number : Nat) : shown number = number + 1 := by rfl
theorem holds : Holds 1 := by rfl
theorem ofInstance : Marked.number Nat = 1 := by rfl

theorem condition : hidden 0 = 1 := by rfl
theorem bounded (_ : hidden 0 = 1) : 0 < 5 := by decide

/-- A number below five, with a proof of it. The two theorems alone say `hidden`. -/
@[expose] def least : Fin 5 := ⟨0, bounded condition⟩

theorem ofTheorems : least = least := by rfl

end

end DemonstrandumTests.Support.Hidden

/-- A definition of this package whose name is below that of a library of the toolchain. -/
@[expose] public def Std.shownHere (number : Nat) : Nat :=
  DemonstrandumTests.Support.Hidden.hidden number

namespace DemonstrandumTests.Support.Hidden

public theorem named (number : Nat) : Std.shownHere number = number + 1 := by rfl

-- In this module every body is seen, and each statement has its digest.
#stated_apart stated above
#stated_apart holds ofInstance
#stated_apart named stated
#stated_apart ofTheorems stated

end DemonstrandumTests.Support.Hidden
