module

import Demonstrandum.Bridge.World.Simulates

/-! The law of a package lifted to a program: a theory that counts the operations simulates a
package that keeps only their parity, through the parity of the count; a program run under
the theory and projected is the program run under the package. The control: a projection that
forgets too much is no simulation. -/

namespace DemonstrandumTests.Bridge.World.Simulates

open Demonstrandum OracleSpec OracleComp

/-- One operation with no input and no answer. -/
abbrev Tick := Unit →ₒ Unit

/-- The theory: the count of the operations asked. -/
def counting : QueryImpl Tick (StateT Nat Id) :=
  ⟨fun _ => StateT.mk fun count => pure ((), count + 1)⟩

/-- The package: the parity of the count. -/
def flipping : QueryImpl Tick (StateT Bool Id) := ⟨fun _ => StateT.mk fun odd => pure ((), !odd)⟩

/-- The parity of a count. -/
def parity (count : Nat) : Bool := count % 2 == 1

theorem counted : Simulates flipping counting parity where
  step _ count := by
    change (((), parity (count + 1)) : Unit × Bool) = ((), !parity count)
    simp only [parity, Prod.mk.injEq, true_and]
    rcases Nat.mod_two_eq_zero_or_one count with even | odd
    · simp [Nat.add_mod, even]
    · simp [Nat.add_mod, odd]

/-- Three operations. -/
def thrice : OracleComp Tick Unit := do
  query (spec := Tick) ()
  query (spec := Tick) ()
  query (spec := Tick) ()

-- The lift: the run under the theory from a count, projected, is the run under the package from
-- its parity.
example (count : Nat) :
    Prod.map id parity <$> (simulateQ counting thrice).run count =
      (simulateQ flipping thrice).run (parity count) :=
  counted.run thrice count

example : (simulateQ counting thrice).run 4 = ((), 7) := rfl
example : (simulateQ flipping thrice).run false = ((), true) := rfl

-- The control: the projection to whether the count is zero is no simulation, since one step
-- from one leaves it nonzero where the package of that projection would flip it.
example : ¬ Simulates flipping counting (fun count => count == 0) := fun law => by
  have step := law.step () 1
  change (((), false) : Unit × Bool) = ((), true) at step
  simp at step

end DemonstrandumTests.Bridge.World.Simulates
