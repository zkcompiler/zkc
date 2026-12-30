module

public import Quod.Description.Tally

/-!
# The blocks of coins of the public verifiers

A tally of the public verifiers (`blockTally`, by the fold of `Quod.Description.Tally`): in how many
blocks they draw their coins on a path at most, at the naturals of a run. What is heard closes the
block that is open.
-/

namespace Quod.Datum

@[expose] public section

/-- The blocks closed so far, and whether one is open. -/
def blockTally : Tally (Nat × Bool) where
  hear _ | (closed, opened) => some (if opened then closed + 1 else closed, false)
  draw _ | (closed, _) => some (closed, true)
  join | (closed, opened), (closed', opened') => some (max closed closed', opened || opened')

/-- The blocks of a tally: those closed, and the open one. -/
def blocksOf : Nat × Bool → Nat
  | (closed, opened) => if opened then closed + 1 else closed

end

end Quod.Datum
