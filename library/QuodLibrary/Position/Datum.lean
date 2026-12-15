module

public import Quod.Datum.Selection

/-!
# The sum of positions below a bound

A unit for the arithmetic of positions: of two positions below a bound, the remainder of their
sum at the bound (`add`). A position below a bound is a value of a bounded type, the type at
which the core reads an item of a sequence (`sequence.item`), so a position computed by the unit
is read as one drawn. Of positions drawn independently, the sum is uniform below the bound as
soon as one of them is, whatever the others are.

The function is the unit's own and not the tree's: positions below a bound index any sequence,
and none of its meaning reads a tree. Its one static natural is the bound. It has no domain
condition: its result has the type of its arguments, so either argument gives a value of it and
no run of it needs to stop.
-/

namespace QuodLibrary.Position

open Quod.Datum

@[expose] public section

/-- The sum of two positions below a bound: the remainder of their sum at the bound. Its one
natural is the bound. -/
def add : FunctionDecl :=
  ⟨key% "position.add", ⟨1, []⟩, [.bounded (.parameter 0), .bounded (.parameter 0)],
    .bounded (.parameter 0), false, false⟩

/-- The declarations of the unit: the one function. -/
def vocabulary : Vocabulary :=
  ⟨[], [add], [], []⟩

def declarations : UnitData :=
  ⟨⟨key% "position", 1⟩, vocabulary, vocabulary⟩

end

end QuodLibrary.Position
