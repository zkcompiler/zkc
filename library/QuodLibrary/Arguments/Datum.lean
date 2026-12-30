module

/-!
# What the arguments of a use give a unit

A use gives its unit a list of numbers (`Quod.Datum.UnitUse.arguments`), and the unit takes them or
does not. Here is what they give a unit that takes no number (`nothing?`) and one that takes a
number of bytes (`width?`), of a slot or of a digest. What such a unit declares at a use, what it
supplies there and what a prover runs of it are each a function of what the arguments give
(`Option.map`), so the three are there at the same uses.
-/

namespace QuodLibrary.Arguments

@[expose] public section

/-- What the arguments give a unit that takes none. -/
def nothing? : List Nat → Option Unit
  | [] => some ()
  | _ => none

/-- The number of bytes that the arguments give a unit that takes one, and not zero: the values of
no bytes are all the same. -/
def width? : List Nat → Option Nat
  | [width] => if width = 0 then none else some width
  | _ => none

variable {α : Type _} {arguments : List Nat} {given : α}

/-- What a unit that takes no number gives at some arguments, it gives at none. -/
theorem of_nothing {made : Unit → α} (gives : (nothing? arguments).map made = some given) :
    arguments = [] ∧ given = made () := by
  unfold nothing? at gives
  split at gives <;> cases gives
  exact ⟨rfl, rfl⟩

/-- What a unit that takes a number of bytes gives at some arguments, it gives at the number that
they are, which is not zero. -/
theorem of_width {made : Nat → α} (gives : (width? arguments).map made = some given) :
    ∃ width, arguments = [width] ∧ width ≠ 0 ∧ given = made width := by
  unfold width? at gives
  split at gives
  · split at gives <;> cases gives
    exact ⟨_, rfl, ‹_›, rfl⟩
  · cases gives

/-- One number that is not zero gives itself. -/
theorem width?_of_ne_zero {width : Nat} (positive : width ≠ 0) : width? [width] = some width :=
  ite_eq_right positive

end

end QuodLibrary.Arguments
