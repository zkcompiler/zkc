module

import Quod.Datum.Size

/-!
# Tests of sizes

A size is one datum however it is written, and it is one datum after a replacement. Each
equality here is decided by the kernel on the data.
-/

namespace QuodTests.Datum.Size

open Quod.Datum

/-- The first natural parameter. -/
abbrev variables : Size := .parameter 0

/-- The second natural parameter. -/
abbrev depth : Size := .parameter 1

/-- The rounds that remain: the innermost public natural. -/
abbrev remaining : Size := .index 0

/-- The rounds done: the next public natural. -/
abbrev done : Size := .index 1

/-- A number. -/
abbrev number (value : Nat) : Size := .literal value

/-! ## One size is one datum -/

example : Size.two (variables.add (number 1)) = (number 2).mul (Size.two variables) := by
  decide +kernel

example : variables.add (number 1) = (number 1).add variables := by decide +kernel

example : variables.mul depth = depth.mul variables := by decide +kernel

example : (Size.two variables).mul (Size.two variables) = Size.two ((number 2).mul variables) := by
  decide +kernel

example :
    (variables.add (number 1)).mul (variables.add (number 1)) =
      ((variables.mul variables).add ((number 2).mul variables)).add (number 1) := by
  decide +kernel

example : Size.two (number 20) = number 1048576 := by decide +kernel

example : (number 0).mul variables = number 0 := by decide +kernel

example : Size.two (variables.add (number 1)) ≠ Size.two variables := by decide +kernel

-- A power of a power is written with the product of the exponents, at any size of them.
example :
    Size.two ((number 257).mul variables) =
      (Size.two ((number 256).mul variables)).mul (Size.two variables) := by
  decide +kernel

/-! ## After a replacement -/

/-- A size with its first natural parameter replaced by two to the second. -/
def atPower (size : Size) : Size :=
  size.replace (fun | 0 => Size.two depth | position => .parameter position) .index 0

example :
    atPower (Size.two (variables.add (number 1))) =
      atPower ((number 2).mul (Size.two variables)) := by
  decide +kernel

example :
    atPower (Size.two (variables.add (number 1))) =
      (number 2).mul (Size.two (Size.two depth)) := by
  decide +kernel

-- A replacement by a number computes.
example :
    (Size.two (variables.mul depth)).replace (fun | 0 => number 257 | p => .parameter p) .index 0 =
      Size.two ((number 257).mul depth) := by
  decide +kernel

example :
    (Size.two (variables.add (number 1))).replace (fun _ => number 19) .index 0 =
      number 1048576 := by
  decide +kernel

-- Under binders of its own, a size keeps their naturals and moves what replaces past them.
example :
    (variables.add remaining).replace (fun _ => remaining) .index 1 = remaining.add done := by
  decide +kernel

/-! ## A round

What a round of a protocol needs of sizes: the size with one more round remaining is the
size of the next round, changed as the round changes it. -/

-- A table of a sumcheck halves: with one more round remaining it is twice as long.
example : Size.two (remaining.add (number 1)) = (number 2).mul (Size.two remaining) := by
  decide +kernel

-- A walk of a path: one more sibling done and one fewer remaining is the same length.
example : (done.add (number 1)).add remaining = done.add (remaining.add (number 1)) := by
  decide +kernel

/-! ## A table and a sum over it -/

/-- The widths of the folds of a proximity test, from the last round to the first. -/
def schedule : List Nat := [3, 0, 2, 1]

/-- The width of the fold at a round. -/
def width (round : Size) : Size := Size.select schedule round

/-- The sum of the widths of the first rounds. -/
def widths (rounds : Size) : Size := Size.sum (width (.index 0)) rounds

-- A sum over one more position is, as data, the sum and the summand there.
example : widths (remaining.add (number 1)) = (widths remaining).add (width remaining) := by
  decide +kernel

-- A codeword of a fold: with one more round remaining it is the next codeword, times two to
-- the width of this fold.
example :
    Size.two (variables.add (widths (remaining.add (number 1)))) =
      (Size.two (width remaining)).mul (Size.two (variables.add (widths remaining))) := by
  decide +kernel

-- A sum over a number of positions is a number; beyond the table an entry is zero.
example : widths (number 4) = number 6 := by decide +kernel
example : widths (number 9) = number 6 := by decide +kernel
example : widths (number 0) = number 0 := by decide +kernel
example : width (number 2) = number 2 := by decide +kernel

-- A table of one round, and no table.
example : Size.sum (Size.select [5] (.index 0)) (number 1) = number 5 := by decide +kernel
example :
    Size.sum (Size.select [] (.index 0)) (remaining.add (number 2)) =
      ((Size.sum (Size.select [] (.index 0)) remaining).add (Size.select [] remaining)).add
        (Size.select [] (remaining.add (number 1))) := by
  decide +kernel

-- A sum whose count is replaced by a number unfolds.
example : (widths variables).replace (fun _ => number 3) .index 0 = number 5 := by
  decide +kernel

/-! ## Values -/

example :
    (Size.two (variables.add (widths (remaining.add (number 1))))).eval [2] [1, 0] =
      2 ^ (2 + 3) := by
  decide +kernel

example : (widths remaining).eval [] [3] = 5 := by decide +kernel

/-! ## A size that is positive by its form -/

example : (Size.two depth).positive = true := by decide +kernel
example : (variables.add (number 1)).positive = true := by decide +kernel
example : variables.positive = false := by decide +kernel
example : (number 0).positive = false := by decide +kernel

/-! ## The normal form -/

example : (Size.two (variables.add (widths (remaining.add (number 1))))).normal = true := by
  decide +kernel

-- Atoms out of order, two numbers that were not added, a number left in an exponent, a
-- term of coefficient zero, and a sum with a number in its count are no sizes.
example : (Size.mk [.mk 1 [.parameter 1, .parameter 0] .zero]).normal = false := by
  decide +kernel
example : (Size.mk [.mk 2 [] .zero, .mk 3 [] .zero]).normal = false := by decide +kernel
example : (Size.mk [.mk 1 [] (number 1)]).normal = false := by decide +kernel
example : (Size.mk [.mk 0 [.parameter 0] .zero]).normal = false := by decide +kernel
example : (Size.atom (.sum (.index 0) (number 2))).normal = false := by decide +kernel
example : (Size.atom (.select [1, 2] (number 1))).normal = false := by decide +kernel

/-! ## The value -/

/-- The value of a size is computed term by term. Where a natural is not known, the units and the
zeros of its data stay. -/
example (rounds : Nat) : variables.eval [rounds] [] = 1 * (rounds * 1) * 2 ^ 0 + 0 := rfl

/-! ## Scope -/

example : (widths variables).wellScoped 1 0 = true := by decide +kernel
example : (widths variables).wellScoped 0 0 = false := by decide +kernel
example : (width remaining).wellScoped 0 0 = false := by decide +kernel
example : (width remaining).wellScoped 0 1 = true := by decide +kernel

end QuodTests.Datum.Size
