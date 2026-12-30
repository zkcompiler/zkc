module

public import Mathlib.Data.NNRat.Defs
public import QuodSchemes.Record.OverLine.Choices

/-!
# Whether the error of a goal covers a record over the line

What a program decides at given sizes of the error that a goal states (`covers`): the error is a
line in the number of queries (`lineOf`), and its two rationals are compared with the chance at one
block of coins. Definitions alone, so a published statement can name `covers`.
-/

namespace QuodSchemes.OverLine

open Demonstrandum Quod.Datum QuodLibrary.Transport
open scoped NNRat

@[expose] public section

/-- **The error of a goal at sizes, as a line in the queries of one class**: what each query adds,
and what is there for none. There is no such line where the error reads another class or an
advantage, or has a product of two numbers of queries or a root. -/
def lineOf (sizes : List Nat) (counted : Key) : Error → Option (ℚ≥0 × ℚ≥0)
  | .ratio top bottom =>
    (ratioTerms sizes top bottom).map fun terms => (0, (terms.1 : ℚ≥0) / (terms.2 : ℚ≥0))
  | .count queries => if queries = counted then some (1, 0) else none
  | .add left right =>
    (lineOf sizes counted left).bind fun first =>
      (lineOf sizes counted right).map fun second => (first.1 + second.1, first.2 + second.2)
  | .mul left right =>
    (lineOf sizes counted left).bind fun first =>
      (lineOf sizes counted right).bind fun second =>
        if first.1 = 0 then some (first.2 * second.1, first.2 * second.2)
        else if second.1 = 0 then some (first.1 * second.2, first.2 * second.2)
        else none
  | .advantage _ | .squareRoot _ => none

/-- The bias of a slot, as a rational. -/
def slotBias (width : Nat) : ℚ≥0 := ((16 ^ width + 1 : Nat) : ℚ≥0) / ((16 ^ width : Nat) : ℚ≥0)

/-- **Whether the error of a goal covers a record's protocol** at sizes, where each block of coins
is passed with at most a chance: the error is a line in the queries of the hash; each query, and
each block of the protocol, has the chance over the bias of the slots of a block; and for no query
the error is below one. -/
def covers (text : Scheme) (sizes : List Nat) (largest : ℚ≥0) (error : Error) : Bool :=
  match lineOf sizes (queriesOf text.choices) error with
  | none => false
  | some (each, rest) =>
    let block := slotBias (slotOf text.choices) ^ text.capacity sizes * largest
    decide (block ≤ each) && decide ((blocks text sizes : ℚ≥0) * block ≤ rest) && decide (rest < 1)

end

end QuodSchemes.OverLine
