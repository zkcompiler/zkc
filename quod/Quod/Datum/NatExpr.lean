module

/-!
# Naturals that code computes

A natural that code computes from the natural parameters of its definition and the public
naturals in scope: the value of an expression of code, and a bound of a claim. It is not a
size: a size is written in the smaller language of `Quod.Datum.Size`, in which two sizes are
compared as data. Here there are subtraction, division, any power and the number of bits of a
natural, and nothing is compared.

It has two evaluations. The strict one, `NatExpr.eval?`, has a value only where no position
is out of range, no subtraction goes below zero and no divisor is zero; code and claims are
evaluated so. The total one gives zero at a position out of range, stops a subtraction at
zero and gives zero for a division by zero; where the strict one has a value it is that
value, and a law is stated through it.
-/

namespace Quod.Datum

@[expose] public section

/-- The number of bits of a natural: zero at zero. -/
def bitLength (value : Nat) : Nat :=
  if value = 0 then 0 else value.log2 + 1

/-- A natural that code computes from its static parameters. -/
inductive NatExpr where
  | literal (value : Nat)
  /-- A natural parameter of the definition, by its position among them. -/
  | parameter (position : Nat)
  /-- A public natural in scope, the innermost first. -/
  | index (depth : Nat)
  | add (left right : NatExpr)
  /-- Subtraction that stops at zero. -/
  | sub (left right : NatExpr)
  | mul (left right : NatExpr)
  /-- Division; zero when the divisor is zero. -/
  | div (left right : NatExpr)
  | pow (base exponent : NatExpr)
  /-- The number of bits of a natural (`Quod.Datum.bitLength`): zero at zero. -/
  | bitLength (value : NatExpr)
  deriving DecidableEq

/-- The value of a static expression at the natural parameters `naturals` and the public
naturals `indices`. -/
def NatExpr.eval (naturals indices : List Nat) : NatExpr → Nat
  | .literal value => value
  | .parameter position => naturals.getD position 0
  | .index depth => indices.getD depth 0
  | .add left right => left.eval naturals indices + right.eval naturals indices
  | .sub left right => left.eval naturals indices - right.eval naturals indices
  | .mul left right => left.eval naturals indices * right.eval naturals indices
  | .div left right => left.eval naturals indices / right.eval naturals indices
  | .pow base exponent => base.eval naturals indices ^ exponent.eval naturals indices
  | .bitLength value => Quod.Datum.bitLength (value.eval naturals indices)

/-- The value of a static expression where it has one: a position out of range, a subtraction
below zero and a division by zero have none. Where it has one, it is the value that `eval`
gives. A bound of a claim is evaluated so: a term that total evaluation would make zero could
make the claim say more, or nothing. -/
def NatExpr.eval? (naturals indices : List Nat) : NatExpr → Option Nat
  | .literal value => some value
  | .parameter position => naturals[position]?
  | .index depth => indices[depth]?
  | .add left right =>
    (left.eval? naturals indices).bind fun first =>
      (right.eval? naturals indices).map fun second => first + second
  | .sub left right =>
    (left.eval? naturals indices).bind fun first =>
      (right.eval? naturals indices).bind fun second =>
        if second ≤ first then some (first - second) else none
  | .mul left right =>
    (left.eval? naturals indices).bind fun first =>
      (right.eval? naturals indices).map fun second => first * second
  | .div left right =>
    (left.eval? naturals indices).bind fun first =>
      (right.eval? naturals indices).bind fun second =>
        if second = 0 then none else some (first / second)
  | .pow base exponent =>
    (base.eval? naturals indices).bind fun first =>
      (exponent.eval? naturals indices).map fun second => first ^ second
  | .bitLength value => (value.eval? naturals indices).map Quod.Datum.bitLength

/-- Whether every position in the expression is in range: among `naturals` natural parameters
and `indices` public naturals. -/
def NatExpr.wellScoped (naturals indices : Nat) : NatExpr → Bool
  | .literal _ => true
  | .parameter position => position < naturals
  | .index depth => depth < indices
  | .add left right | .sub left right | .mul left right | .div left right | .pow left right =>
    left.wellScoped naturals indices && right.wellScoped naturals indices
  | .bitLength value => value.wellScoped naturals indices

end

end Quod.Datum
