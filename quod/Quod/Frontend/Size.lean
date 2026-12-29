module

public import Quod.Datum.Binders
public import Quod.Datum.NatExpr
public import Quod.Frontend.Magnitude
public import Quod.Frontend.Tree

/-!
# Sizes in a text

A size is written with numbers, static naturals, the index of a repetition, `+`, `-`, `*` and
`2 ^`. It is built with the operations of `Quod.Datum.Size` alone, which keep one normal form, so
two sizes are the same where their data is, and the check of the datum decides it.

The datum has no difference of sizes. A difference `a - b` is read where `b` is known to be in `a`:
what the two share is taken away, and an index `i` that is left in what is taken is written with
the rounds after it: in `0..n` the index and the rounds that are left make `n`, so `- i` is
`left - n`. Where nothing is left to be taken, the difference is a size. Where something is, it is
refused: `n - 1` is no size, since `n` may be zero, and a declaration that needs it has the
parameter `m` and writes `m + 1` for `n`. So each difference in a text is a natural by itself,
whatever stands beside it, and `n - 1 + 1` is refused as `n - 1` is. The pair of `a` and `b` is
kept until the whole expression is read, so that both cancel with what stands beside them.
-/

namespace Quod.Frontend

open Quod.Datum

@[expose] public section

/-- A static natural in scope: a static parameter, or the index of a repetition. -/
structure Natural where
  name : Key
  size : Size
  /-- The same natural where a value is computed from it. -/
  value : NatExpr

/-- What is known of the index of a repetition: with what is left it makes the bound. -/
structure Round where
  index : Atom
  left : Size
  bound : Size

/-- The static naturals in scope, and the repetitions around, the innermost first. -/
structure Scope where
  naturals : List Natural
  rounds : List Round := []
  /-- The names in use that are of no static natural. -/
  taken : List Key := []

/-- The static naturals of these names, in order. -/
def Scope.of (names : List Name) : Scope :=
  { naturals := names.zipIdx.map fun (name, place) =>
      ⟨name.key, .parameter place, .parameter place⟩ }

/-- The static natural of a name. -/
def Scope.find? (scope : Scope) (key : Key) : Option Natural :=
  scope.naturals.find? (·.name = key)

/-- Whether a name stands for something. -/
def Scope.uses (scope : Scope) (key : Key) : Bool :=
  (scope.find? key).isSome || scope.taken.contains key

/-- A static natural, under two more public naturals. -/
def Natural.lifted (natural : Natural) : Natural where
  name := natural.name
  size := natural.size.lift 2 0
  value := match natural.value with
    | .index depth => .index (depth + 2)
    | other => other

/-- What is known of a repetition, under two more public naturals. -/
def Round.lifted (round : Round) : Round where
  index := match round.index with
    | .index depth => .index (depth + 2)
    | other => other
  left := round.left.lift 2 0
  bound := round.bound.lift 2 0

/-- The scope inside a repetition over `0..bound`. The two innermost public naturals are the
index and what is left: at an item or in a round (`inside`) one more than the rounds after it,
and between two rounds the rounds that are left. -/
def Scope.under (scope : Scope) (index : Key) (bound : Size) (inside : Bool) : Scope where
  naturals := ⟨index, .index 0, .index 0⟩ :: scope.naturals.map Natural.lifted
  rounds :=
    ⟨.index 0, if inside then (Size.index 1).add (.literal 1) else .index 1, bound.lift 2 0⟩ ::
      scope.rounds.map Round.lifted
  taken := scope.taken

/-! ## Differences -/

/-- One term taken from terms as far as its multiple there goes: what is left of the term, and
the terms after it. -/
def takeTerm (term : Term) : List Term → Option Term × List Term
  | [] => (some term, [])
  | other :: rest =>
    if other.sameBody term then
      let there := other.coefficient
      let taken := term.coefficient
      (if there < taken then some (.mk (taken - there) term.atoms term.exponent) else none,
        if taken < there then .mk (there - taken) other.atoms other.exponent :: rest else rest)
    else
      let (left, others) := takeTerm term rest
      (left, other :: others)

/-- `plus - minus`, each without what the two share. -/
def cancel : (plus minus : List Term) → List Term × Size
  | plus, [] => (plus, .zero)
  | plus, term :: rest =>
    let (left, plus) := takeTerm term plus
    let (plus, minus) := cancel plus rest
    (plus, match left with
      | some term => (Size.mk [term]).add minus
      | none => minus)

/-- `plus - minus` with each multiple of the index in `minus` written with the rounds after it:
`- i` is `left - bound`. The first list is of the terms of `minus`. -/
def Round.replace (round : Round) : List Term → (plus : Size) → Size × Size
  | [], plus => (plus, .zero)
  | term :: rest, plus =>
    let (plus, minus) := round.replace rest plus
    if term.atoms.contains round.index then
      let factor := Size.mk [.mk term.coefficient (term.atoms.erase round.index) term.exponent]
      (plus.add (factor.mul round.left), minus.add (factor.mul round.bound))
    else (plus, minus.add (.mk [term]))

/-- The size that `plus - minus` is, where that is known. -/
def settle : List Round → (plus minus : Size) → Option Size
  | rounds, plus, minus =>
    let (plus, minus) := cancel plus.terms minus.terms
    if minus.terms.isEmpty then some (.mk plus)
    else match rounds with
      | [] => none
      | round :: rest =>
        let (plus, minus) := round.replace minus.terms (.mk plus)
        settle rest plus minus
termination_by structural rounds => rounds

/-- The product of two differences. It is multiplied out, so that it cancels with what stands
beside it, unless only the factors are known to be sizes and the whole is not. -/
def product (scope : Scope) (first second : Size × Size) : Size × Size :=
  let plus := (first.1.mul second.1).add (first.2.mul second.2)
  let minus := (first.1.mul second.2).add (first.2.mul second.1)
  match settle scope.rounds plus minus, settle scope.rounds first.1 first.2,
      settle scope.rounds second.1 second.2 with
  | none, some first, some second => (first.mul second, .zero)
  | _, _, _ => (plus, minus)

/-- An expression as a size and what is taken from it, so that it cancels with what stands beside
it. Each difference in it is known to be a natural. -/
def difference (scope : Scope) : Exp → Except Refusal (Size × Size)
  | .number position value => do return (← takenSize position (.literal value), .zero)
  | .use name [] none =>
    match scope.find? name.key with
    | some natural => .ok (natural.size, .zero)
    | none => refuse name.position (.unknown .natural)
  | .group _ inner => difference scope inner
  | .binary operator place left right => do
    let (a, b) ← difference scope left
    let (c, d) ← difference scope right
    let made ← match operator with
      | .plus => pure (a.add c, b.add d)
      | .minus => do
        -- What is taken away is there: the difference is a natural by itself.
        if (settle scope.rounds (a.add d) (b.add c)).isNone then refuse left.position .difference
        pure (a.add d, b.add c)
      | .times => pure (product scope (a, b) (c, d))
      | .power => do
        let some base := settle scope.rounds a b | refuse left.position .difference
        let some exponent := settle scope.rounds c d | refuse right.position .difference
        if base ≠ .literal 2 then refuse left.position .base
        pure (← powerOf right.position exponent, .zero)
      | _ => refuse place .size
    return (← takenSize place made.1, ← takenSize place made.2)
  | other => refuse other.position .size

/-- **The size that an expression is**, in a scope. -/
def sizeOf (scope : Scope) (expression : Exp) : Except Refusal Size := do
  let (plus, minus) ← difference scope expression
  match settle scope.rounds plus minus with
  | some size => takenSize expression.position size
  | none => refuse expression.position .difference

/-- The sizes that expressions are. -/
def sizesOf (scope : Scope) : List Exp → Except Refusal (List Size)
  | [] => .ok []
  | first :: rest => do return (← sizeOf scope first) :: (← sizesOf scope rest)

end

end Quod.Frontend
