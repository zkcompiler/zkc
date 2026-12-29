module

public import Quod.Datum.Vocabulary
public import Quod.Frontend.Refusal

/-!
# How large a size of a text may be

A few characters of a text can ask for a number of any length. `2 ^ 10000000000` does, at which
Lean ends the run: a power of two whose exponent is a number is a number, and the datum computes it
(`Size.two`). So do a product of such powers, and a type with `2 ^ (n * n * n)` in it that is used
at a number of seven digits.

The reader takes no size that is above `2 ^ mostExponent` where each natural in it counts as one,
and so does each factor that is zero. No number in such a size is above that, and no exponent is
above `mostExponent`, since no factor hides what stands beside it. That stays so where one natural
is put for another, or zero for one, which the reader does without asking. The naturals are those of
the datum: at an item of a sequence and in a round of a loop these are the numbers of those before
it and of those after it. So under `for i in 0..n` the size `i` counts as one, and `n - i` as two.

It asks where a text writes a number or an operator (`takenSize`, `powerOf`), where a declaration is
used at static arguments (`typeOfUse`), where an item of a sequence is read (`typeOfItem`), and
where a loop carries a value (`loopFits`). A power and a replacement are asked before they are
computed: `sizeWithin` takes the steps of `Size.subst` at the numbers that the sizes count as, and
ends at the first that is too large. A sum and a product that a text writes are asked after they are
computed, of two sizes that were asked. In a difference what is added and what is taken away are
asked each by itself, so `2 ^ 65536 - 1 + 1` is refused at its `+`.

**What this does not bound.** One is the number of the terms of a size, and of their factors. A
product of ten sums of two naturals has 1,024 terms, and where `n * n` stands for `n` time after
time, each time doubles the factors. Such a text is not refused, and it takes long to read. The
other is what a size is at given naturals, since the reader evaluates no type. It takes a sequence
whose item at some other position is above the bound, and it takes a use of a definition whose body
has a size that is above it there.
-/

namespace Quod.Frontend

open Quod.Datum

@[expose] public section

/-- The greatest exponent of a power of two that the reader computes. No size that it takes counts
as more than two to this number, and no sum has more summands than this. -/
def mostExponent : Nat := 65536

/-- A number that is within the bound of a size. -/
def numberWithin (number : Nat) : Option Nat :=
  if number ≤ 2 ^ mostExponent then some number else none

/-- The public naturals under a binder whose natural is this number. -/
def numbersUnder (first : Nat) (index : Nat → Nat) : Nat → Nat
  | 0 => first
  | depth + 1 => index depth

mutual

/-- What a size counts as at these natural parameters and public naturals: its value there, with one
for each factor that is zero, and with the greatest entry for a table. There is none where that is
above the bound, or where it is so of a part of the size, as of the position in a table. So where
there is one, each number in the size is within the bound, and so is the value of the size at all
naturals that are not greater. -/
def sizeWithin (parameter index : Nat → Nat) : Size → Option Nat
  | .mk terms => termsWithin parameter index terms
termination_by structural size => size

/-- The sum of what the terms of a list count as. -/
def termsWithin (parameter index : Nat → Nat) : List Term → Option Nat
  | [] => some 0
  | term :: rest => do
    numberWithin ((← termWithin parameter index term) + (← termsWithin parameter index rest))
termination_by structural terms => terms

/-- What a term counts as. Two is raised only to an exponent that is not too large. -/
def termWithin (parameter index : Nat → Nat) : Term → Option Nat
  | .mk coefficient atoms exponent => do
    let raised ← sizeWithin parameter index exponent
    if mostExponent < raised then none
    else numberWithin (coefficient * (← atomsWithin parameter index atoms) * 2 ^ raised)
termination_by structural term => term

/-- The product of what the atoms of a list count as, with one for each that is zero: what stands
beside it is in the size all the same. So a product that is too large at some factor is so in the
end. It is asked at each, and the work ends there. -/
def atomsWithin (parameter index : Nat → Nat) : List Atom → Option Nat
  | [] => some 1
  | atom :: rest => do
    let first ← atomWithin parameter index atom
    numberWithin (max 1 first * (← atomsWithin parameter index rest))
termination_by structural atoms => atoms

/-- What an atom counts as. Of a table it is the greatest entry, wherever the position is. A sum has
as many summands as its count counts as, one at each position. -/
def atomWithin (parameter index : Nat → Nat) : Atom → Option Nat
  | .parameter position => some (parameter position)
  | .index depth => some (index depth)
  | .select values position => do
    let _ ← sizeWithin parameter index position
    numberWithin (values.foldl max 0)
  | .sum body count => do
    let number ← sizeWithin parameter index count
    if mostExponent < number then none
    else (List.range number).foldlM (init := 0) fun total place => do
      numberWithin (total + (← sizeWithin parameter (numbersUnder place index) body))
termination_by structural atom => atom

end

/-- Whether a size is within the bound at these numbers. -/
def sizeFits (parameter index : Nat → Nat) (size : Size) : Bool :=
  (sizeWithin parameter index size).isSome

mutual

/-- **Whether the reader takes a type** at these numbers: each size in it is within the bound there,
with one for each natural of a binder in the type. So the item of a sequence is asked once, and not
at each position. `[index<2 ^ (i * i * i)> for i in 0..2000]` is taken, and its item at 41 is above
the bound. This is no answer to whether a type can be evaluated at given naturals. -/
def typeFits (parameter index : Nat → Nat) : Ty → Bool
  | .bool | .nat | .bytes | .primitive _ => true
  | .bounded bound => sizeFits parameter index bound
  | .sequence item length =>
    sizeFits parameter index length &&
      typeFits parameter (numbersUnder 1 (numbersUnder 1 index)) item
  | .tuple items | .variant items => typesFit parameter index items
  | .handle _ sizes types =>
    sizes.all (sizeFits parameter index) && typesFit parameter index types
  | .parameter _ arguments => arguments.all (sizeFits parameter index)
termination_by structural type => type

/-- The same for the types of a list. -/
def typesFit (parameter index : Nat → Nat) : List Ty → Bool
  | [] => true
  | type :: rest => typeFits parameter index type && typesFit parameter index rest
termination_by structural types => types

end

/-! ## What the reader makes -/

/-- One for each natural. -/
def oneEach : Nat → Nat := fun _ => 1

/-- A size that a text writes at a position, where it is not too large. -/
def takenSize (position : Position) (size : Size) : Except Refusal Size :=
  if sizeFits oneEach oneEach size then .ok size else refuse position (.large mostExponent)

/-- Two to a size, for an exponent that stands at a position. -/
def powerOf (position : Position) (exponent : Size) : Except Refusal Size :=
  if sizeFits oneEach oneEach (.mk [.mk 1 [] exponent]) then .ok (.two exponent)
  else refuse position (.large mostExponent)

/-- The type of a declaration at the static arguments of a use. What a text gives for a type
parameter is one type, so no size is put into it. -/
def typeOfUse (position : Position) (statics : StaticArgs) (type : Ty) : Except Refusal Ty :=
  match statics.naturals.mapM (sizeWithin oneEach oneEach) with
  | some numbers =>
    if typeFits (numbers.getD · 0) oneEach type then
      .ok (type.instantiate statics.naturals statics.families)
    else refuse position (.large mostExponent)
  | none => refuse position (.large mostExponent)

/-- The types of a declaration at the static arguments of a use. -/
def typesOfUse (position : Position) (statics : StaticArgs) (types : List Ty) :
    Except Refusal (List Ty) :=
  types.mapM (typeOfUse position statics)

/-- Whether a type that changes by round is not too large where so many rounds are done and so many
are left. -/
def roundFits (done left : Nat) (type : Ty) : Bool :=
  typeFits oneEach (numbersUnder done (numbersUnder left oneEach)) type

/-- The type of an item of a sequence, where so many items are before it and so many after. -/
def typeOfItem (position : Position) (before after : Size) (item : Ty) : Except Refusal Ty :=
  match sizeWithin oneEach oneEach before, sizeWithin oneEach oneEach after with
  | some first, some last =>
    if roundFits first last item then .ok (item.atRound before after)
    else refuse position (.large mostExponent)
  | _, _ => refuse position (.large mostExponent)

/-- Whether the type of a carried value is not too large wherever a loop of `bound` rounds takes it:
before the first round and after the last, and where one round more is done or is left. That is two,
where the rounds done and those left count as one each. -/
def loopFits (bound : Size) (type : Ty) : Bool :=
  match sizeWithin oneEach oneEach bound with
  | some rounds =>
    roundFits 0 rounds type && roundFits rounds 0 type && roundFits 2 1 type && roundFits 1 2 type
  | none => false

end

end Quod.Frontend
