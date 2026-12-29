module

public import Quod.Datum.Vocabulary
public import Quod.Frontend.Refusal

/-!
# How large a size of a text may be

A few characters of a text can ask for a number of any length. `2 ^ 10000000000` does, at which
Lean ends the run: a power of two whose exponent is a number is a number, and the datum computes it
(`Size.two`). So do a product of such powers, and a type with `2 ^ (n * n * n)` in it that is used
at a number of seven digits.

The reader makes no size that is above `2 ^ mostExponent` where each natural in it is one. No number
in such a size is above that, and no exponent is above `mostExponent`. That stays so where one
natural is put for another, or zero for one, which the reader does without asking.

It asks where a text writes a number or an operator (`takenSize`, `powerOf`), where a declaration is
used at static arguments (`typeOfUse`), where an item of a sequence is read (`typeOfItem`), and
where a loop carries a value (`loopFits`). A power and a replacement are asked before they are
computed: `sizeWithin` takes the steps of `Size.subst` at the numbers that the sizes are where each
natural is one, and ends at the first that is too large.

**This bounds the numbers in a size, and neither its terms nor their factors.** A product of ten
sums of two naturals has 1,024 terms, and where `n * n` stands for `n` time after time, each time
doubles the factors. Such a text is not refused, and it takes long to read.
-/

namespace Quod.Frontend

open Quod.Datum

@[expose] public section

/-- The greatest exponent of a power of two that the reader computes. No size that it makes is above
two to this number where each natural in it is one, and no sum has more summands than this. -/
def mostExponent : Nat := 65536

/-- A number that is within the bound of a size. -/
def numberWithin (number : Nat) : Option Nat :=
  if number ≤ 2 ^ mostExponent then some number else none

/-- The public naturals under a binder whose natural is this number. -/
def numbersUnder (first : Nat) (index : Nat → Nat) : Nat → Nat
  | 0 => first
  | depth + 1 => index depth

mutual

/-- The value of a size at these natural parameters and public naturals, where no number on the way
to it is above the bound. -/
def sizeWithin (parameter index : Nat → Nat) : Size → Option Nat
  | .mk terms => termsWithin parameter index terms
termination_by structural size => size

/-- The sum of the values of the terms of a list. -/
def termsWithin (parameter index : Nat → Nat) : List Term → Option Nat
  | [] => some 0
  | term :: rest => do
    numberWithin ((← termWithin parameter index term) + (← termsWithin parameter index rest))
termination_by structural terms => terms

/-- The value of a term. Two is raised only to an exponent that is not too large. -/
def termWithin (parameter index : Nat → Nat) : Term → Option Nat
  | .mk coefficient atoms exponent => do
    let raised ← sizeWithin parameter index exponent
    if mostExponent < raised then none
    else numberWithin (coefficient * (← atomsWithin parameter index atoms) * 2 ^ raised)
termination_by structural term => term

/-- The product of the values of the atoms of a list. -/
def atomsWithin (parameter index : Nat → Nat) : List Atom → Option Nat
  | [] => some 1
  | atom :: rest => do
    numberWithin ((← atomWithin parameter index atom) * (← atomsWithin parameter index rest))
termination_by structural atoms => atoms

/-- The value of an atom. Of a table it is the greatest entry, wherever the position is. A sum has
as many summands as its count, and the summand is asked at the position one too: where the count
stays a natural so does the position in the summand, and a natural is taken as one. -/
def atomWithin (parameter index : Nat → Nat) : Atom → Option Nat
  | .parameter position => some (parameter position)
  | .index depth => some (index depth)
  | .select values position => do
    let _ ← sizeWithin parameter index position
    numberWithin (values.foldl max 0)
  | .sum body count => do
    let number ← sizeWithin parameter index count
    if mostExponent < number then none
    else
      let _ ← sizeWithin parameter (numbersUnder 1 index) body
      (List.range number).foldlM (init := 0) fun total place => do
        numberWithin (total + (← sizeWithin parameter (numbersUnder place index) body))
termination_by structural atom => atom

end

/-- Whether a size is within the bound at these numbers. -/
def sizeFits (parameter index : Nat → Nat) (size : Size) : Bool :=
  (sizeWithin parameter index size).isSome

mutual

/-- Whether each size in a type is within the bound at these numbers, with one for each natural of a
binder in the type. -/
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
before the first round and after the last, and where one round more is done or is left. -/
def loopFits (bound : Size) (type : Ty) : Bool :=
  match sizeWithin oneEach oneEach bound with
  | some rounds =>
    roundFits 0 rounds type && roundFits rounds 0 type && roundFits 2 1 type && roundFits 1 2 type
  | none => false

end

end Quod.Frontend
