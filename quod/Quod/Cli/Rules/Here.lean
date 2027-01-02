module

public import Quod.Datum.Size
public import Quod.Cli.Rules.Algebra

/-!
# The names that stand where a phrase is written

A size of a text is over positions: of a static natural, and of the public naturals of the loops
around it. A phrase says it by names, and these are a `Here`: a name of each, and how the types of
the unit are named.

What is left of a loop after a round `i` is `n - i - 1`. The text writes the count of that loop as
`i + (n - i - 1) + 1` where it is in a round, and an author means `n`. So what is left may say what
it and the round make in a sum (`Index.whole`), and a size is written with the count there
(`gathered`).
-/

namespace Quod.Cli.Rules

open Quod.Datum

public section

/-- A public natural of a loop: a round, or what is left after it. What is left may say which number
it makes with the round and a literal: the count of the loop. -/
structure Index extends Phrase where
  whole : Option (Phrase × Nat) := none

instance : Coe Phrase Index :=
  ⟨fun one => { toPhrase := one }⟩

/-- A name that each loop around a place has one of, for the loop that so many stand around. -/
def atDepth (name : String) (depth : Nat) : String :=
  if depth = 0 then name else s!"{name}{depth + 1}"

/-- The names that stand where a phrase is written. -/
structure Here where
  /-- How the types of the unit are named. -/
  elements : Elements
  /-- The static naturals. -/
  naturals : List Phrase
  /-- The public naturals of the loops around, those of the innermost first: of each loop the round,
  and then what is left after it. -/
  indices : List Index := []
  /-- The names of values that are in use. -/
  values : List String := []

namespace Here

/-- How many loops are around. -/
def depth (here : Here) : Nat :=
  here.indices.length / 2

/-- In a round of a loop, with nothing said of its count. -/
def round (here : Here) (count round : Phrase) : Here :=
  { here with indices := round :: ((count.minus round).minus (number 1) : Index) :: here.indices }

/-- In a round of a loop. What is left says the count, where that is a static natural. -/
def inRound (here : Here) (count round : Phrase) : Here :=
  let left : Index := { toPhrase := (count.minus round).minus (number 1), whole := said count }
  { here with indices := round :: left :: here.indices }
where
  said (count : Phrase) : Option (Phrase × Nat) :=
    if here.naturals.any (·.text = count.text) then some (count, 1) else none

/-- Between the rounds of a loop, where some are done. -/
def between (here : Here) (count done : Phrase) : Here :=
  let left : Index :=
    { toPhrase := if done.text = "0" then count else count.minus done
      whole := if here.naturals.any (·.text = count.text) then some (count, 0) else none }
  { here with indices := done :: left :: here.indices }

/-- Whether a name is in use here. -/
def has (here : Here) (name : String) : Bool :=
  here.values.contains name ||
    (here.naturals ++ here.indices.map (·.toPhrase)).any (uses ·.text name)

/-- With a value of this name. -/
def withValue (here : Here) (name : String) : Here :=
  { here with values := name :: here.values }

/-- The same names with nothing said of a count. -/
def plain (here : Here) : Here :=
  { here with indices := here.indices.map ({ · with whole := none }) }

/-- A name for the round of a loop. -/
def index (here : Here) : Phrase :=
  word (letter ["i", "j", "k", "l"] here.has)

/-- A name for a place in a sequence. -/
def place (here : Here) : String :=
  letter placeLetters here.has

/-- A name for the state of a loop. -/
def state (here : Here) : String :=
  letter ["s", "t", "u", "v"] here.has

end Here

/-! ## Sizes -/

/-- A number as an odd one, and how often it was halved to that. -/
def halved (number : Nat) : Nat × Nat :=
  if number = 0 ∨ number % 2 = 1 then (number, 0)
  else
    let (odd, twos) := halved (number / 2)
    (odd, twos + 1)
termination_by number
decreasing_by omega

/-- A sum, from its terms with the phrase of each. A literal stands last. -/
def sumOf : List (Term × Phrase) → Phrase
  | [] => number 0
  | [(_, phrase)] => phrase
  | (.mk _ [] (.mk []), phrase) :: rest => (sumOf rest).plus phrase
  | (_, phrase) :: rest => phrase.plus (sumOf rest)

/-- The count of a loop that a round, what is left after it and a part of the literal make in a sum,
and the terms beside them. -/
def gathered (indices : List Index) (terms : List (Term × Phrase)) :
    Option (Phrase × List (Term × Phrase)) :=
  indices.zipIdx.findSome? fun (one, position) => do
    let (whole, between) ← one.whole
    let alone (depth : Nat) : Term := .mk 1 [.index depth] (.mk [])
    let isLiteral : Term → Bool
      | .mk _ [] (.mk []) => true
      | _ => false
    let has (term : Term) : Bool := terms.any (·.1 = term)
    let literal := (terms.findSome? fun
      | (.mk value [] (.mk []), _) => some value
      | _ => none).getD 0
    guard (has (alone (position - 1)) && has (alone position) && between ≤ literal)
    let others := terms.filter fun (term, _) =>
      !isLiteral term && term != alone (position - 1) && term != alone position
    let rest := literal - between
    return (whole, (if rest = 0 then [] else [(.mk rest [] (.mk []), number rest)]) ++ others)

/-- A sum with the count of each loop in the place of a round and what is left after it. There are
no more counts than `most`. -/
def gatheredSum (indices : List Index) (most : Nat) (terms : List (Term × Phrase)) : Phrase :=
  match most, gathered indices terms with
  | more + 1, some (whole, others) =>
    if others.isEmpty then whole else whole.plus (gatheredSum indices more others)
  | _, _ => sumOf terms

namespace Here

/-- What a size does not open. One that is read from a table or is a sum over places has no phrase:
a text with one is not printed (`Quod.Cli.Rules.sizeOutside`). -/
def atom (here : Here) : Atom → Phrase
  | .parameter position => here.naturals.getD position nothing
  | .index position => ((here.indices[position]?).map (·.toPhrase)).getD nothing
  | _ => nothing

mutual

/-- A size by the names here. -/
def size (here : Here) : Size → Phrase
  | .mk terms => gatheredSum here.indices terms.length (here.terms terms)
termination_by structural size => size

def terms (here : Here) : List Term → List (Term × Phrase)
  | [] => []
  | term :: rest => (term, here.term term) :: here.terms rest
termination_by structural terms => terms

/-- A term: a number, its atoms and a power of two. The factors of two of the number stand in the
exponent, where there is one. -/
def term (here : Here) : Term → Phrase
  | .mk coefficient atoms exponent =>
    let raised := exponent != .mk []
    let (coefficient, twos) := if raised then halved coefficient else (coefficient, 0)
    let exponent := here.size exponent
    let exponent := if twos = 0 then exponent else exponent.plus (number twos)
    let factors := atoms.map here.atom ++ if raised then [(number 2).power exponent] else []
    let factors := if coefficient = 1 && !factors.isEmpty then factors
      else number coefficient :: factors
    match factors with
    | [] => number 1
    | first :: rest => rest.foldl Phrase.times first
termination_by structural term => term

end

end Here

end

end Quod.Cli.Rules
