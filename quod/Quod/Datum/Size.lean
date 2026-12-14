module

/-!
# Sizes

A size is a natural that is known when the static parameters are: the length of a sequence,
a bound, the argument of a family, the bound of a loop. A size is data in one form, its
normal form, and nothing else is a size: a sum of terms, each a coefficient, a product of
atoms and a power of two whose exponent is a size in turn. An atom is a natural parameter, a
public natural in scope, a read of a literal table, or a sum over positions.

A size is built by the operations here (`Size.literal`, `Size.parameter`, `Size.index`,
`Size.add`, `Size.mul`, `Size.two`, `Size.select`, `Size.sum`), and the size of a use is the
size of a declaration with its parameters replaced (`Size.subst`), which builds its result by
the same operations. So two sizes are compared as data and in no other way: `2 ^ (m + 1)` and
`2 * 2 ^ m` are one datum, they are one datum after any replacement of `m`, and no comparison
has an amount of work that it gives up at.

Sizes are a smaller language than the naturals that code computes (`NatExpr`): there is no
subtraction and no division, and two is the one base of a power. A size that shrinks by round
is written with the rounds that remain, which a binder gives (`Quod.Datum.Ty`). A size that
changes by round as no closed expression says (a schedule of fold sizes) is a read of a
literal table (`Atom.select`) or a sum of such reads (`Atom.sum`): a sum unfolds the constant
part of its count, so the sum over `r + 1` positions is, as data, the sum over `r` positions
and the summand at `r`.

What is proved (`Demonstrandum.Semantics.Types.Size`) is that each operation has the value of
what it builds, and that a replacement has the value of the size at the values of what
replaces. That two sizes of equal value at all naturals are one datum is not proved and no law
needs it. `Size.normal` says that a size is what its own operations rebuild from it.
-/

namespace Quod.Datum

@[expose] public section

mutual

/-- A size: the sum of its terms. -/
inductive Size where
  | mk (terms : List Term)

/-- A term: a coefficient, times its atoms, times two to its exponent. -/
inductive Term where
  | mk (coefficient : Nat) (atoms : List Atom) (exponent : Size)

/-- What a size does not open. -/
inductive Atom where
  /-- A natural parameter of the definition, by its position among them. -/
  | parameter (position : Nat)
  /-- A public natural in scope, the innermost first. -/
  | index (depth : Nat)
  /-- The entry of a literal table at a position; zero beyond the table. -/
  | select (values : List Nat) (position : Size)
  /-- The sum of `body` at each position below `count`. In `body` the position is the
  innermost public natural. -/
  | sum (body count : Size)

end

/-! ## Equality

Whether two sizes are equal as data is decided by structure, so that it reduces by
evaluation, also in the kernel. -/

mutual

/-- Whether two sizes are equal as data. -/
def Size.decEq : (first second : Size) → Decidable (first = second)
  | .mk terms, .mk terms' =>
    match Term.decEqAll terms terms' with
    | isTrue same => isTrue (by rw [same])
    | isFalse differ => isFalse (by intro equal; cases equal; exact differ rfl)
termination_by structural first => first

/-- Whether two lists of terms are equal as data. -/
def Term.decEqAll : (first second : List Term) → Decidable (first = second)
  | [], [] => isTrue rfl
  | term :: rest, term' :: rest' =>
    match Term.decEq term term', Term.decEqAll rest rest' with
    | isTrue same, isTrue sameRest => isTrue (by rw [same, sameRest])
    | isFalse differ, _ => isFalse (by intro equal; cases equal; exact differ rfl)
    | _, isFalse differ => isFalse (by intro equal; cases equal; exact differ rfl)
  | [], _ :: _ | _ :: _, [] => isFalse (by intro equal; cases equal)
termination_by structural first => first

/-- Whether two terms are equal as data. -/
def Term.decEq : (first second : Term) → Decidable (first = second)
  | .mk coefficient atoms exponent, .mk coefficient' atoms' exponent' =>
    match (inferInstance : Decidable (coefficient = coefficient')), Atom.decEqAll atoms atoms',
      Size.decEq exponent exponent' with
    | isTrue same0, isTrue same1, isTrue same2 => isTrue (by rw [same0, same1, same2])
    | isFalse differ, _, _ => isFalse (by intro equal; cases equal; exact differ rfl)
    | _, isFalse differ, _ => isFalse (by intro equal; cases equal; exact differ rfl)
    | _, _, isFalse differ => isFalse (by intro equal; cases equal; exact differ rfl)
termination_by structural first => first

/-- Whether two lists of atoms are equal as data. -/
def Atom.decEqAll : (first second : List Atom) → Decidable (first = second)
  | [], [] => isTrue rfl
  | atom :: rest, atom' :: rest' =>
    match Atom.decEq atom atom', Atom.decEqAll rest rest' with
    | isTrue same, isTrue sameRest => isTrue (by rw [same, sameRest])
    | isFalse differ, _ => isFalse (by intro equal; cases equal; exact differ rfl)
    | _, isFalse differ => isFalse (by intro equal; cases equal; exact differ rfl)
  | [], _ :: _ | _ :: _, [] => isFalse (by intro equal; cases equal)
termination_by structural first => first

/-- Whether two atoms are equal as data. -/
def Atom.decEq : (first second : Atom) → Decidable (first = second)
  | .parameter position, .parameter position' =>
    match (inferInstance : Decidable (position = position')) with
    | isTrue same => isTrue (by rw [same])
    | isFalse differ => isFalse (by intro equal; cases equal; exact differ rfl)
  | .index depth, .index depth' =>
    match (inferInstance : Decidable (depth = depth')) with
    | isTrue same => isTrue (by rw [same])
    | isFalse differ => isFalse (by intro equal; cases equal; exact differ rfl)
  | .select values position, .select values' position' =>
    match (inferInstance : Decidable (values = values')), Size.decEq position position' with
    | isTrue same0, isTrue same1 => isTrue (by rw [same0, same1])
    | isFalse differ, _ => isFalse (by intro equal; cases equal; exact differ rfl)
    | _, isFalse differ => isFalse (by intro equal; cases equal; exact differ rfl)
  | .sum body count, .sum body' count' =>
    match Size.decEq body body', Size.decEq count count' with
    | isTrue same0, isTrue same1 => isTrue (by rw [same0, same1])
    | isFalse differ, _ => isFalse (by intro equal; cases equal; exact differ rfl)
    | _, isFalse differ => isFalse (by intro equal; cases equal; exact differ rfl)
  | .parameter _, .index _ | .parameter _, .select _ _ | .parameter _, .sum _ _
  | .index _, .parameter _ | .index _, .select _ _ | .index _, .sum _ _
  | .select _ _, .parameter _ | .select _ _, .index _ | .select _ _, .sum _ _
  | .sum _ _, .parameter _ | .sum _ _, .index _ | .sum _ _, .select _ _ =>
    isFalse (by intro equal; cases equal)
termination_by structural first => first

end

instance : DecidableEq Size := Size.decEq
instance : DecidableEq Term := Term.decEq
instance : DecidableEq Atom := Atom.decEq

/-! ## The order of terms

Terms and atoms are kept in the order of a key, which is a prefix code of the datum: a list
ends with 0 and goes on with 1, and each form has a fixed number of parts. So two data have
one key only when they are one datum, and the order is decided by the data alone. -/

/-- Whether a list of numbers is before another, entry by entry; a prefix is before. -/
def keyBefore : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | first :: rest, second :: others =>
    if first < second then true else if first = second then keyBefore rest others else false

mutual

/-- The key of a size. -/
def Size.key : Size → List Nat
  | .mk terms => Term.keys terms
termination_by structural size => size

/-- The key of a list of terms. -/
def Term.keys : List Term → List Nat
  | [] => [0]
  | term :: rest => 1 :: (term.key ++ Term.keys rest)
termination_by structural terms => terms

/-- The key of a term. -/
def Term.key : Term → List Nat
  | .mk coefficient atoms exponent => coefficient :: (Atom.keys atoms ++ exponent.key)
termination_by structural term => term

/-- The key of a list of atoms. -/
def Atom.keys : List Atom → List Nat
  | [] => [0]
  | atom :: rest => 1 :: (atom.key ++ Atom.keys rest)
termination_by structural atoms => atoms

/-- The key of an atom. -/
def Atom.key : Atom → List Nat
  | .parameter position => [0, position]
  | .index depth => [1, depth]
  | .select values position => 2 :: values.length :: (values ++ position.key)
  | .sum body count => 3 :: (body.key ++ count.key)
termination_by structural atom => atom

end

/-! ## The parts of a size -/

/-- The terms of a size. -/
def Size.terms : Size → List Term
  | .mk terms => terms

/-- The coefficient of a term. -/
def Term.coefficient : Term → Nat
  | .mk coefficient _ _ => coefficient

/-- The atoms of a term. -/
def Term.atoms : Term → List Atom
  | .mk _ atoms _ => atoms

/-- The exponent of the power of two of a term. -/
def Term.exponent : Term → Size
  | .mk _ _ exponent => exponent

/-- The key of what a term is a multiple of: its atoms and its exponent. -/
def Term.bodyKey (term : Term) : List Nat :=
  Atom.keys term.atoms ++ term.exponent.key

/-- Whether two terms are multiples of one thing. -/
def Term.sameBody (first second : Term) : Bool :=
  decide (first.atoms = second.atoms) && decide (first.exponent = second.exponent)

/-! ## The operations -/

/-- The size zero: no term. -/
def Size.zero : Size := .mk []

/-- A term put among terms: added to the term of its body, or placed by its key. A term of
coefficient zero adds nothing. -/
def Term.insert (term : Term) : List Term → List Term
  | [] => if term.coefficient = 0 then [] else [term]
  | other :: rest =>
    if term.coefficient = 0 then other :: rest
    else if other.sameBody term then
      .mk (other.coefficient + term.coefficient) other.atoms other.exponent :: rest
    else if keyBefore other.bodyKey term.bodyKey then other :: Term.insert term rest
    else term :: other :: rest

/-- Terms put among terms, one by one. -/
def Term.insertAll (terms : List Term) : List Term → List Term
  | [] => terms
  | term :: rest => Term.insert term (Term.insertAll terms rest)

/-- The sum of two sizes. -/
def Size.add (first second : Size) : Size :=
  .mk (Term.insertAll first.terms second.terms)

/-- An atom put among atoms, by its key. -/
def Atom.insert (atom : Atom) : List Atom → List Atom
  | [] => [atom]
  | other :: rest =>
    if keyBefore other.key atom.key then other :: Atom.insert atom rest else atom :: other :: rest

/-- Atoms put among atoms, one by one. -/
def Atom.insertAll (atoms : List Atom) : List Atom → List Atom
  | [] => atoms
  | atom :: rest => Atom.insert atom (Atom.insertAll atoms rest)

/-- The product of two terms: the exponents of two add. -/
def Term.mul (first second : Term) : Term :=
  .mk (first.coefficient * second.coefficient) (Atom.insertAll first.atoms second.atoms)
    (first.exponent.add second.exponent)

/-- Each of some terms times one term, put among terms. -/
def Term.mulAll (term : Term) : List Term → List Term → List Term
  | [], among => among
  | other :: rest, among => Term.insert (term.mul other) (Term.mulAll term rest among)

/-- Each term of the first list times each of the second, put together. -/
def Term.products (second : List Term) : List Term → List Term
  | [] => []
  | term :: rest => Term.mulAll term second (Term.products second rest)

/-- The product of two sizes. -/
def Size.mul (first second : Size) : Size :=
  .mk (Term.products second.terms first.terms)

/-- A number as a size. -/
def Size.literal (value : Nat) : Size :=
  .mk (Term.insert (.mk value [] .zero) [])

/-- An atom as a size. -/
def Size.atom (atom : Atom) : Size :=
  .mk [.mk 1 [atom] .zero]

/-- A natural parameter as a size. -/
def Size.parameter (position : Nat) : Size :=
  .atom (.parameter position)

/-- A public natural in scope as a size. -/
def Size.index (depth : Nat) : Size :=
  .atom (.index depth)

/-- Whether a term is a number: no atom, and two to the exponent zero. -/
def Term.isNumber : Term → Bool
  | .mk _ [] (.mk []) => true
  | _ => false

/-- The number among terms, and the other terms. -/
def Term.split : List Term → Nat × List Term
  | [] => (0, [])
  | term :: rest =>
    let parts := Term.split rest
    if term.isNumber then (term.coefficient + parts.1, parts.2) else (parts.1, term :: parts.2)

/-- The number that a size adds, and the rest of the size. -/
def Size.split (size : Size) : Nat × Size :=
  let parts := Term.split size.terms
  (parts.1, .mk parts.2)

/-- Two to a size: the number that the exponent adds goes to the coefficient. -/
def Size.two (exponent : Size) : Size :=
  let parts := exponent.split
  .mk [.mk (2 ^ parts.1) [] parts.2]

/-- The number that a size is, where it is one. -/
def Size.literal? : Size → Option Nat
  | .mk [] => some 0
  | .mk [.mk value [] (.mk [])] => some value
  | _ => none

/-- The entry of a literal table at a position: a number where the position is one. -/
def Size.select (values : List Nat) (position : Size) : Size :=
  match position.literal? with
  | some place => .literal (values.getD place 0)
  | none => .atom (.select values position)

/-- The sum of sizes, one for each number below a count. -/
def Size.sumOver : Nat → (Nat → Size) → Size
  | 0, _ => .zero
  | count + 1, summand => (Size.sumOver count summand).add (summand count)

/-! ## Moving public naturals

The size with each public natural at or beyond `cutoff` moved `amount` further out. The
order of keys does not change with it, so nothing is rebuilt. -/

mutual

/-- The size with each public natural at or beyond `cutoff` moved `amount` further out. -/
def Size.lift (amount cutoff : Nat) : Size → Size
  | .mk terms => .mk (Term.liftAll amount cutoff terms)
termination_by structural size => size

/-- The terms of a list, lifted. -/
def Term.liftAll (amount cutoff : Nat) : List Term → List Term
  | [] => []
  | term :: rest => term.lift amount cutoff :: Term.liftAll amount cutoff rest
termination_by structural terms => terms

/-- A term, lifted. -/
def Term.lift (amount cutoff : Nat) : Term → Term
  | .mk coefficient atoms exponent =>
    .mk coefficient (Atom.liftAll amount cutoff atoms) (exponent.lift amount cutoff)
termination_by structural term => term

/-- The atoms of a list, lifted. -/
def Atom.liftAll (amount cutoff : Nat) : List Atom → List Atom
  | [] => []
  | atom :: rest => atom.lift amount cutoff :: Atom.liftAll amount cutoff rest
termination_by structural atoms => atoms

/-- An atom, lifted. -/
def Atom.lift (amount cutoff : Nat) : Atom → Atom
  | .parameter position => .parameter position
  | .index depth => .index (if depth < cutoff then depth else depth + amount)
  | .select values position => .select values (position.lift amount cutoff)
  | .sum body count => .sum (body.lift amount (cutoff + 1)) (count.lift amount cutoff)
termination_by structural atom => atom

end

/-! ## Replacement

The size with each natural parameter and each public natural replaced by a size. The result
is built by the operations from the sizes that replace, as they are: it is in normal form
where each of them is, and a check asks that of every size that code or an instance supplies.
A sum whose count adds a number unfolds that many summands: the replacement of the summand's
own position is then the position of each, so the recursion is on the summand as it is
written. -/

/-- The replacement of public naturals under one more binder: the binder's natural is
itself, and what replaced the others is moved past it. -/
def Size.under (index : Nat → Size) : Nat → Size
  | 0 => .index 0
  | depth + 1 => (index depth).lift 1 0

/-- The replacement of public naturals with the innermost one replaced by `first`. -/
def Size.with (first : Size) (index : Nat → Size) : Nat → Size
  | 0 => first
  | depth + 1 => index depth

mutual

/-- The size with each natural parameter replaced by `parameter` of its position and each
public natural by `index` of its depth. -/
def Size.subst (parameter index : Nat → Size) : Size → Size
  | .mk terms => Term.substAll parameter index terms
termination_by structural size => size

/-- The sum of the terms of a list, each replaced. -/
def Term.substAll (parameter index : Nat → Size) : List Term → Size
  | [] => .zero
  | term :: rest => (term.subst parameter index).add (Term.substAll parameter index rest)
termination_by structural terms => terms

/-- A term, replaced. -/
def Term.subst (parameter index : Nat → Size) : Term → Size
  | .mk coefficient atoms exponent =>
    ((Size.literal coefficient).mul (Atom.substAll parameter index atoms)).mul
      (Size.two (exponent.subst parameter index))
termination_by structural term => term

/-- The product of the atoms of a list, each replaced. -/
def Atom.substAll (parameter index : Nat → Size) : List Atom → Size
  | [] => .literal 1
  | atom :: rest => (atom.subst parameter index).mul (Atom.substAll parameter index rest)
termination_by structural atoms => atoms

/-- An atom, replaced. -/
def Atom.subst (parameter index : Nat → Size) : Atom → Size
  | .parameter position => parameter position
  | .index depth => index depth
  | .select values position => Size.select values (position.subst parameter index)
  | .sum body count =>
    let parts := (count.subst parameter index).split
    let unfolded := Size.sumOver parts.1 fun place =>
      body.subst parameter (Size.with (parts.2.add (.literal place)) index)
    match parts.2 with
    | .mk [] => unfolded
    | rest =>
      unfolded.add (.atom (.sum
        (body.subst (fun position => (parameter position).lift 1 0) (Size.under index)) rest))
termination_by structural atom => atom

end

/-- The sum of a size at each position below a count. In `body` the position is the
innermost public natural. -/
def Size.sum (body count : Size) : Size :=
  Atom.subst .parameter .index (.sum body count)

/-- The size, which stands under `depth` binders of its own, with each natural parameter and
each public natural beyond those binders replaced. -/
def Size.replace (parameter index : Nat → Size) (depth : Nat) (size : Size) : Size :=
  size.subst (fun position => (parameter position).lift depth 0)
    (fun position =>
      if position < depth then .index position else (index (position - depth)).lift depth 0)

/-- Whether a size is in normal form: what its own operations rebuild from it. -/
def Size.normal (size : Size) : Bool :=
  decide (size.subst .parameter .index = size)

/-! ## Values -/

/-- The sum of a function at each number below a count. -/
def sumBelow : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | count + 1, summand => sumBelow count summand + summand count

mutual

/-- The value of a size at the natural parameters `naturals` and the public naturals
`indices`. A position out of range is zero. -/
def Size.eval (naturals indices : List Nat) : Size → Nat
  | .mk terms => Term.evalAll naturals indices terms
termination_by structural size => size

/-- The sum of the values of the terms of a list. -/
def Term.evalAll (naturals indices : List Nat) : List Term → Nat
  | [] => 0
  | term :: rest => term.eval naturals indices + Term.evalAll naturals indices rest
termination_by structural terms => terms

/-- The value of a term. -/
def Term.eval (naturals indices : List Nat) : Term → Nat
  | .mk coefficient atoms exponent =>
    coefficient * Atom.evalAll naturals indices atoms * 2 ^ exponent.eval naturals indices
termination_by structural term => term

/-- The product of the values of the atoms of a list. -/
def Atom.evalAll (naturals indices : List Nat) : List Atom → Nat
  | [] => 1
  | atom :: rest => atom.eval naturals indices * Atom.evalAll naturals indices rest
termination_by structural atoms => atoms

/-- The value of an atom. -/
def Atom.eval (naturals indices : List Nat) : Atom → Nat
  | .parameter position => naturals.getD position 0
  | .index depth => indices.getD depth 0
  | .select values position => values.getD (position.eval naturals indices) 0
  | .sum body count =>
    sumBelow (count.eval naturals indices) fun place => body.eval naturals (place :: indices)
termination_by structural atom => atom

end

/-- Whether a size is at least one at every value of its naturals: a term with no atom and a
coefficient that is not zero is a positive number times a power of two. -/
def Size.positive (size : Size) : Bool :=
  size.terms.any fun term => term.atoms.isEmpty && term.coefficient != 0

/-! ## The check of scope -/

mutual

/-- Whether every position in the size is in range: among `naturals` natural parameters and
`indices` public naturals. -/
def Size.wellScoped (naturals indices : Nat) : Size → Bool
  | .mk terms => Term.wellScopedAll naturals indices terms
termination_by structural size => size

/-- Whether every term of a list is well scoped. -/
def Term.wellScopedAll (naturals indices : Nat) : List Term → Bool
  | [] => true
  | term :: rest => term.wellScoped naturals indices && Term.wellScopedAll naturals indices rest
termination_by structural terms => terms

/-- Whether a term is well scoped. -/
def Term.wellScoped (naturals indices : Nat) : Term → Bool
  | .mk _ atoms exponent =>
    Atom.wellScopedAll naturals indices atoms && exponent.wellScoped naturals indices
termination_by structural term => term

/-- Whether every atom of a list is well scoped. -/
def Atom.wellScopedAll (naturals indices : Nat) : List Atom → Bool
  | [] => true
  | atom :: rest => atom.wellScoped naturals indices && Atom.wellScopedAll naturals indices rest
termination_by structural atoms => atoms

/-- Whether an atom is well scoped. -/
def Atom.wellScoped (naturals indices : Nat) : Atom → Bool
  | .parameter position => position < naturals
  | .index depth => depth < indices
  | .select _ position => position.wellScoped naturals indices
  | .sum body count =>
    body.wellScoped naturals (indices + 1) && count.wellScoped naturals indices
termination_by structural atom => atom

end

/-- The value of a size at the natural parameters `naturals` and the public naturals
`indices`, where every position of it is in range; none where one is not. This is the one
reading of a size that code is given: the demand of a description reads it, and the meaning of
code reads a size that has none as a fault. -/
def Size.at? (naturals indices : List Nat) (size : Size) : Option Nat :=
  if size.wellScoped naturals.length indices.length then some (size.eval naturals indices)
  else none

end

end Quod.Datum
