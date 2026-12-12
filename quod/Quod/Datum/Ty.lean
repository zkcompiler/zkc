module

public import Quod.Datum.Key
public import Quod.Datum.Size

/-!
# Written types

A written type is data. Its lengths and bounds are sizes (`Quod.Datum.Size`): they may
mention the natural parameters of the definition and the public naturals in scope, so the
type of what a round sends may change by round. Two written types are compared as data and
in no other way, because a size is one datum however it was built.

A definition has two kinds of static parameters that a type can mention, each counted on its
own: naturals, and families of types with an arity (a type parameter is a family of arity
zero). Variables are positions, the innermost first; names are not part of a type.

A sequence binds two public naturals for the type of its item: the position of the item,
which is the innermost, and the number of items after it. The two add up to the length less
one. A size has no subtraction, so what shrinks along a sequence is written with the second:
the table of a round with `r` rounds after it has `2 ^ (r + 1)` entries. The rounds of a loop
and of a search bind the same two (`Quod.Datum.Def`), and the state that they carry is
written under the rounds done and the rounds left, which add up to the bound.

`Ty.wellScoped` is the check that no position is out of range. The ground type of a written
type at values of the parameters is in `Quod.Datum.Ground`.

Records and variants are structural here. The names of fields and of cases are names, so they
are outside the bytes; that two declared records with equal fields are different types is a
rule of the source language.

SKELETON: real. Owed: a bound that is known to be positive where it is written, so that a
coin type with no value is refused by a check and not at a node of a run.
-/

namespace Quod.Datum

@[expose] public section

/-! ## Types -/

/-- A written type. -/
inductive Ty where
  | bool
  | nat
  /-- The naturals below `bound`. -/
  | bounded (bound : Size)
  /-- A sequence of bytes of any length. -/
  | bytes
  /-- A primitive type of the vocabulary. -/
  | primitive (key : Key)
  /-- A sequence of `length` items. In `item` the position of the item is the innermost public
  natural and the number of items after it the next, so the type of an item may change with
  its position. -/
  | sequence (item : Ty) (length : Size)
  | tuple (items : List Ty)
  /-- One of the cases, by position. -/
  | variant (cases : List Ty)
  /-- A handle of an oracle message of a declared kind, at the kind's static arguments: its
  naturals, and its types (a kind's families take no argument). -/
  | handle (kind : Key) (naturals : List Size) (types : List Ty)
  /-- A family parameter of the definition, by its position among them, at arguments. -/
  | parameter (position : Nat) (arguments : List Size)

/-! ## Equality

Whether two written types are equal as data is decided by structure, so that it reduces by
evaluation, also in the kernel. -/

mutual

/-- Whether two written types are equal as data. -/
def Ty.decEq : (first second : Ty) → Decidable (first = second)
  | .bool, .bool => isTrue rfl
  | .nat, .nat => isTrue rfl
  | .bounded bound, .bounded bound' =>
    match (inferInstance : Decidable (bound = bound')) with
    | isTrue same0 => isTrue (by rw [same0])
    | isFalse differ => isFalse (by intro equal; cases equal; exact differ rfl)
  | .bytes, .bytes => isTrue rfl
  | .primitive key, .primitive key' =>
    match (inferInstance : Decidable (key = key')) with
    | isTrue same0 => isTrue (by rw [same0])
    | isFalse differ => isFalse (by intro equal; cases equal; exact differ rfl)
  | .sequence item length, .sequence item' length' =>
    match Ty.decEq item item', (inferInstance : Decidable (length = length')) with
    | isTrue same0, isTrue same1 => isTrue (by rw [same0, same1])
    | isFalse differ, _ => isFalse (by intro equal; cases equal; exact differ rfl)
    | _, isFalse differ => isFalse (by intro equal; cases equal; exact differ rfl)
  | .tuple items, .tuple items' =>
    match Ty.decEqAll items items' with
    | isTrue same0 => isTrue (by rw [same0])
    | isFalse differ => isFalse (by intro equal; cases equal; exact differ rfl)
  | .variant cases, .variant cases' =>
    match Ty.decEqAll cases cases' with
    | isTrue same0 => isTrue (by rw [same0])
    | isFalse differ => isFalse (by intro equal; cases equal; exact differ rfl)
  | .handle kind naturals types, .handle kind' naturals' types' =>
    match (inferInstance : Decidable (kind = kind')), (inferInstance : Decidable (naturals = naturals')), Ty.decEqAll types types' with
    | isTrue same0, isTrue same1, isTrue same2 => isTrue (by rw [same0, same1, same2])
    | isFalse differ, _, _ => isFalse (by intro equal; cases equal; exact differ rfl)
    | _, isFalse differ, _ => isFalse (by intro equal; cases equal; exact differ rfl)
    | _, _, isFalse differ => isFalse (by intro equal; cases equal; exact differ rfl)
  | .parameter position arguments, .parameter position' arguments' =>
    match (inferInstance : Decidable (position = position')), (inferInstance : Decidable (arguments = arguments')) with
    | isTrue same0, isTrue same1 => isTrue (by rw [same0, same1])
    | isFalse differ, _ => isFalse (by intro equal; cases equal; exact differ rfl)
    | _, isFalse differ => isFalse (by intro equal; cases equal; exact differ rfl)
  | .bool, .nat | .bool, .bounded _ | .bool, .bytes | .bool, .primitive _ |
    .bool, .sequence _ _ | .bool, .tuple _ | .bool, .variant _ | .bool, .handle _ _ _ |
    .bool, .parameter _ _ | .nat, .bool | .nat, .bounded _ | .nat, .bytes | .nat, .primitive _ |
    .nat, .sequence _ _ | .nat, .tuple _ | .nat, .variant _ | .nat, .handle _ _ _ |
    .nat, .parameter _ _ | .bounded _, .bool | .bounded _, .nat | .bounded _, .bytes |
    .bounded _, .primitive _ | .bounded _, .sequence _ _ | .bounded _, .tuple _ |
    .bounded _, .variant _ | .bounded _, .handle _ _ _ | .bounded _, .parameter _ _ |
    .bytes, .bool | .bytes, .nat | .bytes, .bounded _ | .bytes, .primitive _ |
    .bytes, .sequence _ _ | .bytes, .tuple _ | .bytes, .variant _ | .bytes, .handle _ _ _ |
    .bytes, .parameter _ _ | .primitive _, .bool | .primitive _, .nat |
    .primitive _, .bounded _ | .primitive _, .bytes | .primitive _, .sequence _ _ |
    .primitive _, .tuple _ | .primitive _, .variant _ | .primitive _, .handle _ _ _ |
    .primitive _, .parameter _ _ | .sequence _ _, .bool | .sequence _ _, .nat |
    .sequence _ _, .bounded _ | .sequence _ _, .bytes | .sequence _ _, .primitive _ |
    .sequence _ _, .tuple _ | .sequence _ _, .variant _ | .sequence _ _, .handle _ _ _ |
    .sequence _ _, .parameter _ _ | .tuple _, .bool | .tuple _, .nat | .tuple _, .bounded _ |
    .tuple _, .bytes | .tuple _, .primitive _ | .tuple _, .sequence _ _ | .tuple _, .variant _ |
    .tuple _, .handle _ _ _ | .tuple _, .parameter _ _ | .variant _, .bool | .variant _, .nat |
    .variant _, .bounded _ | .variant _, .bytes | .variant _, .primitive _ |
    .variant _, .sequence _ _ | .variant _, .tuple _ | .variant _, .handle _ _ _ |
    .variant _, .parameter _ _ | .handle _ _ _, .bool | .handle _ _ _, .nat |
    .handle _ _ _, .bounded _ | .handle _ _ _, .bytes | .handle _ _ _, .primitive _ |
    .handle _ _ _, .sequence _ _ | .handle _ _ _, .tuple _ | .handle _ _ _, .variant _ |
    .handle _ _ _, .parameter _ _ | .parameter _ _, .bool | .parameter _ _, .nat |
    .parameter _ _, .bounded _ | .parameter _ _, .bytes | .parameter _ _, .primitive _ |
    .parameter _ _, .sequence _ _ | .parameter _ _, .tuple _ | .parameter _ _, .variant _ |
    .parameter _ _, .handle _ _ _ =>
    isFalse (by intro equal; cases equal)
termination_by structural first => first

/-- Whether two lists of written types are equal as data. -/
def Ty.decEqAll : (first second : List Ty) → Decidable (first = second)
  | [], [] => isTrue rfl
  | type :: rest, type' :: rest' =>
    match Ty.decEq type type', Ty.decEqAll rest rest' with
    | isTrue same, isTrue sameRest => isTrue (by rw [same, sameRest])
    | isFalse differ, _ => isFalse (by intro equal; cases equal; exact differ rfl)
    | _, isFalse differ => isFalse (by intro equal; cases equal; exact differ rfl)
  | [], _ :: _ | _ :: _, [] => isFalse (by intro equal; cases equal)
termination_by structural first => first

end

instance : DecidableEq Ty := Ty.decEq

/-! ## Instantiation

A declared signature is written over its own static parameters. At a use it is read at the
static arguments of the use, which are written in the scope of the use. Instantiation is on
written types, and it builds each size by the operations of sizes, so that the type of a use
is compared as data with the type that is written there; that it agrees with evaluation in
the environment is a theorem of the formal side. -/

mutual

/-- The type with each public natural at or beyond `cutoff` moved `amount` further out. -/
def Ty.lift (amount cutoff : Nat) : Ty → Ty
  | .bool => .bool
  | .nat => .nat
  | .bounded bound => .bounded (bound.lift amount cutoff)
  | .bytes => .bytes
  | .primitive key => .primitive key
  | .sequence item length => .sequence (item.lift amount (cutoff + 2)) (length.lift amount cutoff)
  | .tuple items => .tuple (Ty.liftAll amount cutoff items)
  | .variant cases => .variant (Ty.liftAll amount cutoff cases)
  | .handle kind sizes types =>
    .handle kind (sizes.map (·.lift amount cutoff)) (Ty.liftAll amount cutoff types)
  | .parameter position arguments => .parameter position (arguments.map (·.lift amount cutoff))
termination_by structural type => type

/-- The types of a list, lifted. -/
def Ty.liftAll (amount cutoff : Nat) : List Ty → List Ty
  | [] => []
  | type :: rest => type.lift amount cutoff :: Ty.liftAll amount cutoff rest
termination_by structural types => types

end

mutual

/-- The type, under `depth` binders of its own, with each natural parameter and each public
natural beyond those binders replaced. Family parameters stay. -/
def Ty.replace (parameter index : Nat → Size) (depth : Nat) : Ty → Ty
  | .bool => .bool
  | .nat => .nat
  | .bounded bound => .bounded (bound.replace parameter index depth)
  | .bytes => .bytes
  | .primitive key => .primitive key
  | .sequence item length =>
    .sequence (item.replace parameter index (depth + 2)) (length.replace parameter index depth)
  | .tuple items => .tuple (Ty.replaceAll parameter index depth items)
  | .variant cases => .variant (Ty.replaceAll parameter index depth cases)
  | .handle kind sizes types =>
    .handle kind (sizes.map (·.replace parameter index depth))
      (Ty.replaceAll parameter index depth types)
  | .parameter position arguments =>
    .parameter position (arguments.map (·.replace parameter index depth))
termination_by structural type => type

/-- The types of a list, with naturals replaced. -/
def Ty.replaceAll (parameter index : Nat → Size) (depth : Nat) : List Ty → List Ty
  | [] => []
  | type :: rest => type.replace parameter index depth :: Ty.replaceAll parameter index depth rest
termination_by structural types => types

end

/-- The type with its two innermost public naturals replaced, the innermost by `done` and
the next by `left`, and the others moved two inward: the item type of a sequence at a
position with the items after it, the state of a loop at the rounds done and the rounds
left. -/
def Ty.atRound (done left : Size) (type : Ty) : Ty :=
  type.replace .parameter
    (fun | 0 => done | 1 => left | position + 2 => .index position) 0

/-- The type with its innermost public natural replaced by its successor: the state that a
round gives, written at the round. A round has one more done than the rounds before it, and
as many left as there are rounds after it. -/
def Ty.atNext (type : Ty) : Ty :=
  type.replace .parameter
    (fun | 0 => (Size.index 0).add (.literal 1) | position + 1 => .index (position + 1)) 0

/-- The type with its second public natural replaced by its successor: the state that a
round is given, written at the round. The rounds left before a round are the rounds after it
and the round. -/
def Ty.atCarried (type : Ty) : Ty :=
  type.replace .parameter
    (fun | 1 => (Size.index 1).add (.literal 1) | position => .index position) 0

/-- The body of a family at arguments: its innermost public naturals are its arguments, the
first outermost. -/
def Ty.atArguments (arguments : List Size) (body : Ty) : Ty :=
  body.replace .parameter
    (fun position =>
      (arguments.reverse[position]?).getD (.index (position - arguments.length))) 0

mutual

/-- The type, under `depth` binders of its own, with each natural parameter replaced and each
family parameter that `family` gives a body replaced by that body at the arguments. -/
def Ty.substitute (parameter : Nat → Size) (family : Nat → Option Ty) (depth : Nat) : Ty → Ty
  | .bool => .bool
  | .nat => .nat
  | .bounded bound => .bounded (bound.replace parameter .index depth)
  | .bytes => .bytes
  | .primitive key => .primitive key
  | .sequence item length =>
    .sequence (item.substitute parameter family (depth + 2)) (length.replace parameter .index depth)
  | .tuple items => .tuple (Ty.substituteAll parameter family depth items)
  | .variant cases => .variant (Ty.substituteAll parameter family depth cases)
  | .handle kind sizes types =>
    .handle kind (sizes.map (·.replace parameter .index depth))
      (Ty.substituteAll parameter family depth types)
  | .parameter position arguments =>
    let arguments := arguments.map (·.replace parameter .index depth)
    match family position with
    | none => .parameter position arguments
    | some body => (body.lift depth arguments.length).atArguments arguments
termination_by structural type => type

/-- The types of a list, substituted. -/
def Ty.substituteAll (parameter : Nat → Size) (family : Nat → Option Ty) (depth : Nat) :
    List Ty → List Ty
  | [] => []
  | type :: rest =>
    type.substitute parameter family depth :: Ty.substituteAll parameter family depth rest
termination_by structural types => types

end

/-- The type with each natural parameter replaced by the argument at its position, and each
family parameter that has one by the family at its position. A family is a written type in
which the family's arguments are the innermost public naturals.

The type is one that mentions no public natural of its own place: a parameter's or a result's
type of a declaration, written over the declaration's static parameters only. Its instance
may mention the public naturals of the place of use, through the arguments. A type under a
binder of its own (the state of a loop at a round) is first taken at the round
(`atRound`). -/
def Ty.instantiate (naturals : List Size) (families : List Ty) (type : Ty) : Ty :=
  type.substitute (fun position => naturals.getD position .zero) (families[·]?) 0

/-! ## A written type that is data -/

mutual

/-- Whether a written type is data, given which of its family parameters are: it holds no
handle of an oracle message, and no family parameter whose types may hold one. -/
def Ty.isData (parameters : Nat → Bool) : Ty → Bool
  | .bool | .nat | .bytes | .bounded _ | .primitive _ => true
  | .sequence item _ => item.isData parameters
  | .tuple items | .variant items => Ty.isDataAll parameters items
  | .handle _ _ _ => false
  | .parameter position _ => parameters position
termination_by structural type => type

/-- Whether every type of a list is data. -/
def Ty.isDataAll (parameters : Nat → Bool) : List Ty → Bool
  | [] => true
  | type :: rest => type.isData parameters && Ty.isDataAll parameters rest
termination_by structural types => types

end

mutual

/-- Whether a written type is a coin type: Booleans, bounded naturals, the primitive types
that `coin` says are coin types (what the vocabulary declares), the family parameters that
`parameters` says are of the class of coins, and sequences and tuples of such. Whether a
bound is positive is a fact of the naturals of a run, and is decided at a node. -/
def Ty.coinForm (coin : Key → Bool) (parameters : Nat → Bool) : Ty → Bool
  | .bool | .bounded _ => true
  | .primitive key => coin key
  | .sequence item _ => item.coinForm coin parameters
  | .tuple items => Ty.coinFormAll coin parameters items
  | .parameter position _ => parameters position
  | .nat | .bytes | .variant _ | .handle _ _ _ => false
termination_by structural type => type

/-- Whether every type of a list is a coin type. -/
def Ty.coinFormAll (coin : Key → Bool) (parameters : Nat → Bool) : List Ty → Bool
  | [] => true
  | type :: rest => type.coinForm coin parameters && Ty.coinFormAll coin parameters rest
termination_by structural types => types

end

/-! ## The check of scope -/

mutual

/-- Whether every position in the type is in range and every family has as many arguments as
its arity: among `naturals` natural parameters, the families of arities `families` and
`indices` public naturals. -/
def Ty.wellScoped (naturals : Nat) (families : List Nat) (indices : Nat) : Ty → Bool
  | .bool | .nat | .bytes | .primitive _ => true
  | .handle _ sizes types =>
    sizes.all (·.wellScoped naturals indices) && Ty.wellScopedAll naturals families indices types
  | .bounded bound => bound.wellScoped naturals indices
  | .sequence item length =>
    item.wellScoped naturals families (indices + 2) && length.wellScoped naturals indices
  | .tuple items => Ty.wellScopedAll naturals families indices items
  | .variant cases => Ty.wellScopedAll naturals families indices cases
  | .parameter position arguments =>
    families[position]? == some arguments.length
      && arguments.all (·.wellScoped naturals indices)
termination_by structural type => type

/-- Whether every type of the list is well scoped. -/
def Ty.wellScopedAll (naturals : Nat) (families : List Nat) (indices : Nat) : List Ty → Bool
  | [] => true
  | type :: rest =>
    type.wellScoped naturals families indices && Ty.wellScopedAll naturals families indices rest
termination_by structural types => types

end

end

end Quod.Datum
