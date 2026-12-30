module

public import Quod.Datum.Ty

/-!
# Facts of written types

What a check decides of a written type, by its form alone: whether it is data, whether it is
a coin type, whether it has a value, whether its sizes are in normal form. Each is a fact at
every natural: the ground type of a written type that is data is data whatever its naturals
are, and so for the others. A bound is positive by its form (`Size.positive`), so no fact
waits for a run. A family parameter has a fact where its class gives it, which `parameters`
says.

Whether a type has a value may be asked where values of other types are given (`Ty.inhabited`): a
function can rely on the types of the values it receives. The check then uses the structure of
products and variants at the same indices as the inputs.
-/

namespace Quod.Datum

@[expose] public section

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

/-- Whether a value of a written type may hold a handle of one of some kinds, where `data` says
which family parameters are data. A family of any other class can be bound to the type of a
handle, so a parameter that is not data counts as holding one. -/
def Ty.mayHold (data : Nat → Bool) (kinds : List Key) : Ty → Bool
  | .bool | .nat | .bytes | .bounded _ | .primitive _ => false
  | .sequence item _ => item.mayHold data kinds
  | .tuple items | .variant items => Ty.mayHoldAny data kinds items
  | .handle kind _ types => kinds.contains kind || Ty.mayHoldAny data kinds types
  | .parameter position _ => !data position
termination_by structural type => type

/-- Whether a value of a type of a list may hold a handle of one of some kinds. -/
def Ty.mayHoldAny (data : Nat → Bool) (kinds : List Key) : List Ty → Bool
  | [] => false
  | type :: rest => type.mayHold data kinds || Ty.mayHoldAny data kinds rest
termination_by structural types => types

end

mutual

/-- Whether a written type is a coin type, whose values can be drawn uniformly: a Boolean, a
natural below a bound that is positive by its form, a primitive type that `coin` says is one
(what the vocabulary declares), a family parameter that `parameters` says is of the class of
coins, and sequences and tuples of such. -/
def Ty.isCoin (coin : Key → Bool) (parameters : Nat → Bool) : Ty → Bool
  | .bool => true
  | .bounded bound => bound.positive
  | .primitive key => coin key
  | .sequence item _ => item.isCoin coin parameters
  | .tuple items => Ty.isCoinAll coin parameters items
  | .parameter position _ => parameters position
  | .nat | .bytes | .variant _ | .handle _ _ _ => false
termination_by structural type => type

/-- Whether every type of a list is a coin type. -/
def Ty.isCoinAll (coin : Key → Bool) (parameters : Nat → Bool) : List Ty → Bool
  | [] => true
  | type :: rest => type.isCoin coin parameters && Ty.isCoinAll coin parameters rest
termination_by structural types => types

end

/-! ## Types that have a value -/

mutual

/-- A value of the input witnesses the target. A tuple supplies all its fields, a
variant just one of its cases. A sequence may be empty and its item has new binders,
so only the whole sequence can serve as a witness here. -/
def Ty.providedBy (target input : Ty) : Bool :=
  input == target || match input with
    | .tuple fields => Ty.providedByAny target fields
    | .variant cases => Ty.providedByAll target cases
    | _ => false
termination_by structural input

def Ty.providedByAny (target : Ty) : List Ty → Bool
  | [] => false
  | item :: rest => Ty.providedBy target item || Ty.providedByAny target rest
termination_by structural items => items

def Ty.providedByAll (target : Ty) : List Ty → Bool
  | [] => true
  | item :: rest => Ty.providedBy target item && Ty.providedByAll target rest
termination_by structural items => items

end

mutual

/-- Whether a written type has a value at every natural, by its form and given a value of each of
`inputs`: a natural below a bound that is positive by its form, a variant with a case that has
one, a tuple whose parts have, a sequence whose item has or whose length is literally zero, a
family parameter that `parameters` says has, and what an input provides. The item of a sequence
has new binders, so no input provides it. -/
def Ty.inhabited (parameters : Nat → Bool) (type : Ty) (inputs : List Ty := []) : Bool :=
  (match type with
    | .bool | .nat | .bytes | .primitive _ | .handle _ _ _ => true
    | .bounded bound => bound.positive
    | .sequence item length => item.inhabited parameters || length == .literal 0
    | .tuple items => Ty.inhabitedAll parameters items inputs
    | .variant cases => Ty.inhabitedAny parameters cases inputs
    | .parameter position _ => parameters position) || type.providedByAny inputs
termination_by structural type

/-- Whether every type of a list has a value, given a value of each of `inputs`. -/
def Ty.inhabitedAll (parameters : Nat → Bool) (types inputs : List Ty) : Bool :=
  match types with
  | [] => true
  | type :: rest => type.inhabited parameters inputs && Ty.inhabitedAll parameters rest inputs
termination_by structural types

/-- Whether a type of a list has a value, given a value of each of `inputs`. -/
def Ty.inhabitedAny (parameters : Nat → Bool) (types inputs : List Ty) : Bool :=
  match types with
  | [] => false
  | type :: rest => type.inhabited parameters inputs || Ty.inhabitedAny parameters rest inputs
termination_by structural types

end

mutual

/-- Whether every size of a written type is in normal form: two types that are written with
equal sizes are then one datum. -/
def Ty.normal : Ty → Bool
  | .bool | .nat | .bytes | .primitive _ => true
  | .bounded bound => bound.normal
  | .sequence item length => length.normal && item.normal
  | .tuple items | .variant items => Ty.normalAll items
  | .handle _ naturals types => naturals.all (·.normal) && Ty.normalAll types
  | .parameter _ arguments => arguments.all (·.normal)
termination_by structural type => type

/-- Whether every size of the types of a list is in normal form. -/
def Ty.normalAll : List Ty → Bool
  | [] => true
  | type :: rest => type.normal && Ty.normalAll rest
termination_by structural types => types

end

end

end Quod.Datum
