module

public import Quod.Datum.Ground

/-!
# Facts of ground types

What a ground type is, as a statement reads it: whether its values can be drawn uniformly,
whether it is data, whether it has a value. Each is the fact at one instance of what a check
decides on a written type by its form (`Quod.Datum.Ty.Facts`); that the written fact gives
this one at every natural is a law, stated on the formal side
(`Demonstrandum.Semantics.Types.Facts`). A fact of a sequence is a fact of every position.

OWNER: the datum.
SKELETON: real.
-/

namespace Quod.Datum

@[expose] public section

/-! ## Coin types -/

mutual

/-- Whether the values of a ground type can be drawn uniformly, given which primitive types
can: a Boolean, a natural below a positive bound, a declared coin type, and sequences and
tuples of such. -/
def GroundTy.isCoin (coin : Key → Bool) : GroundTy → Bool
  | .bool => true
  | .bounded bound => decide (0 < bound)
  | .primitive key => coin key
  | .sequence length item =>
    everyPosition length fun position => GroundTy.isCoin coin (item position)
  | .tuple items => GroundTy.isCoinAll coin items
  | .nat | .bytes | .variant _ | .handle _ _ _ => false
termination_by structural type => type

/-- Whether every ground type of a list is a coin type. -/
def GroundTy.isCoinAll (coin : Key → Bool) : List GroundTy → Bool
  | [] => true
  | type :: rest => GroundTy.isCoin coin type && GroundTy.isCoinAll coin rest
termination_by structural types => types

end

mutual

/-- Whether a ground type is data: it holds no handle of an oracle message. -/
def GroundTy.isData : GroundTy → Bool
  | .bool | .nat | .bytes | .bounded _ | .primitive _ => true
  | .sequence length item => everyPosition length fun position => GroundTy.isData (item position)
  | .tuple items | .variant items => GroundTy.isDataAll items
  | .handle _ _ _ => false
termination_by structural type => type

/-- Whether every ground type of a list is data. -/
def GroundTy.isDataAll : List GroundTy → Bool
  | [] => true
  | type :: rest => GroundTy.isData type && GroundTy.isDataAll rest
termination_by structural types => types

end

/-! ## Types with a value -/

mutual

/-- Whether a ground type has a value: a natural below zero has none, a variant has one where
a case has, and a sequence or a tuple where each part has. -/
def GroundTy.hasValue : GroundTy → Bool
  | .bool | .nat | .bytes | .primitive _ | .handle _ _ _ => true
  | .bounded bound => decide (0 < bound)
  | .sequence length item =>
    everyPosition length fun position => GroundTy.hasValue (item position)
  | .tuple items => GroundTy.hasValueAll items
  | .variant cases => GroundTy.hasValueAny cases
termination_by structural type => type

/-- Whether every ground type of a list has a value. -/
def GroundTy.hasValueAll : List GroundTy → Bool
  | [] => true
  | type :: rest => GroundTy.hasValue type && GroundTy.hasValueAll rest
termination_by structural types => types

/-- Whether a ground type of a list has a value. -/
def GroundTy.hasValueAny : List GroundTy → Bool
  | [] => false
  | type :: rest => GroundTy.hasValue type || GroundTy.hasValueAny rest
termination_by structural types => types

end

end

end Quod.Datum
