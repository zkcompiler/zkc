module

public import Demonstrandum.Substrate

/-!
# Values

An interpretation gives each primitive type a Lean type. A value of the datum has two forms:
the universal one, which the interpreter computes on, and the typed one, which a readable
definition and an operation's argument and reply have. `encode` and `decode` go between them.

SKELETON: `Val`, `El` are real (types compute through `El`). HOLE(semantics.value.encode),
HOLE(semantics.value.decode): the bodies.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- The Lean type of each primitive type. -/
abbrev Carriers := Key → Type

/-- A value of any type. A sequence is a tuple; a bounded natural and a handle are naturals. -/
inductive Val (carrier : Carriers) where
  | bool (value : Bool)
  | nat (value : Nat)
  | bytes (value : ByteArray)
  | primitive (key : Key) (value : carrier key)
  | tuple (items : List (Val carrier))
  | inject (position : Nat) (payload : Val carrier)

/-- A handle of an oracle message of a kind at its naturals: the name of the message in the
run. The kind and the naturals are in the type, so a query through a handle is typed at them. -/
structure Handle (kind : Key) (naturals : List Nat) where
  name : Nat

mutual

/-- The Lean type of the values of a ground type. -/
def El (carrier : Carriers) : GroundTy → Type
  | .bool => Bool
  | .nat => Nat
  | .bounded bound => Fin bound
  | .bytes => ByteArray
  | .primitive key => carrier key
  | .sequence item length => (position : Fin length) → El carrier (item position)
  | .tuple items => ElAll carrier items
  | .variant cases => ElAny carrier cases
  | .handle kind naturals => Handle kind naturals
termination_by structural type => type

/-- The values of a tuple of ground types. -/
def ElAll (carrier : Carriers) : List GroundTy → Type
  | [] => Unit
  | type :: rest => El carrier type × ElAll carrier rest
termination_by structural types => types

/-- The values of a variant of ground types. -/
def ElAny (carrier : Carriers) : List GroundTy → Type
  | [] => Empty
  | type :: rest => El carrier type ⊕ ElAny carrier rest
termination_by structural types => types

end

set_option warn.sorry false in
/-- The universal form of a typed value. -/
@[no_expose] def encode (carrier : Carriers) (type : GroundTy) : El carrier type → Val carrier := sorry

set_option warn.sorry false in
/-- The typed form of a value, where it has the shape of the type. -/
@[no_expose] def decode (carrier : Carriers) (type : GroundTy) : Val carrier → Option (El carrier type) := sorry

end

end Demonstrandum
