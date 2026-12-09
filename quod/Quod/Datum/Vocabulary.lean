module

public import Quod.Datum.Ty

/-!
# Declarations

A library declares primitive types, primitive functions, operations and kinds of oracle
message by key. A declaration is data. A definition holds the declarations of what it
mentions, so that it is read, checked and given a meaning with nothing beside it.

What a library declares is named by key; what a definition binds is named by position.

SKELETON: the data is real; canonical bytes are owed (HOLE(datum.vocabulary.bytes)).
-/

namespace Quod.Datum

@[expose] public section

/-- The static parameters of a declaration: how many naturals, and the arity of each family
of types. -/
structure StaticSignature where
  naturals : Nat
  families : List Nat

/-- Static arguments at a use, written in the scope of the use. A family is a written type in
which the family's arguments are the innermost public naturals. -/
structure StaticArgs where
  naturals : List NatExpr
  families : List Ty

/-- A primitive type. Owed with their stages: its sampler, its decoding from bytes. -/
structure TypeDecl where
  key : Key

/-- A primitive function. Its parameter and result types are written over its own static
parameters. `guarded` says that it has a domain condition: outside it the strict reading
stops. -/
structure FunctionDecl where
  key : Key
  statics : StaticSignature
  parameters : List Ty
  result : Ty
  guarded : Bool

/-- An operation. `shared` says that every layer may use it: a package that uses it does not
hide it from the body it runs (an idealized operation, `stop`, `reject`). -/
structure OperationDecl where
  key : Key
  statics : StaticSignature
  parameters : List Ty
  reply : Ty
  shared : Bool

/-- A kind of oracle message: what is sent, what a query asks, what it answers. -/
structure KindDecl where
  key : Key
  payload : Ty
  index : Ty
  answer : Ty

/-- Declarations, each list in increasing order of keys. -/
structure Vocabulary where
  types : List TypeDecl
  functions : List FunctionDecl
  operations : List OperationDecl
  kinds : List KindDecl

/-- The declaration of an operation of the vocabulary. -/
def Vocabulary.operation? (vocabulary : Vocabulary) (key : Key) : Option OperationDecl :=
  vocabulary.operations.find? (·.key == key)

/-- The declaration of a function of the vocabulary. -/
def Vocabulary.function? (vocabulary : Vocabulary) (key : Key) : Option FunctionDecl :=
  vocabulary.functions.find? (·.key == key)

end

end Quod.Datum
