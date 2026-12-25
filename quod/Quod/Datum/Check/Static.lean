module

public import Quod.Datum.Def

/-!
# Static arguments at a use

Ordinary calls and the reader of a message kind use the same scope, arity and class
checks. A reader has only the kind's parameters in scope.
-/

namespace Quod.Datum

@[expose] public section

/-- Why a datum is refused. -/
inductive CheckError where
  | scope (what : String)
  | type (what : String)
  /-- A key has no declaration in scope where it stands: in code, or listed in an interface. -/
  | undeclared (key : Key) (place : String)
  | order (what : String)
  /-- A role may not do this here. -/
  | role (what : String)
  /-- A key of the core declarations is declared again. -/
  | core (key : Key)
  /-- The name of a handle is read, or a handle is made, where the body is not that of a
  package's operation of the handle's kind, or is one of a kind that the package holds. -/
  | provider (what : String)
  deriving DecidableEq

/-- Whether two results of a check are the same is decided. -/
instance : DecidableEq (Except CheckError Unit)
  | .ok (), .ok () => isTrue rfl
  | .error first, .error second =>
    if same : first = second then isTrue (same ▸ rfl)
    else isFalse fun equal => same (Except.error.inj equal)
  | .ok _, .error _ => isFalse fun equal => nomatch equal
  | .error _, .ok _ => isFalse fun equal => nomatch equal

/-- Where a body stands. -/
structure Place where
  /-- The declarations in scope beside the core's. -/
  vocabulary : Vocabulary
  /-- How many natural parameters are in scope. -/
  naturals : Nat
  families : List FamilySignature
  /-- What each parameter of an interface may be bound to. -/
  interfaces : List InterfaceBound
  slots : List Signature
  packages : List PackageSignature
  /-- Whether the code is read by a statement only: it may then call a function that nothing
  implements. -/
  statement : Bool
  /-- The kind of oracle message that the body provides: the body of a package's operation of
  a kind that the package does not hold provides that kind, and every other body provides none.
  Only there may the body read the name of a handle of the kind and make one from a name. -/
  provides : Option Key

/-- The kind of an operation of a kind of oracle message; none for a declared operation. -/
def OperationKey.kind? : OperationKey → Option Key
  | .ofKind kind _ => some kind
  | .declared _ => none

/-- The key under which a vocabulary declares an operation: its own, or that of its kind. -/
def OperationKey.declaration : OperationKey → Key
  | .declared key => key
  | .ofKind kind _ => kind

/-- The arities of the families of a place. -/
def Place.arities (place : Place) : List Nat := place.families.map (·.arity)

/-- The class of each family of a place. -/
def Place.classes (place : Place) : Nat → Option TypeClass :=
  fun position => place.families[position]?.map (·.bound)

/-- Whether a type is well formed at a place under `indices` public naturals: written in
scope, with sizes in normal form, naming what the place's vocabulary declares. -/
def Place.scopes (place : Place) (indices : Nat) (type : Ty) : Bool :=
  place.vocabulary.forms place.naturals place.families indices type

/-- Whether a size is well formed at a place under `indices` public naturals: written in
scope and in normal form. -/
def Place.sizes (place : Place) (indices : Nat) (size : Size) : Bool :=
  size.wellScoped place.naturals indices && size.normal

/-- The rules of static arguments at a use: as many naturals and families as declared, each
natural in scope, and each family written in scope under its own arguments and of the class
that the declaration asks for. -/
def Place.staticRules (place : Place) (indices : Nat) (signature : StaticSignature)
    (statics : StaticArgs) : List (Bool × CheckError) :=
  [(statics.naturals.length == signature.naturals, .scope "static naturals"),
   (statics.naturals.all (place.sizes indices), .scope "static natural"),
   (statics.families.length == signature.families.length, .scope "static families"),
   ((signature.families.zip statics.families).all fun entry =>
      place.scopes (indices + entry.1.arity) entry.2 &&
        entry.1.bound.admitsWritten place.vocabulary.coinType place.classes entry.2,
    .type "static family")]

end

end Quod.Datum
