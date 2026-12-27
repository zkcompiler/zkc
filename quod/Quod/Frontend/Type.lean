module

public import Quod.Datum.Core
public import Quod.Datum.Deployment
public import Quod.Datum.Resolved
public import Quod.Description.Scheme
public import Quod.Frontend.Size

/-!
# Types in a text, and what is declared around it

A type is written with the types of the language (`bool`, `nat`, `bytes`, `index<n>`, tuples,
sequences and handles `Oracle<k>`), with the primitive types that the vocabulary declares, and
with the names that the file gives to types. A name that the file gives is a type over its
static naturals: it is elaborated once, where it is declared, and a use puts sizes for them. So
two names of one type are one type.

The vocabulary holds what the units that are in use declare, and the kinds of oracle message that
the text declares. Its primitive types, functions and operations are those of the units, and the
text reads them by their names.
-/

namespace Quod.Frontend

open Quod.Datum

@[expose] public section

/-- A name that the file gives to a type. -/
structure NamedType where
  name : Key
  /-- Whether the declaration is marked with `pub`. -/
  exported : Bool
  /-- The names of its static naturals. -/
  naturals : List Key
  type : Ty

/-- A definition of the file. Everything that its head says is here, the names too. Its code
speaks of what it calls by the number of a slot, so what fills the slots is here beside it. -/
structure Definition where
  name : Key
  /-- Whether the declaration is marked with `pub`. -/
  exported : Bool
  /-- The names of its static naturals. -/
  naturals : List Key
  /-- The names of its parameters. -/
  parameters : List Key
  signature : Signature
  /-- The code, where the file gives the body. -/
  code : Option Def
  /-- The definition of the file that fills each slot of the code. -/
  calls : List Key
  /-- The code with everything that it calls, where the file gives all of the bodies. -/
  linked : Option Resolved

/-- What fills a slot. -/
inductive Called where
  /-- A definition of the file. -/
  | named (name : Key)
  /-- A definition that the text writes in place and that has no name, with the definitions of the
  file that fill its slots: a check or a choice, or the one that takes a collected name out of
  the transcripts of a loop. -/
  | made (code : Def) (calls : List Key)

/-- The name of the definition of the file that fills a slot. -/
def Called.name? : Called → Option Key
  | .named name => some name
  | .made _ _ => none

/-- A port of a protocol, or a result: its name, who holds it, a role by its position or
everyone, and its type. -/
structure HeldPort where
  name : Key
  who : Option Nat
  type : Ty

/-- A protocol of the file. Everything that its head says is here or in the signature of its
description, and what fills the slots of the description is beside it, as for a definition. -/
structure ProtocolDefinition where
  name : Key
  /-- Whether the declaration is marked with `pub`. -/
  exported : Bool
  /-- The names of its static naturals. -/
  naturals : List Key
  roles : List Key
  ports : List HeldPort
  results : List HeldPort
  code : Description
  /-- What fills each slot of the description. -/
  slots : List Called
  /-- The protocol of the file that fills each place for a protocol that is called. -/
  calls : List Key
  /-- The description with everything that it calls, where the file gives all of the bodies. -/
  linked : Option ResolvedDescription

/-- A relation of the file: the protocol that it is of, and its code. The code takes the claim of
the protocol and what the one role beside the verifier is given, each as one value. Its two
parameters have the names `claim` and `witness`, and the body reads the ports of the protocol by
their own names. -/
structure Relation where
  protocol : Key
  definition : Definition

/-- A scheme of the file: the scheme, whose one stage is the description of the protocol, the names
that the text has, and whether the declaration is exported. Its static naturals are those of the
protocol, and its numbers stand in the order in which its goals read them, each once. -/
structure SchemeDefinition extends Scheme where
  name : Key
  /-- Whether the declaration is marked with `pub`. -/
  exported : Bool
  /-- The name of the protocol. -/
  protocol : Key
  /-- The name of the relation. -/
  related : Key
  /-- The names of its static naturals. -/
  naturals : List Key

/-- What an operator between two values stands for: a function on two types. -/
structure Meaning where
  operator : Operator
  left : Ty
  right : Ty
  function : Key
  result : Ty
  deriving DecidableEq

/-- What a declaration of a file may speak of: the declarations of the units, and those of the
file that stand before it. -/
structure Environment where
  /-- What the units declare, and the kinds of the text. -/
  vocabulary : Vocabulary
  /-- The units that the text uses, each at its version. -/
  units : List UnitName := []
  /-- The kinds of oracle message that the text declares, in its order. -/
  kinds : List KindDecl := []
  types : List NamedType := []
  definitions : List Definition := []
  protocols : List ProtocolDefinition := []
  relations : List Relation := []
  schemes : List SchemeDefinition := []
  /-- The records of units, which say the operators of the units in use and what a deployment can
  use. -/
  records : List UnitRecord := []
  /-- What the units in use give the operators to stand for. -/
  meanings : List Meaning := []

/-- The key of the query of a kind: its name, a dot and `query`. -/
def queryName (kind : Key) : Key :=
  -- `.query`, as six digits of a key after those of the kind's name.
  ⟨kind.code * 256 ^ 6 + (key% ".query").code⟩

/-- The names of what a vocabulary declares. -/
def namesOf (vocabulary : Vocabulary) : List Key :=
  vocabulary.types.map (·.key) ++ vocabulary.functions.map (·.key) ++
    vocabulary.operations.filterMap (fun operation => match operation.key with
      | .declared key => some key
      | _ => none) ++
    vocabulary.kinds.map (·.key)

/-- The names of the declarations that a text can speak of: those of the language, of the units
and of the file. -/
def Environment.names (environment : Environment) : List Key :=
  namesOf Core.vocabulary ++ namesOf environment.vocabulary ++ environment.types.map (·.name) ++
    environment.definitions.map (·.name) ++ environment.protocols.map (·.name) ++
    environment.relations.map (·.definition.name) ++ environment.schemes.map (·.name)

/-- The scope of a declaration with this name and these static naturals. A name stands for one
thing, so none of the naturals has the name of a declaration. `rule` says what is wrong with one
that has: it is a new name, or, where the declaration is of a protocol, a name of the protocol. -/
def Environment.scope (environment : Environment) (name : Name) (naturals : List Name)
    (rule : Key → Rule := fun _ => .used) : Except Refusal Scope :=
  let taken := name.key :: environment.names
  match naturals.find? fun natural => taken.contains natural.key with
  | some natural => refuse natural.position (rule natural.key)
  | none => .ok { Scope.of naturals with taken }

/-- Refuse a type that is not of the class that is asked where it stands. A text has no type
parameter, so this is what the datum's check asks of a type there. -/
def Environment.isOf (environment : Environment) (asked : TypeClass) (position : Position)
    (type : Ty) : Except Refusal Unit :=
  if asked.admitsWritten environment.vocabulary.coinType (fun _ => none) type then .ok ()
  else refuse position (.ofClass asked)

/-- Refuse the first of some types that is not of the class that is asked in its place. -/
def Environment.areOf (environment : Environment) :
    List TypeClass → List Exp → List Ty → Except Refusal Unit
  | asked :: classes, written :: rest, type :: types => do
    environment.isOf asked written.position type
    areOf environment classes rest types
  | _, _, _ => .ok ()

mutual

/-- **The type that an expression is**, in a scope. -/
def typeOf (environment : Environment) : (scope : Scope) → Exp → Except Refusal Ty
  | scope, .group _ inner => typeOf environment scope inner
  | scope, .tuple _ parts => return .tuple (← typesFrom environment scope 0 parts)
  | scope, .sequence _ item length => do
    let length ← sizeOf scope length
    return .sequence ((← typeOf environment scope item).lift 2 0) length
  | scope, .family _ item index length => do
    if scope.uses index.key then refuse index.position .used
    let length ← sizeOf scope length
    return .sequence (← typeOf environment (scope.under index.key length true) item) length
  | scope, .use name [.use kind statics none] none => do
    if name.key = key% "Oracle" then
      match environment.vocabulary.kind? kind.key with
      | none => refuse kind.position (.unknown .kind)
      | some declaration =>
        let naturals := declaration.statics.naturals
        let count := naturals + declaration.statics.types.length
        if statics.length ≠ count then refuse kind.position (.statics count)
        let sizes ← sizesOf scope (statics.take naturals)
        let types ← typesFrom environment scope naturals statics
        environment.areOf declaration.statics.types (statics.drop naturals) types
        return .handle kind.key sizes types
    else named scope name [.use kind statics none]
  | scope, .use name statics none => named scope name statics
  | _, other => refuse other.position .type
where
  /-- The type of a name at static naturals. -/
  named (scope : Scope) (name : Name) (statics : List Exp) : Except Refusal Ty := do
    let plain (type : Ty) : Except Refusal Ty :=
      if statics.isEmpty then .ok type else refuse name.position (.statics 0)
    if name.key = key% "bool" then plain .bool
    else if name.key = key% "nat" then plain .nat
    else if name.key = key% "bytes" then plain .bytes
    else if name.key = key% "index" then match statics with
      | [bound] => return .bounded (← sizeOf scope bound)
      | _ => refuse name.position (.statics 1)
    else if name.key = key% "Oracle" then refuse name.position .kind
    else match environment.types.find? (·.name = name.key) with
      | some found =>
        let count := found.naturals.length
        if statics.length ≠ count then refuse name.position (.statics count)
        else return found.type.instantiate (← sizesOf scope statics) []
      | none =>
        if (environment.vocabulary.type? name.key).isSome then plain (.primitive name.key)
        else refuse name.position (.unknown .type)

/-- The types that expressions are, after the first `skip` of them. -/
def typesFrom (environment : Environment) :
    (scope : Scope) → (skip : Nat) → List Exp → Except Refusal (List Ty)
  | _, _, [] => .ok []
  | scope, skip + 1, _ :: rest => typesFrom environment scope skip rest
  | scope, 0, first :: rest => do
    return (← typeOf environment scope first) :: (← typesFrom environment scope 0 rest)

end

/-- The type that a head writes, over `naturals` static naturals: it is well formed. -/
def headType (environment : Environment) (scope : Scope) (naturals : Nat) (written : Exp) :
    Except Refusal Ty := do
  let type ← typeOf environment scope written
  if environment.vocabulary.forms naturals [] 0 type then return type
  else refuse written.position (.check (.scope "type"))

/-- The static arguments of a declaration with this signature: sizes and then types, each of the
class that the declaration asks. The declaration may take a type over public naturals. A text writes
one type, so the type is the same at all of them. -/
def staticsOf (environment : Environment) (scope : Scope) (position : Position)
    (signature : StaticSignature) (statics : List Exp) : Except Refusal StaticArgs := do
  let count := signature.naturals + signature.families.length
  if statics.length ≠ count then refuse position (.statics count)
  let sizes ← sizesOf scope (statics.take signature.naturals)
  let types ← typesFrom environment scope signature.naturals statics
  environment.areOf (signature.families.map (·.bound)) (statics.drop signature.naturals) types
  return ⟨sizes, (types.zip signature.families).map fun (type, family) =>
    type.lift family.arity 0⟩

/-- Whether a type depends on the static natural at a position. -/
def dependsOn (type : Ty) (position : Nat) : Bool :=
  type.replace (fun other => if other = position then .zero else .parameter other) .index 0 ≠ type

/-- The type that a declaration names. Each of its static naturals makes a difference to it. -/
def namedType (environment : Environment) (item : TypeItem) : Except Refusal NamedType := do
  let scope ← environment.scope item.name item.naturals
  let type ← headType environment scope item.naturals.length item.type
  match item.naturals.zipIdx.find? fun (_, place) => !dependsOn type place with
  | some (name, _) => refuse name.position .constant
  | none => return ⟨item.name.key, item.exported, item.naturals.map (·.key), type⟩

end

end Quod.Frontend
