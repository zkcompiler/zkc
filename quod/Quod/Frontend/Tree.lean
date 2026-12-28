module

public import Quod.Frontend.Token

/-!
# The tree of a text

The tree holds what the text says and in the order in which the text says it. Brackets around
an expression, the form of a body (a line or a suite), and the word `pub` are in the tree, so
the tokens of the text are read back from it (`Quod.Frontend.Tokens`).

Sizes, types, values and bounds are written with one form of expression. What an expression is, is
said by the place in which it stands.
-/

namespace Quod.Frontend

open Quod.Datum

@[expose] public section

/-- A name where it is written. -/
structure Name where
  position : Position
  key : Key
  /-- Whether it is written as a path, `a::b`. -/
  path : Bool := false

/-- The place of the first name of a list that stands before it in the list, or whose key is one of
`before`. -/
def repeated (before : List Key) : List Name → Option Position
  | [] => none
  | name :: rest =>
    if before.contains name.key then some name.position else repeated (name.key :: before) rest

/-- An operator between two expressions. -/
inductive Operator where
  | or
  | and
  | equal
  | plus
  | minus
  | times
  /-- `/`, which stands in a bound alone. -/
  | over
  | power
  deriving DecidableEq

/-- A size, a type, a value or a bound. -/
inductive Exp where
  | number (position : Position) (value : Nat)
  | truth (position : Position) (value : Bool)
  /-- `"\x02"`. -/
  | string (position : Position) (bytes : List UInt8)
  /-- A name, its static arguments (`f<n, field>`; none where there are no brackets) and its
  arguments, if it is applied. -/
  | use (name : Name) (statics : List Exp) (arguments : Option (List Exp))
  /-- `(e)`. -/
  | group (position : Position) (inner : Exp)
  /-- `()`, `(a,)`, `(a, b)`, … -/
  | tuple (position : Position) (parts : List Exp)
  /-- `[a, b]`. -/
  | list (position : Position) (items : List Exp)
  /-- `e.0`; `place` is that of the dot. -/
  | part (tuple : Exp) (place : Position) (index : Nat)
  /-- `e[i]`; `place` is that of the bracket. -/
  | item (sequence : Exp) (place : Position) (index : Exp)
  /-- `place` is that of the operator. -/
  | binary (operator : Operator) (place : Position) (left right : Exp)
  | negation (position : Position) (inner : Exp)
  /-- `if c then a else b`. -/
  | choose (position : Position) (condition yes no : Exp)
  /-- `[t; n]`, the type of the sequences of `n` items. -/
  | sequence (position : Position) (item length : Exp)
  /-- `[t for i in 0..n]`, whose item at `i` has a type written over `i`. -/
  | family (position : Position) (item : Exp) (index : Name) (length : Exp)

/-- Where an expression starts. -/
def Exp.position : Exp → Position
  | .number position _ | .truth position _ | .string position _ | .group position _
  | .tuple position _ | .list position _ | .negation position _ | .choose position _ _ _
  | .sequence position _ _ | .family position _ _ _ => position
  | .use name _ _ => name.position
  | .part inner _ _ | .item inner _ _ | .binary _ _ inner _ => inner.position

/-- Who holds a value, or who hears one. -/
inductive Roles where
  /-- `all`. -/
  | all (position : Position)
  | one (role : Name)
  /-- `(P, V)`. -/
  | several (position : Position) (roles : List Name)

/-- Where the roles are written. -/
def Roles.position : Roles → Position
  | .all position | .several position _ => position
  | .one role => role.position

/-- What stands for one part of a tuple that is taken apart. -/
inductive Part where
  | named (name : Name)
  /-- `_`. -/
  | dropped (position : Position)

/-- What a value is bound to. -/
inductive Pattern where
  | whole (name : Name)
  /-- `(a, _, b)`. -/
  | parts (position : Position) (parts : List Part)

/-- Where a pattern starts. -/
def Pattern.position : Pattern → Position
  | .whole name => name.position
  | .parts position _ => position

/-- The names that a part of a pattern gives. -/
def Part.names : Part → List Name
  | .named name => [name]
  | .dropped _ => []

/-- The names that a pattern gives. -/
def Pattern.names : Pattern → List Name
  | .whole name => [name]
  | .parts _ list => list.flatMap Part.names

/-- A name with its type: `x: t`. -/
structure Typed where
  name : Name
  type : Exp

/-- A statement of a definition or of a protocol. -/
inductive Stmt where
  /-- `x = e`, `mut x = e`. -/
  | bind (position : Position) (mutable : Bool) (pattern : Pattern) (held : Option Roles)
      (value : Exp)
  /-- `x := e`. -/
  | update (name : Name) (value : Exp)
  /-- `x <- sample t`. -/
  | sample (name : Name) (held : Option Roles) (type : Exp)
  /-- `x <- ask q(a, b)`. -/
  | ask (pattern : Pattern) (held : Option Roles) (operation : Name) (statics arguments : List Exp)
  /-- `x <- send e from P to V`, and `as oracle k` for an oracle message of the kind `k`. -/
  | send (pattern : Pattern) (value : Exp) (sender : Option Name) (privately : Bool) (to : Roles)
      (oracle : Option Exp)
  /-- `x <- draw t from V to P`. -/
  | draw (pattern : Pattern) (type : Exp) (sender : Name) (to : Roles)
  /-- `x <- S<n>(a, b) roles (A = P)`; the pattern is absent for `()`. -/
  | call (position : Position) (pattern : Option Pattern) (protocol : Name)
      (statics arguments : List Exp) (players : List (Name × Name))
  /-- `guard @V e`. -/
  | guard (position : Position) (role : Name) (value : Exp)
  /-- `guard @V:` and a suite that ends with `return`. -/
  | check (position : Position) (role : Name) (body : List Stmt)
  /-- `P:` and a suite. -/
  | block (role : Name) (body : List Stmt)
  /-- `for i in 0..n carry (a: t) collect (b = a):` and a suite. -/
  | loop (position : Position) (index : Name) (bound : Exp) (carried : List Typed)
      (collected : List (Name × Name)) (body : List Stmt)
  /-- `return e`. -/
  | result (position : Position) (value : Exp)

/-- Where a statement starts. -/
def Stmt.position : Stmt → Position
  | .bind position _ _ _ _ | .call position _ _ _ _ _ | .guard position _ _ | .check position _ _
  | .loop position _ _ _ _ _ | .result position _ => position
  | .update name _ | .sample name _ _ | .block name _ => name.position
  | .ask pattern _ _ _ _ | .send pattern _ _ _ _ _ | .draw pattern _ _ _ => pattern.position

/-- The body of a definition. -/
inductive Code where
  /-- `= given`: the definition has a signature here, and its body is elsewhere. -/
  | given
  /-- `: e`. -/
  | line (value : Exp)
  | suite (body : List Stmt)

/-- `type T<n: nat> = t`. -/
structure TypeItem where
  position : Position
  exported : Bool
  name : Name
  naturals : List Name
  type : Exp

/-- `def f<n: nat>(x: t) -> t asks (q)`, and a body. -/
structure DefItem where
  position : Position
  exported : Bool
  name : Name
  naturals : List Name
  parameters : List Typed
  result : Exp
  asks : List Name
  code : Code

/-- A role of a protocol: `P`, `public V`. -/
structure RoleItem where
  isPublic : Bool
  name : Name

/-- A port of a protocol, of its inputs or its results: `x: t @P`. -/
structure Port where
  name : Name
  type : Exp
  held : Roles

/-- What a protocol yields. -/
inductive Results where
  | none
  | one (port : Port)
  | several (ports : List Port)

/-- The ports of the results, in order. -/
def Results.ports : Results → List Port
  | .none => []
  | .one port => [port]
  | .several ports => ports

/-- `protocol S<n: nat> roles(P, public V)(x: t @P) -> y: t @V`, and a suite. -/
structure ProtocolItem where
  position : Position
  exported : Bool
  name : Name
  naturals : List Name
  roles : List RoleItem
  ports : List Port
  results : Results
  body : List Stmt

/-- `relation R of S`, and a body as that of a definition. -/
structure RelationItem where
  position : Position
  exported : Bool
  name : Name
  /-- The protocol whose claims and witnesses it relates. -/
  protocol : Name
  code : Code

/-- `use u 1`, or `u 1` in a deployment: a unit, by its name and its version. -/
structure UseItem where
  name : Name
  version : Nat

/-- `kind words<k: nat> = sequence::item<2 ^ k, nat>`: a kind of oracle message, by the function
that reads a message of it. -/
structure KindItem where
  name : Name
  naturals : List Name
  reader : Exp

/-- What a setting is given. -/
inductive SettingValue where
  | number (value : Nat)
  | string (bytes : List UInt8)

/-- `slot = 1`, `hash = "sha2-256.mgf1"`. -/
structure Setting where
  name : Name
  value : SettingValue

/-- `line = transport 1 (slot = 1)`: a unit that a deployment uses, under a key of its own. -/
structure DeploymentUse where
  key : Name
  unit : UseItem
  settings : List Setting

/-- `line(purpose = "\x02", format = 0)`, and a suite with the uses of units, if there are any. -/
structure DeploymentItem where
  carrier : Name
  settings : List Setting
  uses : List DeploymentUse

/-- `goal soundness <= e`. -/
structure GoalItem where
  property : Name
  bound : Exp

/-- `guess = 1 / size<field>`: a part of the bounds of a scheme, under a name. -/
structure PartItem where
  name : Name
  bound : Exp

/-- `scheme S of P`, and a suite with its relation, its deployment, the parts of its bounds that
have names, and its goals. -/
structure SchemeItem where
  position : Position
  exported : Bool
  name : Name
  /-- The protocol of which the scheme claims something. -/
  protocol : Name
  relation : Name
  deployment : DeploymentItem
  parts : List PartItem
  goals : List GoalItem

/-- A declaration of a text. -/
inductive Item where
  | type (item : TypeItem)
  | definition (item : DefItem)
  | protocol (item : ProtocolItem)
  | relation (item : RelationItem)
  | scheme (item : SchemeItem)

/-- The name that a declaration gives. -/
def Item.name : Item → Name
  | .type item => item.name
  | .definition item => item.name
  | .protocol item => item.name
  | .relation item => item.name
  | .scheme item => item.name

/-- A text: its name, the units that it uses, its kinds of oracle message and its other
declarations, in order. -/
structure File where
  name : Name
  uses : List UseItem := []
  kinds : List KindItem := []
  items : List Item

end

end Quod.Frontend
