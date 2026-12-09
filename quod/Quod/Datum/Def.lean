module

public import Quod.Datum.Vocabulary

/-!
# Definitions and packages

A definition is first-order code that leaves operations unbound. It is closed over its
callees: a call names a slot of the definition, with the slot's type, and nothing is looked up.

The parameters of a definition are bound at two times. Its families of types and its slots are
bound when it is linked; the types of its slots may mention its families. Its naturals and
its values are bound at each call.

A body is a list of statements and the position of its result. Each statement binds one value
with its written type. A value is named by its distance from the use: 0 is the latest.

SKELETON: the data is real; canonical bytes are owed (HOLE(datum.def.bytes)).
-/

namespace Quod.Datum

@[expose] public section

/-- The type of a definition, and of a slot for one. Its types are written over the families
of the definition that holds it and over its own naturals. -/
structure Signature where
  naturals : Nat
  parameters : List Ty
  result : Ty
  /-- The operations it leaves unbound, each once. -/
  interface : List OperationKey

/-- The type of a package, and of a slot for one. -/
structure PackageSignature where
  naturals : Nat
  parameters : List Ty
  state : Ty
  provides : List OperationKey
  uses : List OperationKey

/-- A value computed with no operation. The type is the binder's. -/
inductive Expression where
  /-- A primitive function at static arguments. -/
  | function (key : Key) (statics : StaticArgs) (arguments : List Nat)
  | natural (value : NatExpr)
  | boolean (value : Bool)
  | bytes (value : ByteArray)
  | tuple (items : List Nat)
  | project (tuple : Nat) (position : Nat)
  /-- A value of a variant: the case by position, and its payload. -/
  | inject (position : Nat) (payload : Nat)
  | sequence (items : List Nat)
  /-- The same value at the binder's type. Where it does not fit, the strict reading stops. -/
  | recast (value : Nat)

/-- The two exits of a run. Neither is an operation: no package provides one, and a reading
is what gives each its meaning. -/
inductive Exit where
  /-- A domain condition failed: the run ends, in every reading. It binds a value of the
  variant of no case, so the code after it needs no value from it, whatever its type. -/
  | stop
  /-- The verifier rejects. The strict reading ends with the verdict false; the total reading
  sets the verdict false and goes on. It binds the empty tuple. -/
  | reject
  deriving DecidableEq

/-- How a branch reads its subject: a Boolean (two arms, false first), a natural (an arm for
each of 0, 1, …, and the last arm for the rest), a variant (an arm for each case, in which
value 0 is the payload). -/
inductive BranchForm where
  | boolean
  | natural
  | variant

mutual

/-- A statement. Each binds one value of type `type`. -/
inductive Statement where
  | compute (type : Ty) (value : Expression)
  /-- A call of a slot at naturals and values. -/
  | call (type : Ty) (slot : Nat) (naturals : List NatExpr) (arguments : List Nat)
  /-- An operation that the definition leaves unbound. -/
  | op (type : Ty) (key : OperationKey) (statics : StaticArgs) (arguments : List Nat)
  /-- An exit. -/
  | exit (which : Exit)
  | branch (type : Ty) (form : BranchForm) (subject : Nat) (arms : List Body)
  /-- `bound` rounds. In `body` the round is the innermost public natural and value 0 is the
  carried state, of type `state` at the round. The body gives the pair of the state at the next
  round and an item of type `item` at the round. The statement's value is the pair of the last
  state and the sequence of the items. -/
  | loop (type : Ty) (bound : NatExpr) (state : Ty) (initial : Nat) (item : Ty) (body : Body)
  /-- `body` with the operations that the package provides bound to it, from the state
  `state`. The value is the pair of the body's result and the package's last state. -/
  | run (type : Ty) (body : Body) (package : Nat) (naturals : List NatExpr)
      (arguments : List Nat) (state : Nat)

/-- Statements, and the position of the result after them. -/
inductive Body where
  | mk (statements : List Statement) (result : Nat)

end

/-- The type of the value that a statement binds. -/
def Statement.type : Statement → Ty
  | .compute type _ => type
  | .call type _ _ _ => type
  | .op type _ _ _ => type
  | .exit .stop => .variant []
  | .exit .reject => .tuple []
  | .branch type _ _ _ => type
  | .loop type _ _ _ _ _ => type
  | .run type _ _ _ _ _ => type

/-- The values that an arm of a branch has in scope beyond the branch's: the payload of a
variant. -/
def BranchForm.binds : BranchForm → Nat
  | .variant => 1
  | _ => 0

/-! ## Renumbering

Code that is moved into another scope names the values of the scope it came from by other
positions. Under `depth` binders of its own, a position below `depth` is its own and stays. -/

/-- A position under `depth` binders, with the positions beyond them sent through `rename`. -/
def renamePosition (rename : Nat → Nat) (depth position : Nat) : Nat :=
  if position < depth then position else rename (position - depth) + depth

/-- An expression with its positions renamed. -/
def Expression.rename (rename : Nat → Nat) (depth : Nat) : Expression → Expression
  | .function key statics arguments =>
    .function key statics (arguments.map (renamePosition rename depth))
  | .natural value => .natural value
  | .boolean value => .boolean value
  | .bytes value => .bytes value
  | .tuple items => .tuple (items.map (renamePosition rename depth))
  | .project source position => .project (renamePosition rename depth source) position
  | .inject position payload => .inject position (renamePosition rename depth payload)
  | .sequence items => .sequence (items.map (renamePosition rename depth))
  | .recast value => .recast (renamePosition rename depth value)

mutual

/-- A statement with its positions renamed. -/
def Statement.rename (rename : Nat → Nat) (depth : Nat) : Statement → Statement
  | .compute type value => .compute type (value.rename rename depth)
  | .call type slot naturals arguments =>
    .call type slot naturals (arguments.map (renamePosition rename depth))
  | .op type key statics arguments =>
    .op type key statics (arguments.map (renamePosition rename depth))
  | .exit which => .exit which
  | .branch type form subject arms =>
    .branch type form (renamePosition rename depth subject)
      (Body.renameAll rename (depth + form.binds) arms)
  | .loop type bound state initial item body =>
    .loop type bound state (renamePosition rename depth initial) item
      (body.rename rename (depth + 1))
  | .run type body package naturals arguments state =>
    .run type (body.rename rename depth) package naturals
      (arguments.map (renamePosition rename depth)) (renamePosition rename depth state)
termination_by structural statement => statement

/-- Statements in sequence, each under the binders of the ones before it. -/
def Statement.renameAll (rename : Nat → Nat) (depth : Nat) : List Statement → List Statement
  | [] => []
  | statement :: rest =>
    statement.rename rename depth :: Statement.renameAll rename (depth + 1) rest
termination_by structural statements => statements

/-- A body with its positions renamed. -/
def Body.rename (rename : Nat → Nat) (depth : Nat) : Body → Body
  | .mk statements result =>
    .mk (Statement.renameAll rename depth statements)
      (renamePosition rename (depth + statements.length) result)
termination_by structural body => body

/-- The arms of a branch, renamed. -/
def Body.renameAll (rename : Nat → Nat) (depth : Nat) : List Body → List Body
  | [] => []
  | body :: rest => body.rename rename depth :: Body.renameAll rename depth rest
termination_by structural bodies => bodies

end

/-- What a definition, a package and a description share. -/
structure Header where
  /-- The declarations of the primitives, operations and kinds it mentions. -/
  vocabulary : Vocabulary
  /-- Each family of types; bound at linking. -/
  families : List FamilySignature
  /-- The definitions it calls; bound at linking. -/
  slots : List Signature
  /-- The packages it runs bodies under; bound at linking. -/
  packages : List PackageSignature

/-- A definition. The values in scope at the start of `body` are its parameters, the last
one nearest. -/
structure Def extends Header where
  signature : Signature
  body : Body

/-- A package: a state and, for each operation it provides, a body. In the body of an
operation the naturals are the package's and then the operation's, and the families are the
package's and then the operation's: an operation with a family is provided at every type,
and its body names that type (a line that absorbs what is sent writes it in the format of its
type). The values in scope are the package's parameters, the state, and the operation's
arguments; the result is the pair of the new state and the reply. -/
structure Package extends Header where
  signature : PackageSignature
  operations : List Body

end

end Quod.Datum
