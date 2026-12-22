module

public import Quod.Datum.Core
public import Quod.Datum.NatExpr
public import Quod.Datum.Vocabulary

/-!
# Definitions and packages

A definition is first-order code that leaves operations unbound. It is closed over its
callees: a call names a slot of the definition, with the slot's type, and nothing is looked up.

The parameters of a definition are bound at two times. Its families of types and its slots are
bound when it is linked; the types of its slots may mention its families. Its naturals and
its values are bound at each call.

An interface is the operations that code leaves unbound: keys, and parameters of the item
that holds it. A definition that is written once does not know every operation that its
callers' code performs: a check that asks its first oracle through a slot leaves unbound
whatever that slot's filler asks, and under a caller that batches codewords of a kind that
only the caller knows, that is a query of the caller's kind. So the slot's interface names a
parameter, the check's own interface names the same one, and linking binds it to keys. A
parameter has a bound. A hearing uses the same send parameter as the sender. In particular,
a caller cannot supply a send of one kind and a receive of another through that parameter.

A body is a list of statements and the position of its result. Each statement binds one value
with its written type. A value is named by its distance from the use: 0 is the latest.

Rounds are repeated in one of two ways. A loop runs to its bound and gives the sequence of
its rounds' items. A round has two public naturals in scope, the rounds done before it and
the rounds after it, and the items at the round of the sequences that the loop reads: a
sequence of as many items as the loop has rounds is read round by round, each item at the
type that the sequence gives it there, with no function and no condition. A search runs up to its bound and ends at the first round that gives a
result: a retry of a signer whose response may be to give up, a search for a nonce, a draw
that is repeated until it falls in a range. It is a statement of its own and not a loop over
a state that may have ended, though the two give one value: the code that is printed from a
definition does the rounds that the definition says, and a search that succeeds at its third
round does three.

A handle is opaque to code, except to the code that provides its kind. Two expressions are
the provider's own: the name of a handle in scope, a natural (`Expression.handleName`), and
the handle of a kind that a natural in scope names (`Expression.namedHandle`). Only the body
of a package's operation of that kind may write either: the check refuses them at every other
place, with an error of their own, and the interpreter gives a fault at a value of another
form. So a kind is committed by the code of the package that provides it, and every other
body holds only the handles that it was given.

A package may instead hold a kind (`Package.holds`): it says the type of a value that is held
of each handle, the interpreter makes the handles and keeps the values, and the bodies of the
kind neither read a name nor make a handle.

SKELETON: the data is real, and so are its canonical bytes and their reader
(`Quod.Codec.Def`). Code in hand that holds a package that makes handles is checked code, and
a store binds such a package. Whether no body in the reach of code in hand makes a handle is
a condition of its own (`Resolved.makesNoHandle`), which the law of a handle's origin asks
beside the check and which a checked description supplies for its programs
(`Demonstrandum.Provenance.program_makesNoHandle`). What a package that makes handles owes for
the code under it to hold only permitted handles is stated (`Demonstrandum.Provenance.Owes`),
and a run under a package that owes complies (`Demonstrandum.Provenance.runningOwed`). The
library holds a provider of the kinds of fixed vectors (`QuodLibrary.Provider.receiptPackage`).
Owed: the proof of what that provider owes at every count of handles, which the tests prove at
one handle; the law of a handle's origin at code in hand that holds such a package, where what
the package owes is asked of the state that the code starts it from; the printing of the two
expressions, which waits on the printer.
-/

namespace Quod.Datum

@[expose] public section

/-- What a parameter of an interface may be bound to. -/
inductive InterfaceBound where
  /-- Queries of kinds of oracle message, and nothing else. -/
  | queries
  /-- Any local operation, including queries, without public or private communication. -/
  | localOnly
  /-- Sending a value or an oracle message. A coin is never a parameterized send. -/
  | sent
  /-- Any operation. -/
  | any
  deriving DecidableEq

/-- Whether a key is within a bound. -/
def InterfaceBound.admits : InterfaceBound → OperationKey → Bool
  | .any, _ => true
  | .localOnly, k => !Core.isInteraction k
  | .sent, .ofKind _ .send => true
  | .sent, k => k == Core.send.key
  | .queries, .ofKind _ .query => true
  | .queries, _ => false

/-- The two uses of a single binding. The hearing carries no independent choice of keys. -/
inductive InterfaceUse where
  | direct (index : Nat)
  | hear (index : Nat)
  deriving DecidableEq

/-- Resolve the use at the supplied keys. The header checks the binding, and the signature
checks which parameters can be heard. -/
def InterfaceUse.read (bindings : List (List OperationKey)) : InterfaceUse → List OperationKey
  | .direct i => bindings.getD i []
  | .hear i => (bindings.getD i []).filterMap Core.hearing

/-- Only a send parameter has a corresponding hearing at every legal binding. -/
def InterfaceUse.scoped (bounds : List InterfaceBound) : InterfaceUse → Bool
  | .direct i => i < bounds.length
  | .hear i => bounds[i]? == some .sent

/-- An interface: keys, and parameters of the item that holds it, by position. It is read as
a set: the order of its keys and a key that is there twice say nothing. -/
structure Interface where
  keys : List OperationKey
  parameters : List InterfaceUse
  deriving DecidableEq

/-- Keys alone are an interface. -/
instance : Coe (List OperationKey) Interface := ⟨fun keys => ⟨keys, []⟩⟩

/-- An interface at what its item's parameters are bound to: keys alone, each once. -/
def Interface.at (bindings : List (List OperationKey)) (interface : Interface) : Interface :=
  ⟨(interface.keys ++
    (interface.parameters.map (InterfaceUse.read bindings)).flatten).eraseDups, []⟩

/-- Whether an interface of keys alone leaves unbound no more than another. -/
def Interface.within (inner outer : Interface) : Bool :=
  inner.parameters.isEmpty && inner.keys.all outer.keys.contains

/-- The two interfaces together, each key and each parameter once. -/
def Interface.union (first second : Interface) : Interface :=
  ⟨(first.keys ++ second.keys).eraseDups, (first.parameters ++ second.parameters).eraseDups⟩

/-- Whether every parameter use is declared and can be read in this direction. -/
def Interface.wellScoped (bounds : List InterfaceBound) (interface : Interface) : Bool :=
  interface.parameters.all (InterfaceUse.scoped bounds)

/-- The type of a definition, and of a slot for one. Its types are written over the families
of the definition that holds it and over its own naturals. -/
structure Signature where
  naturals : Nat
  parameters : List Ty
  result : Ty
  /-- The operations it leaves unbound. -/
  interface : Interface

/-- The type of a package, and of a slot for one. A package provides keys: which operations
a body under it has bound is known where the body is written. It says as well which kinds of
oracle message the package holds a value for (`Package.holds`), since what a body under it may
do with a handle depends on that. -/
structure PackageSignature where
  naturals : Nat
  parameters : List Ty
  state : Ty
  provides : List OperationKey
  uses : Interface
  /-- The kinds of whose handles the package holds a value each, in the order of `Package.holds`. -/
  holds : List Key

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
  /-- The name of a handle in scope: the natural that names its message. Only the body of a
  package's operation of the handle's kind may read it. -/
  | handleName (handle : Nat)
  /-- The handle of a kind at static arguments that a natural in scope names. The binder's
  type is the handle's type at them, as a function's result is its declared type at its
  static arguments. Only the body of a package's operation of that kind may make one. -/
  | namedHandle (kind : Key) (statics : StaticArgs) (name : Nat)

/-- The two exits of a run. Neither is an operation: no package provides one, and nothing is
answered to one. A run ends at an exit, with the exit as its outcome. An exit binds a value of
the variant of no case, so the code after it needs no value from it, whatever its type. -/
inductive Exit where
  /-- A domain condition failed. The outcome is an error. -/
  | stop
  /-- The verifier rejects. The outcome is a result: the verdict false. -/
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
  | call (type : Ty) (slot : Nat) (naturals : List Size) (arguments : List Nat)
  /-- An operation that the definition leaves unbound. -/
  | op (type : Ty) (key : OperationKey) (statics : StaticArgs) (arguments : List Nat)
  /-- An exit. -/
  | exit (which : Exit)
  | branch (type : Ty) (form : BranchForm) (subject : Nat) (arms : List Body)
  /-- `bound` rounds. In `body` the rounds done are the innermost public natural and the
  rounds after this one the next. `state` is written under the rounds done and the rounds
  left: value 0 of `body` is the carried state, at the rounds done and one more left than
  there are rounds after. The values after it are the items at the round of the sequences at
  the positions `over`, the last nearest; each is a sequence of `bound` items, and an item
  has the type that its sequence gives it. The body gives the pair of the state with one more
  round done and an item of type `item`, which is written as the item of a sequence is. The
  statement's value is the pair of the last state and the sequence of the items. -/
  | loop (type : Ty) (bound : Size) (state : Ty) (initial : Nat) (over : List Nat) (item : Ty)
      (body : Body)
  /-- At most `bound` rounds, with the two public naturals, the carried state and the items
  of the sequences `over` in `body` as in a loop. The body gives a value of the variant of
  the state with one more round done and of `result`: the rounds go on with the first and end
  with the second. The statement's value is of the variant of the state after the last round,
  where no round ended, and of `result`. It gives no sequence of items: the number of its
  rounds is not known from the naturals. -/
  | search (type : Ty) (bound : Size) (state : Ty) (initial : Nat) (over : List Nat)
      (result : Ty) (body : Body)
  /-- `body` with the operations that the package provides bound to it, from the state
  `state`. The value is the pair of the body's result and the package's last state. -/
  | run (type : Ty) (body : Body) (package : Nat) (naturals : List Size)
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
  | .exit _ => .variant []
  | .branch type _ _ _ => type
  | .loop type _ _ _ _ _ _ => type
  | .search type _ _ _ _ _ _ => type
  | .run type _ _ _ _ _ => type

/-- The values that an arm of a branch has in scope beyond the branch's: the payload of a
variant. -/
def BranchForm.binds : BranchForm → Nat
  | .variant => 1
  | _ => 0

/-! ## Renumbering

A computation that is moved into another scope names the values of the scope it came from by
other positions. The new position of a value may not exist: the scope it is moved into may
not hold the value. -/

/-- An expression with each position sent through `rename`. -/
def Expression.rename {m : Type → Type} [Monad m] (rename : Nat → m Nat) :
    Expression → m Expression
  | .function key statics arguments => .function key statics <$> arguments.mapM rename
  | .natural value => pure (.natural value)
  | .boolean value => pure (.boolean value)
  | .bytes value => pure (.bytes value)
  | .tuple items => .tuple <$> items.mapM rename
  | .project source position => (.project · position) <$> rename source
  | .inject position payload => .inject position <$> rename payload
  | .sequence items => .sequence <$> items.mapM rename
  | .handleName handle => .handleName <$> rename handle
  | .namedHandle kind statics name => .namedHandle kind statics <$> rename name

/-- What a definition, a package and a description share. -/
structure Header where
  /-- The declarations of the primitives, operations and kinds it mentions. -/
  vocabulary : Vocabulary
  /-- Each family of types; bound at linking. -/
  families : List FamilySignature
  /-- Each parameter of its interfaces, with its bound; bound at linking, to keys. -/
  interfaces : List InterfaceBound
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
arguments; the result is the pair of the new state and the reply.

A package may *hold* a kind of oracle message: a value for each handle of the kind that is made
under it. The interpreter keeps the values in a table and makes the handles, and gives none to a
body of the package. The body of `receive` or `send` gives the pair of the new state and the value
held of the new handle; the body of `query` has the value held of the handle asked where the
query has the handle, then the index, and gives the new state and the answer. The meaning is
chosen kind by kind: the bodies of a kind that the package provides and does not hold read
the names of handles and make handles themselves. -/
structure Package extends Header where
  naturals : Nat
  parameters : List Ty
  state : Ty
  uses : Interface
  /-- Each operation that it provides, with its body. What a package provides is read off
  this list, so no operation is provided without a body. -/
  operations : List (OperationKey × Body)
  /-- Each kind that it holds, with the type of the value held of a handle of the kind, written
  over the package's static parameters followed by the kind's. -/
  holds : List (Key × Ty) := []

/-- The type of a package: it provides the keys of its operations, and says the kinds that it
holds and not the types held. -/
def Package.signature (package : Package) : PackageSignature :=
  ⟨package.naturals, package.parameters, package.state, package.operations.map (·.1),
    package.uses, package.holds.map (·.1)⟩

/-- The body of an operation that a package provides. -/
def Package.body? (package : Package) (key : OperationKey) : Option Body :=
  (package.operations.find? (·.1 = key)).map (·.2)

/-- The type of the value that a package holds of a handle of a kind; none for a kind that it
does not hold. -/
def Package.held? (package : Package) (kind : Key) : Option Ty :=
  (package.holds.find? (·.1 = kind)).map (·.2)

/-- A package that holds nothing holds no kind. -/
theorem Package.held?_none {package : Package} (none : package.holds = []) (kind : Key) :
    package.held? kind = Option.none := by
  simp only [Package.held?, none, List.find?_nil, Option.map_none]

end

end Quod.Datum
