module

public import Quod.Datum.Check.Vocabulary
public import Quod.Datum.Resolved

/-!
# The check of code

The check of a body is the typing of its code: it goes through the statements as the
interpreter does, with the written type of each value in scope in place of the value. A
statement is accepted where every position that it names is in scope and its binder's type
is, as data, the type that the statement gives: a declaration's type at the static arguments
of the use (`Ty.instantiate`), a slot's or a package's type at the naturals of the call, the
type of a part of a tuple, the state of a loop at its bound. Two types are compared as they
are written and never by their values: a size is one datum however it was built, so the type
of a use and the type that is written there are one datum where they are one type.

Where a body stands is a *place*: the declarations in scope, how many naturals there are, the
families with their arities and classes, the bounds of the interfaces' parameters, the
signatures of the slots and of the packages, and the kind that the body provides, if any: the
body of a package's operation of a kind that the package does not hold provides that kind, and
no other body provides one.
Beside it the check carries how many public naturals are in scope, the types of the values in
scope with the latest first, and the operations that the code may perform here. That last
one is not the definition's interface: a body under a package may also perform what the
package provides.

The types of the values in scope are written in the scope of the statement that is checked.
A loop and a search add two public naturals, the rounds done and the rounds after, so the
types of the values around them are moved two outward for their bodies (`Ty.lift`). The
state that the rounds carry is written under the rounds done and the rounds left; a round is
given it with one more left than there are rounds after (`Ty.atCarried`) and gives it with
one more done (`Ty.atNext`). The item at the round of a sequence that the rounds read has the
type that the sequence writes for its item: the two naturals that a sequence binds are the
round's.

A rule is here for every refusal of the interpreter that is a fault, and for every value
that an expression makes: a natural binds at the type of naturals alone (a natural below a
bound is a function's work, since no check decides the bound), a written sequence has its
number of items as its length, and a value of a variant names a case that the type has. The
two expressions of a provider stand only where the body provides the kind of the handle
concerned, and are refused elsewhere with an error of their own (`CheckError.provider`): the
name of a handle is a natural, and the handle that a name names is at the binder's type, a
handle type well formed at the place whose kind and static arguments the expression writes,
as a function's application writes its static arguments.

The header and the signature are checked beside the body. A type that they write is well formed,
and each operation that an interface lists and each kind that the signature of a package holds is
declared (`Interface.scoped`, `PackageSignature.scoped`), whether or not the body performs it. An
item that lists an operation with no declaration is refused for the operation, by its key and the
place at which it is listed (`Vocabulary.refusal`). So the check asks for a declaration of
everything that the item mentions, and of the rest of its vocabulary only that it is a vocabulary
(`Def.check_iff`).

A package may hold a kind (`Package.holds`): the interpreter then makes the handles of the kind
and keeps a value for each. The bodies of such a kind have the value held in place of the handle
and give the value held in place of the reply (`Package.shape`), so none is given a handle that
the package made, and none provides the kind. A handle's name is then a place in the package's own
table, and means nothing to any other code. So a handle of a held kind is to be made by the package
that holds the kind alone, and to reach no operation, package, slot, parameter or result outside it.
That is a law of checked code (`Demonstrandum.Provenance.code_holdsApart`), and these rules are
for it.

- No value in scope at a run under the package and no result of the body may hold a handle of a
  held kind (`Place.keepsHandles`), which is read off the types.
- Of the operations around the run the body may perform those alone that are of no held kind and
  take no handle of one: by itself, through a slot or through a parameter of an interface
  (`Place.under`, `Vocabulary.passes`).
- The body names no handle of a held kind, and a package that it runs another body under holds
  those of the held kinds that it serves (`Place.holdsAlone`).
- The package provides no operation that takes a handle of a held kind but the query, and its
  state and what it holds are data (`Package.heldRules`).

A package that holds nothing asks none of these. The rules read the code of a body and the
signatures that it names. The signature of a slot does not show which packages its filler runs
bodies under, so that is asked where the filler is in hand (`Header.fillersApart`).

The check of a definition and of a package is exposed: the formal side proves the law of
checked code by going through the same cases.

The check of code in hand is in a vocabulary, that of the unit that uses the code
(`Resolved.checked`): it holds the vocabulary of every item of the tree, and the types that
an instance supplies are judged in it. It is the one premise of the law of checked code, and
it reads the data alone. Code in hand that holds a package that makes handles is checked code
like any other. Whether no body in the reach of code in hand makes a handle is a condition of
its own (`Resolved.makesNoHandle`), which the law of a handle's origin asks beside the check.
-/

namespace Quod.Datum

@[expose] public section

/-- The types at positions, in order; none where a position is out of scope. -/
def typesAt (context : List Ty) : List Nat → Option (List Ty)
  | [] => some []
  | position :: rest =>
    match context[position]?, typesAt context rest with
    | some type, some others => some (type :: others)
    | _, _ => none

/-- Whether an interface leaves unbound no more than another: its keys are keys of the other
and its parameters are parameters of the other. -/
def Interface.inside (inner outer : Interface) : Bool :=
  inner.keys.all outer.keys.contains && inner.parameters.all outer.parameters.contains

/-- The rules of naturals that a call or a run gives: as many as declared, each in scope. -/
def Place.naturalRules (place : Place) (indices : Nat) (declared : Nat) (sizes : List Size) :
    List (Bool × CheckError) :=
  [(sizes.length == declared, .scope "naturals"),
   (sizes.all (place.sizes indices), .scope "natural")]

/-- Whether an expression that is bound at `type` is one: the rules by its form. -/
def Place.checkExpression (place : Place) (indices : Nat) (context : List Ty) (type : Ty) :
    Expression → Except CheckError Unit
  | .function key statics arguments =>
    match place.vocabulary.functionInScope? key with
    | none => .error (.undeclared key "function")
    | some declaration =>
      firstRefused ([(place.statement || !declaration.statementOnly, .role "statement only")] ++
        place.staticRules indices declaration.statics statics ++
        [(typesAt context arguments == some (declaration.parameters.map
            (Ty.instantiate statics.naturals statics.families)), .type "arguments"),
         (type == Ty.instantiate statics.naturals statics.families declaration.result,
           .type "result")])
  | .natural value =>
    firstRefused [(value.wellScoped place.naturals indices, .scope "natural"),
      (type == .nat, .type "natural")]
  | .boolean _ => firstRefused [(type == .bool, .type "boolean")]
  | .bytes _ => firstRefused [(type == .bytes, .type "bytes")]
  | .tuple items =>
    firstRefused [((typesAt context items).map Ty.tuple == some type, .type "tuple")]
  | .project tuple position =>
    match context[tuple]? with
    | some (.tuple types) => firstRefused [(types[position]? == some type, .type "part")]
    | _ => .error (.type "project")
  | .inject position payload =>
    match type with
    | .variant cases =>
      firstRefused [(context[payload]?.isSome && cases[position]? == context[payload]?,
        .type "case")]
    | _ => .error (.type "inject")
  | .sequence items =>
    match type with
    | .sequence item length =>
      firstRefused [(length == .literal items.length, .type "length"),
        (typesAt context items == some ((List.range items.length).map fun position =>
          item.atRound (.literal position) (.literal (items.length - position - 1))),
          .type "items")]
    | _ => .error (.type "sequence")
  | .handleName handle =>
    match place.provides, context[handle]? with
    | none, _ => .error (.provider "name")
    | some provided, some (.handle kind _ _) =>
      firstRefused [(provided == kind, .provider "name"), (type == .nat, .type "name")]
    | some _, _ => .error (.type "handle name")
  | .namedHandle kind statics name =>
    firstRefused [(place.provides == some kind, .provider "handle"),
      (place.scopes indices (.handle kind statics.naturals statics.families), .scope "handle"),
      (type == .handle kind statics.naturals statics.families, .type "handle"),
      (context[name]? == some .nat, .type "named")]

/-! ## A body under a package that holds a kind -/

/-- Whether an operation takes no handle of the kinds `kinds` as an argument: an operation of a kind
takes data and handles of that kind alone, and a declared operation takes none where no type of a
parameter may hold one, a type parameter counting as one that may unless its class is data. An
operation that is not in scope is counted as taking one. -/
def Vocabulary.takesNone (vocabulary : Vocabulary) (kinds : List Key) (key : OperationKey) : Bool :=
  match key with
  | .ofKind _ _ => true
  | .declared _ =>
    match vocabulary.operationInScope? key with
    | none => false
    | some declaration =>
      !Ty.mayHoldAny (fun position =>
        (declaration.statics.types[position]?.map (·.isData)).getD false) kinds
          declaration.parameters

/-- Whether an operation around a package that holds `kinds` is one that a body under the package
may still perform: it is no operation of a held kind, and it takes no handle of one. -/
def Vocabulary.passes (vocabulary : Vocabulary) (kinds : List Key) (key : OperationKey) : Bool :=
  !(key.kind?.any kinds.contains) && vocabulary.takesNone kinds key

/-- Whether every binding of a parameter of an interface is an operation that makes no handle and
takes none but at a query of its kind: its bound admits queries alone. -/
def InterfaceUse.queriesOnly (bounds : List InterfaceBound) : InterfaceUse → Bool
  | .direct index => bounds[index]? == some .queries
  | .hear _ => false

/-- What a body under a package may perform, where `allowed` is what is allowed around it: what
the package provides, and of what is allowed the operations that pass a package that holds its kinds
(`Vocabulary.passes`). So a body under a package that holds a kind has no maker of a handle of the
kind but the package's own, and gives a handle of the kind to no operation around the package. A
parameter that could be bound to another operation is refused. For a package that holds nothing it
is what is allowed and what the package provides. -/
def Place.under (place : Place) (signature : PackageSignature) (allowed : Interface) : Interface :=
  if signature.holds.isEmpty then ⟨allowed.keys ++ signature.provides, allowed.parameters⟩
  else
    ⟨allowed.keys.filter (place.vocabulary.passes signature.holds) ++ signature.provides,
      allowed.parameters.filter (InterfaceUse.queriesOnly place.interfaces)⟩

/-- Under a package that holds nothing, a body may perform what is allowed around it and what
the package provides. -/
theorem Place.under_none {signature : PackageSignature} (none : signature.holds = [])
    (place : Place) (allowed : Interface) :
    place.under signature allowed =
      ⟨allowed.keys ++ signature.provides, allowed.parameters⟩ := by
  simp only [Place.under, none, List.isEmpty_nil, ↓reduceIte]

/-- Whether no handle of the kinds `holds` comes into a body by a value in scope, at the types
`context`, or leaves it by its result: none of the types may hold one. A family parameter counts
as holding one unless its class is data. Where nothing is held nothing is asked. -/
def Place.keepsHandles (place : Place) (holds : List Key) (context : List Ty) (result : Ty) :
    Bool :=
  holds.isEmpty || (result :: context).all fun type =>
    !type.mayHold (fun position => ((place.classes position).map (·.isData)).getD false) holds

mutual

/-- Whether every package that a statement runs a body under, at any depth, holds those of the kinds
`kinds` that it serves (`PackageSignature.servesApart`). Of a package that is not in scope this says
nothing, since the check of the run refuses it. -/
def Statement.servesApart (packages : List PackageSignature) (kinds : List Key) :
    Statement → Bool
  | .compute .. | .call .. | .op .. | .exit _ => true
  | .branch _ _ _ arms => Body.servesApartAll packages kinds arms
  | .loop _ _ _ _ _ _ body => body.servesApart packages kinds
  | .search _ _ _ _ _ _ body => body.servesApart packages kinds
  | .run _ body package _ _ _ =>
    packages[package]?.all (·.servesApart kinds) && body.servesApart packages kinds

/-- Whether every package that a body runs another under holds those of the kinds that it serves. -/
def Body.servesApart (packages : List PackageSignature) (kinds : List Key) : Body → Bool
  | .mk statements _ => Statement.servesApartAll packages kinds statements

/-- Whether every package that statements run a body under holds those of the kinds that it
serves. -/
def Statement.servesApartAll (packages : List PackageSignature) (kinds : List Key) :
    List Statement → Bool
  | [] => true
  | statement :: rest =>
    statement.servesApart packages kinds && Statement.servesApartAll packages kinds rest

/-- Whether every package that bodies run another under holds those of the kinds that it serves. -/
def Body.servesApartAll (packages : List PackageSignature) (kinds : List Key) :
    List Body → Bool
  | [] => true
  | body :: rest => body.servesApart packages kinds && Body.servesApartAll packages kinds rest

end

/-- Whether a body under a package that holds `holds` meets no other maker of a handle of a held
kind: the place provides none of the kinds, so the body names no handle, and every package that the
body runs another under holds those of the kinds that it serves. Where nothing is held nothing is
asked. -/
def Place.holdsAlone (place : Place) (holds : List Key) (body : Body) : Bool :=
  holds.isEmpty ||
    (!(place.provides.any holds.contains) && body.servesApart place.packages holds)

/-- What the arms of a branch have in scope beyond the branch's, by the form of the branch
and the type of its subject: none where the subject is not of the form, or the arms are not
as many as the form takes. A Boolean takes two arms, a natural one or more, a variant one for
each case, with the case's payload in scope. -/
def BranchForm.payloads (form : BranchForm) (subject : Ty) (arms : Nat) :
    Option (List (Option Ty)) :=
  match form, subject with
  | .boolean, .bool => if arms = 2 then some [none, none] else none
  | .natural, .nat | .natural, .bounded _ =>
    if 0 < arms then some (List.replicate arms none) else none
  | .variant, .variant cases => if arms = cases.length then some (cases.map some) else none
  | _, _ => none

/-- The types of the items at a round of the sequences at positions: each is a sequence of
`bound` items, and its item is read as the sequence writes it. None where a position is out
of scope, holds no sequence, or holds one of another length. -/
def itemsOver (context : List Ty) (bound : Size) : List Nat → Option (List Ty)
  | [] => some []
  | position :: rest =>
    match context[position]?, itemsOver context bound rest with
    | some (.sequence item length), some others =>
      if length = bound then some (item :: others) else none
    | _, _ => none

mutual

/-- Whether a statement is one where it stands. -/
def Place.checkStatement (place : Place) (allowed : Interface) (indices : Nat)
    (context : List Ty) : Statement → Except CheckError Unit
  | .compute type value => place.checkExpression indices context type value
  | .call type slot sizes arguments =>
    match place.slots[slot]? with
    | none => .error (.scope "slot")
    | some signature =>
      firstRefused (place.naturalRules indices signature.naturals sizes ++
        [(typesAt context arguments ==
            some (signature.parameters.map (Ty.instantiate sizes [])), .type "arguments"),
         (type == Ty.instantiate sizes [] signature.result, .type "result"),
         (signature.interface.inside allowed, .role "interface")])
  | .op type key statics arguments =>
    match place.vocabulary.operationInScope? key with
    | none => .error (.undeclared key.declaration "operation")
    | some declaration =>
      firstRefused ([(allowed.keys.contains key, .role "operation")] ++
        place.staticRules indices declaration.statics.signature statics ++
        [(typesAt context arguments == some (declaration.parameters.map
            (Ty.instantiate statics.naturals statics.families)), .type "arguments"),
         (type == Ty.instantiate statics.naturals statics.families declaration.reply,
           .type "reply")])
  | .exit _ => .ok ()
  | .branch type form subject arms =>
    match (context[subject]?).bind (form.payloads · arms.length) with
    | none => .error (.type "branch")
    | some payloads => place.checkArms allowed indices context type arms payloads
  | .loop type bound state initial over item body => do
    firstRefused [(place.sizes indices bound, .scope "bound"),
      (place.scopes (indices + 2) state, .scope "state"),
      (place.scopes (indices + 2) item, .scope "item"),
      (context[initial]? == some (state.atRound (.literal 0) bound), .type "initial"),
      (type == .tuple [state.atRound bound (.literal 0), .sequence item bound], .type "loop")]
    match itemsOver context bound over with
    | none => .error (.type "over")
    | some items => do
      let found ← place.checkBody allowed (indices + 2)
        (state.atCarried :: items.reverse ++ context.map (·.lift 2 0)) body
      firstRefused [(found == .tuple [state.atNext, item], .type "round")]
  | .search type bound state initial over result body => do
    firstRefused [(place.sizes indices bound, .scope "bound"),
      (place.scopes (indices + 2) state, .scope "state"),
      (place.scopes indices result, .scope "result"),
      (context[initial]? == some (state.atRound (.literal 0) bound), .type "initial"),
      (type == .variant [state.atRound bound (.literal 0), result], .type "search")]
    match itemsOver context bound over with
    | none => .error (.type "over")
    | some items => do
      let found ← place.checkBody allowed (indices + 2)
        (state.atCarried :: items.reverse ++ context.map (·.lift 2 0)) body
      firstRefused [(found == .variant [state.atNext, result.lift 2 0], .type "round")]
  | .run type body package sizes arguments state =>
    match place.packages[package]? with
    | none => .error (.scope "package")
    | some signature => do
      firstRefused (place.naturalRules indices signature.naturals sizes ++
        [(typesAt context arguments ==
            some (signature.parameters.map (Ty.instantiate sizes [])), .type "arguments"),
         (context[state]? == some (Ty.instantiate sizes [] signature.state), .type "state"),
         (signature.uses.inside allowed, .role "interface")])
      let result ← place.checkBody (place.under signature allowed) indices context body
      firstRefused [(type == .tuple [result, Ty.instantiate sizes [] signature.state],
          .type "run"),
        (place.keepsHandles signature.holds context result, .role "holds"),
        (place.holdsAlone signature.holds body, .role "serves")]
termination_by structural statement => statement

/-- Whether a body is one where it stands; the type of its result. -/
def Place.checkBody (place : Place) (allowed : Interface) (indices : Nat) (context : List Ty) :
    Body → Except CheckError Ty
  | .mk statements result => place.checkStatements allowed indices context statements result
termination_by structural body => body

/-- Whether statements are ones in order, each with its binder's type written in scope and
its value in scope of the ones after it; the type of the value at the position of the
result. -/
def Place.checkStatements (place : Place) (allowed : Interface) (indices : Nat)
    (context : List Ty) : List Statement → Nat → Except CheckError Ty
  | [], result =>
    match context[result]? with
    | some type => .ok type
    | none => .error (.scope "result")
  | statement :: rest, result => do
    firstRefused [(place.scopes indices statement.type, .scope "type")]
    place.checkStatement allowed indices context statement
    place.checkStatements allowed indices (statement.type :: context) rest result
termination_by structural statements => statements

/-- Whether the arms of a branch are bodies that give `type`, each with its payload in
scope: an arm for each payload. -/
def Place.checkArms (place : Place) (allowed : Interface) (indices : Nat) (context : List Ty)
    (type : Ty) : List Body → List (Option Ty) → Except CheckError Unit
  | [], [] => .ok ()
  | arm :: rest, payload :: payloads => do
    let found ← place.checkBody allowed indices (payload.toList ++ context) arm
    firstRefused [(found == type, .type "arm")]
    place.checkArms allowed indices context type rest payloads
  | _, _ => .error (.type "arms")
termination_by structural arms => arms

end

/-! ## A definition and a package -/

/-- Whether an item with this vocabulary and these parameters of interfaces may write an
interface: each operation that it lists is in scope, and each use of a parameter is of one that
there is and can be read in this direction. -/
def Interface.scoped (vocabulary : Vocabulary) (bounds : List InterfaceBound)
    (interface : Interface) : Bool :=
  interface.keys.all vocabulary.declaresOperation && interface.wellScoped bounds

/-- Whether a signature of a definition or of a slot is written over its own naturals and the
families of what holds it, with an interface that what holds it may write: each operation that the
interface lists is declared, whether or not a body performs it. -/
def Signature.scoped (vocabulary : Vocabulary) (families : List FamilySignature)
    (interfaces : List InterfaceBound) (signature : Signature) : Bool :=
  (signature.result :: signature.parameters).all
      (vocabulary.forms signature.naturals families 0) &&
    signature.interface.scoped vocabulary interfaces

/-- Whether the state and the parameters of a signature of a package are written over its own
naturals and the families of what holds it, and what holds it may write the interface that it
leaves unbound. -/
def PackageSignature.written (vocabulary : Vocabulary) (families : List FamilySignature)
    (interfaces : List InterfaceBound) (signature : PackageSignature) : Bool :=
  (signature.state :: signature.parameters).all
      (vocabulary.forms signature.naturals families 0) &&
    signature.uses.scoped vocabulary interfaces

/-- Whether a signature of a package is written over its own naturals and the families of
what holds it, with each operation that it provides or leaves unbound and each kind that it holds
declared. -/
def PackageSignature.scoped (vocabulary : Vocabulary) (families : List FamilySignature)
    (interfaces : List InterfaceBound) (signature : PackageSignature) : Bool :=
  (signature.state :: signature.parameters).all
      (vocabulary.forms signature.naturals families 0) &&
    (signature.uses.scoped vocabulary interfaces &&
      signature.provides.all vocabulary.declaresOperation &&
      signature.holds.all fun kind => (vocabulary.kind? kind).isSome)

/-- Why an item is refused that lists these operations at a place, where the signature there is not
in scope: the first of them that has no declaration, or, if each has one, what else the signature
writes. -/
def Vocabulary.refusal (vocabulary : Vocabulary) (listed : List OperationKey) (place : String) :
    CheckError :=
  match listed.find? fun key => !vocabulary.declaresOperation key with
  | some key => .undeclared key.declaration place
  | none => .scope place

/-- The operations that the signature of a package lists: those that it leaves unbound, those that
it provides, and the query of each kind that it holds, which has a declaration where the kind has
one. -/
def PackageSignature.listed (signature : PackageSignature) : List OperationKey :=
  signature.uses.keys ++ signature.provides ++ signature.holds.map (.ofKind · .query)

/-- The rules of a header: the signatures of its slots and packages are in scope. -/
def Header.rules (header : Header) : List (Bool × CheckError) :=
  [(header.slots.all (·.scoped header.vocabulary header.families header.interfaces),
     header.vocabulary.refusal (header.slots.flatMap (·.interface.keys)) "slot"),
   (header.packages.all (·.scoped header.vocabulary header.families header.interfaces),
     header.vocabulary.refusal (header.packages.flatMap (·.listed)) "package")]

/-- The place of the body of a definition. It provides no kind. -/
def Def.place (definition : Def) (statement : Bool) : Place :=
  ⟨definition.vocabulary, definition.signature.naturals, definition.families,
    definition.interfaces, definition.slots, definition.packages, statement, none⟩

/-- Whether a definition is one that the printer prints: its vocabulary is one of a unit, the
signatures that it holds are in scope, and its body is one at its parameters, the last
nearest, and gives its result. `statement` says that only a statement reads the definition,
as it does a relation. -/
def Def.check (definition : Def) (statement : Bool := false) : Except CheckError Unit := do
  definition.vocabulary.check
  firstRefused (definition.toHeader.rules ++
    [(definition.signature.scoped definition.vocabulary definition.families definition.interfaces,
      definition.vocabulary.refusal definition.signature.interface.keys "signature")])
  let result ← (definition.place statement).checkBody definition.signature.interface 0
    definition.signature.parameters.reverse definition.body
  firstRefused [(result == definition.signature.result, .type "result")]

/-- A type of a declaration, written over the declaration's own static parameters, in the
body of an operation of a package: the declaration's naturals follow the package's, and its
type parameters the package's families. -/
def Ty.inOperation (naturals families : Nat) (type : Ty) : Ty :=
  type.substitute (fun position => Size.parameter (position + naturals))
    (fun position => some (.parameter (position + families) [])) 0

/-- What the check asks of the body of an operation that a package provides, beside the
package's parameters and its state. -/
structure BodyShape where
  /-- The types of the values in scope after the state. -/
  arguments : List Ty
  /-- The type of the second part of the result, after the new state. -/
  second : Ty
  /-- The kind of oracle message that the body provides, if any. -/
  provides : Option Key

/-- The shape of the body of an operation that a package provides. The body of a declared
operation, or of an operation of a kind that the package does not hold, has the operation's
arguments and gives its reply, and the body of an operation of a kind provides the kind. The
bodies of a kind that the package holds provide none: `query` has the value held of the handle in
place of the handle, and `receive` and `send` give the value held of the new handle in place of
the handle. -/
def Package.shape (package : Package) (declaration : OperationDecl) : BodyShape :=
  let read := Ty.inOperation package.naturals package.families.length
  match declaration.key with
  | .declared _ => ⟨declaration.parameters.map read, read declaration.reply, none⟩
  | .ofKind kind action =>
    match package.held? kind, action with
    | none, _ => ⟨declaration.parameters.map read, read declaration.reply, some kind⟩
    | some held, .query =>
      ⟨held :: (declaration.parameters.drop 1).map read, read declaration.reply, none⟩
    | some held, _ => ⟨declaration.parameters.map read, held, none⟩

/-- The shape of the body of an operation of a package that does not hold the operation's kind:
the operation's arguments and its reply, and the operation's kind provided. -/
theorem Package.shape_unheld {package : Package} {declaration : OperationDecl}
    (unheld : ∀ kind, declaration.key.kind? = some kind → package.held? kind = none) :
    package.shape declaration =
      ⟨declaration.parameters.map (Ty.inOperation package.naturals package.families.length),
        Ty.inOperation package.naturals package.families.length declaration.reply,
        declaration.key.kind?⟩ := by
  unfold Package.shape
  cases key : declaration.key with
  | declared _ => rfl
  | ofKind kind action =>
    have absent := unheld kind (by rw [key]; rfl)
    simp only [absent]
    rfl

/-- The shape of the body of a query of a kind that the package holds: the value held in place
of the handle, the index, and the answer. -/
theorem Package.shape_query {package : Package} {declaration : OperationDecl} {kind : Key}
    {held : Ty} (key : declaration.key = .ofKind kind .query)
    (here : package.held? kind = some held) :
    package.shape declaration =
      ⟨held :: (declaration.parameters.drop 1).map
          (Ty.inOperation package.naturals package.families.length),
        Ty.inOperation package.naturals package.families.length declaration.reply, none⟩ := by
  simp only [Package.shape, key, here]

/-- The shape of the body of a `receive` or a `send` of a kind that the package holds: the
operation's arguments, and the value held of the new handle in place of the handle. -/
theorem Package.shape_maker {package : Package} {declaration : OperationDecl} {kind : Key}
    {action : KindOperation} {held : Ty} (key : declaration.key = .ofKind kind action)
    (maker : action ≠ .query) (here : package.held? kind = some held) :
    package.shape declaration =
      ⟨declaration.parameters.map (Ty.inOperation package.naturals package.families.length),
        held, none⟩ := by
  cases action with
  | query => exact absurd rfl maker
  | send => simp only [Package.shape, key, here]
  | receive => simp only [Package.shape, key, here]

/-- The place of the body of an operation that a package provides: the operation's naturals
follow the package's, and its type parameters the package's families, each with its class.
The body of an operation of a kind that the package does not hold provides that kind; every
other body provides none. -/
def Package.place (package : Package) (declaration : OperationDecl) (statement : Bool) : Place :=
  ⟨package.vocabulary, package.naturals + declaration.statics.naturals,
    package.families ++ declaration.statics.signature.families, package.interfaces,
    package.slots, package.packages, statement, (package.shape declaration).provides⟩

/-- Whether the body of an operation that a package provides is one: at the package's
parameters, its state and the values of the body's shape, it gives the pair of the state and
the second part of the shape, which are the operation's arguments and its reply where the
package does not hold the operation's kind. -/
def Package.checkOperation (package : Package) (statement : Bool)
    (entry : OperationKey × Body) : Except CheckError Unit :=
  match package.vocabulary.operationInScope? entry.1 with
  | none => .error (.undeclared entry.1.declaration "operation")
  | some declaration => do
    let shape := package.shape declaration
    let result ← (package.place declaration statement).checkBody package.uses 0
      (package.parameters ++ package.state :: shape.arguments).reverse entry.2
    firstRefused [(result == .tuple [package.state, shape.second], .type "reply")]

/-- Whether the type of the value that a package holds of a handle of a kind is one: the package's
vocabulary declares the kind, the type is written over the package's static parameters followed by
the kind's, and it is data at their classes, so that no handle is kept in the value. -/
def Package.heldScoped (package : Package) (entry : Key × Ty) : List (Bool × CheckError) :=
  match package.vocabulary.kind? entry.1 with
  | none => [(false, .undeclared entry.1 "held")]
  | some kind =>
    let families := package.families ++ kind.statics.signature.families
    [(package.vocabulary.forms (package.naturals + kind.statics.naturals) families 0 entry.2,
        .scope "held"),
     (entry.2.isData fun position => (families[position]?.map (·.bound.isData)).getD false,
        .role "held")]

/-- The rules of what a package holds: each kind is held once and is queried by a body of the
package; no operation that the package provides takes a handle of a held kind but the query; the
state is data, and so is every value held, at a type in scope (`Package.heldScoped`), so that no
handle is kept in them. A package that holds nothing has no such rule. -/
def Package.heldRules (package : Package) : List (Bool × CheckError) :=
  let kinds := package.holds.map (·.1)
  if package.holds.isEmpty then []
  else
    ([(kinds.Nodup, .order "holds"),
     (package.holds.all fun entry =>
        (package.operations.map (·.1)).contains (.ofKind entry.1 .query), .role "queried"),
     (package.operations.all fun entry => package.vocabulary.takesNone kinds entry.1,
        .role "taken"),
     (package.state.isData fun position =>
        (package.families[position]?.map (·.bound.isData)).getD false, .role "held")] :
        List (Bool × CheckError)) ++ (package.holds.map package.heldScoped).flatten

/-- A package that holds nothing has no rule of what it holds. -/
theorem Package.heldRules_none {package : Package} (none : package.holds = []) :
    package.heldRules = [] := by
  simp only [Package.heldRules, none, List.isEmpty_nil, ↓reduceIte]

/-- Whether a package is one that the printer prints: its vocabulary is one of a unit, the
signatures that it holds are in scope, its own types and what it leaves unbound are, each operation
is provided once, it holds kinds within the rules of what is held, and the body of each operation is
one. An operation that it provides is found declared where the body is checked
(`Package.checkOperation`), and a kind that it holds where the value held is (`Package.heldScoped`),
so the signature of a checked package is in scope too (`Package.scoped_of_check`). -/
def Package.check (package : Package) (statement : Bool := false) : Except CheckError Unit := do
  package.vocabulary.check
  firstRefused (package.toHeader.rules ++
    (package.signature.written package.vocabulary package.families package.interfaces,
       package.vocabulary.refusal package.uses.keys "signature") ::
     ((package.operations.map (·.1)).Nodup, .order "operations") :: package.heldRules)
  package.operations.forM (package.checkOperation statement)

/-! ## Code that makes a handle

The body of a package's operation of a kind may make a handle of that kind from a name
(`Expression.namedHandle`), and no other body may. Code under such a package holds handles
that it was not given, so the law that checked code holds only the handles that it was given
is a law of code in which no body makes one. Whether a body writes the expression is read off
the code: a body that passes its check where it provides no kind writes none
(`Demonstrandum.Provenance.checkBody_makesNoHandle`), so a package that provides no operation
of a kind makes none. A package that holds a kind makes a handle of it at each `receive` and
`send` with no expression for it, since the interpreter makes the handle. Code in hand makes no
handle where no body in its reach makes one and no package in its reach holds a kind
(`Resolved.makesNoHandle`, below the check of code in hand). -/

/-- Whether an expression makes a handle. -/
def Expression.makesHandle : Expression → Bool
  | .namedHandle .. => true
  | _ => false

mutual

/-- Whether a statement makes no handle: no expression in it, in its arms or in its bodies
makes one. -/
def Statement.makesNoHandle : Statement → Bool
  | .compute _ value => !value.makesHandle
  | .call .. | .op .. | .exit _ => true
  | .branch _ _ _ arms => Body.makesNoHandleAll arms
  | .loop _ _ _ _ _ _ body => body.makesNoHandle
  | .search _ _ _ _ _ _ body => body.makesNoHandle
  | .run _ body _ _ _ _ => body.makesNoHandle

/-- Whether a body makes no handle. -/
def Body.makesNoHandle : Body → Bool
  | .mk statements _ => Statement.makesNoHandleAll statements

/-- Whether statements make no handle. -/
def Statement.makesNoHandleAll : List Statement → Bool
  | [] => true
  | statement :: rest => statement.makesNoHandle && Statement.makesNoHandleAll rest

/-- Whether bodies make no handle. -/
def Body.makesNoHandleAll : List Body → Bool
  | [] => true
  | body :: rest => body.makesNoHandle && Body.makesNoHandleAll rest

end

/-- Whether a package makes no handle: it holds no kind, and no body of it makes one. -/
def Package.makesNoHandle (package : Package) : Bool :=
  package.holds.isEmpty && package.operations.all fun entry => entry.2.makesNoHandle

/-! ## Code in hand -/

/-- Whether a check passed. -/
def passed : Except CheckError Unit → Bool
  | .ok _ => true
  | .error _ => false

mutual

/-- Whether a definition in hand is checked code in a vocabulary, that of the unit that uses
it: the vocabulary holds the item's, the item is checked, the instance fits in the
vocabulary, and every filler under it is checked code in the same vocabulary. `statement`
says that only a statement reads the code, and so everything under it.

This is the one premise of the law of checked code. The vocabulary is that of the use: the
types that an instance supplies are judged in it, and the meaning of the code is read in an
interpretation of it. -/
def Resolved.checked (vocabulary : Vocabulary) (statement : Bool := false) : Resolved → Bool
  | .mk code naturals families interfaces slots packages =>
    vocabulary.holds code.vocabulary && passed (code.check statement) &&
      code.toHeader.fits vocabulary naturals families interfaces slots packages &&
      checkedAll vocabulary statement slots && checkedPackages vocabulary statement packages

/-- Whether a package in hand is checked code in a vocabulary. A package whose bodies make
handles is checked code where it passes its check; whether it makes none is a condition of its
own (`ResolvedPackage.makesNoHandle`). -/
def ResolvedPackage.checked (vocabulary : Vocabulary) (statement : Bool := false) :
    ResolvedPackage → Bool
  | .mk code naturals families interfaces slots packages =>
    vocabulary.holds code.vocabulary && passed (code.check statement) &&
      code.toHeader.fits vocabulary naturals families interfaces slots packages &&
      checkedAll vocabulary statement slots && checkedPackages vocabulary statement packages

/-- Whether every filler of a list of slots is checked code. -/
def checkedAll (vocabulary : Vocabulary) (statement : Bool) :
    List (Resolved × List Size) → Bool
  | [] => true
  | (filler, _) :: rest =>
    filler.checked vocabulary statement && checkedAll vocabulary statement rest

/-- Whether every filler of a list of packages is checked code. -/
def checkedPackages (vocabulary : Vocabulary) (statement : Bool) :
    List (ResolvedPackage × List Size) → Bool
  | [] => true
  | (filler, _) :: rest =>
    filler.checked vocabulary statement && checkedPackages vocabulary statement rest

end

/-! ## Code in hand that makes no handle

Whether a body in the reach of code in hand makes a handle is read off the data, over the whole
tree: the definition, the fillers of its slots and its packages, and theirs. It is no part of
the check of code in hand: a package that makes handles is checked code, and so is code that
holds it. The law of a handle's origin asks it beside the check. -/

mutual

/-- Whether code in hand makes no handle: the body of its definition makes none, and neither
does any filler of its slots or of its packages. -/
def Resolved.makesNoHandle : Resolved → Bool
  | .mk code _ _ _ slots packages =>
    code.body.makesNoHandle && fillersMakeNoHandle slots && packagesMakeNoHandle packages

/-- Whether a package in hand makes no handle: it holds no kind, no body of its operations
makes a handle, and no filler of its slots or of its packages does. -/
def ResolvedPackage.makesNoHandle : ResolvedPackage → Bool
  | .mk code _ _ _ slots packages =>
    code.makesNoHandle && fillersMakeNoHandle slots && packagesMakeNoHandle packages

/-- Whether no filler of a list of slots makes a handle. -/
def fillersMakeNoHandle : List (Resolved × List Size) → Bool
  | [] => true
  | (filler, _) :: rest => filler.makesNoHandle && fillersMakeNoHandle rest

/-- Whether no filler of a list of packages makes a handle. -/
def packagesMakeNoHandle : List (ResolvedPackage × List Size) → Bool
  | [] => true
  | (filler, _) :: rest => filler.makesNoHandle && packagesMakeNoHandle rest

end

mutual

/-- Whether no package in the reach of code in hand provides an operation of a kind. -/
def Resolved.providesNoKind : Resolved → Bool
  | .mk _ _ _ _ slots packages => fillersProvideNoKind slots && packagesProvideNoKind packages

/-- Whether a package in hand provides no operation of a kind, and no package in the reach of
its fillers does. -/
def ResolvedPackage.providesNoKind : ResolvedPackage → Bool
  | .mk code _ _ _ slots packages =>
    code.operations.all (·.1.kind?.isNone) && fillersProvideNoKind slots &&
      packagesProvideNoKind packages

/-- Whether no package in the reach of the fillers of a list of slots provides an operation of
a kind. -/
def fillersProvideNoKind : List (Resolved × List Size) → Bool
  | [] => true
  | (filler, _) :: rest => filler.providesNoKind && fillersProvideNoKind rest

/-- Whether no package in the reach of the fillers of a list of packages provides an operation
of a kind. -/
def packagesProvideNoKind : List (ResolvedPackage × List Size) → Bool
  | [] => true
  | (filler, _) :: rest => filler.providesNoKind && packagesProvideNoKind rest

end

theorem fillersMakeNoHandle_iff {fillers : List (Resolved × List Size)} :
    fillersMakeNoHandle fillers = true ↔ ∀ entry ∈ fillers, entry.1.makesNoHandle = true := by
  induction fillers with
  | nil => simp [fillersMakeNoHandle]
  | cons first rest ih =>
    obtain ⟨filler, leading⟩ := first
    simp [fillersMakeNoHandle, ih]

theorem packagesMakeNoHandle_iff {fillers : List (ResolvedPackage × List Size)} :
    packagesMakeNoHandle fillers = true ↔ ∀ entry ∈ fillers, entry.1.makesNoHandle = true := by
  induction fillers with
  | nil => simp [packagesMakeNoHandle]
  | cons first rest ih =>
    obtain ⟨filler, leading⟩ := first
    simp [packagesMakeNoHandle, ih]

theorem checkedAll_iff {vocabulary : Vocabulary} {statement : Bool}
    {fillers : List (Resolved × List Size)} :
    checkedAll vocabulary statement fillers = true ↔
      ∀ entry ∈ fillers, entry.1.checked vocabulary statement = true := by
  induction fillers with
  | nil => simp [checkedAll]
  | cons first rest ih =>
    obtain ⟨filler, leading⟩ := first
    simp [checkedAll, ih]

/-! ## What the code check entails -/

variable {vocabulary : Vocabulary} {statement : Bool}

mutual

/-- Checking code also checks the bindings of every instance below it. -/
theorem Resolved.linked_of_checked : (code : Resolved) →
    code.checked vocabulary statement = true → code.linked vocabulary = true
  | .mk _ _ _ _ slots packages, checked => by
    simp only [Resolved.checked, Bool.and_eq_true] at checked
    simp only [Resolved.linked, Bool.and_eq_true]
    exact ⟨⟨checked.1.1.2, linkedAll_of_checked slots checked.1.2⟩,
      linkedPackages_of_checked packages checked.2⟩
termination_by structural code => code

theorem ResolvedPackage.linked_of_checked : (code : ResolvedPackage) →
    code.checked vocabulary statement = true → code.linked vocabulary = true
  | .mk _ _ _ _ slots packages, checked => by
    simp only [ResolvedPackage.checked, Bool.and_eq_true] at checked
    simp only [ResolvedPackage.linked, Bool.and_eq_true]
    exact ⟨⟨checked.1.1.2, linkedAll_of_checked slots checked.1.2⟩,
      linkedPackages_of_checked packages checked.2⟩
termination_by structural code => code

theorem linkedAll_of_checked : (slots : List (Resolved × List Size)) →
    checkedAll vocabulary statement slots = true → linkedAll vocabulary slots = true
  | [], _ => rfl
  | (first, _) :: rest, checked => by
    simp only [checkedAll, Bool.and_eq_true] at checked
    simp only [linkedAll, Bool.and_eq_true]
    exact ⟨first.linked_of_checked checked.1, linkedAll_of_checked rest checked.2⟩
termination_by structural slots => slots

theorem linkedPackages_of_checked : (packages : List (ResolvedPackage × List Size)) →
    checkedPackages vocabulary statement packages = true → linkedPackages vocabulary packages = true
  | [], _ => rfl
  | (first, _) :: rest, checked => by
    simp only [checkedPackages, Bool.and_eq_true] at checked
    simp only [linkedPackages, Bool.and_eq_true]
    exact ⟨first.linked_of_checked checked.1, linkedPackages_of_checked rest checked.2⟩
termination_by structural packages => packages

end

end

end Quod.Datum
