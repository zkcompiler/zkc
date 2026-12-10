module

public import Quod.Datum.Protocol
public import Quod.Datum.Core

/-!
# What the printer relies on

A checked definition has every position in scope, every binder's type equal as data to the
type that its statement gives at the types of its arguments, and every key declared in scope.
Nothing here is about security: the rules that a route's premise needs hold by the type of the
readable definition on the formal side.

The rules, by what is checked:

- A vocabulary: each list in increasing order of keys, and no key of the core declarations;
  the types of each declaration written over the declaration's own static parameters; what a
  kind of oracle message holds, is asked at and answers is data; no function's result is
  written with a handle. A function is computed in place, with no world: a handle that it
  returned would name a message that nothing sent. A function may return a value of a type
  parameter, which is a handle where the caller's argument held one.
- A definition: every position in scope; every type in scope of the static parameters and of
  the public naturals of its place; each binder's type equal to the type of its statement; a
  function, an operation and a kind in scope (the core's, then the vocabulary's), at static
  arguments of the declared number and arities; an operation in the definition's interface; a
  recast from the type of the value that it names, between two types of one shape
  (`Ty.sameShape`); a call at the slot's signature; no
  call of a function that only a statement may read (`statementOnly`).
- A package: the same of each operation's body, and each provided operation declared.
- A description: the program of each role alone and the decision exist (`project`,
  `decision`), which is the shape of the description (the roles and holders of each block,
  and how many values each block yields) and that a value is used by a role that holds it;
  those rules are the projection's, and are not stated a second time here.
  Beyond them: the same of each action of a step as of a statement of a definition; an
  operation of a step is no operation of an interaction (`Core.isInteraction`), which is
  written as steps; a computation of every role that calls a slot calls one with an empty
  interface, since each role and the decision compute it again and it has to be one value;
  each role's record lists what its steps perform, say and tell; the transcript, the claim
  and the results have the declared types; a call at the called description's signature.

SKELETON: the check of a vocabulary is real; the other three bodies are holes. Owed with
them: the class of a type at each use (a coin of a coin type, a plain message of data), and
the law that the meaning of checked code is not ended by the interpreter's own refusals.
-/

namespace Quod.Datum

@[expose] public section

/-- Why a datum is refused. -/
inductive CheckError where
  | scope (what : String)
  | type (what : String)
  | undeclared (key : Key)
  | order (what : String)
  /-- A role may not do this here. -/
  | role (what : String)
  /-- A key of the core declarations is declared again. -/
  | core (key : Key)
  deriving DecidableEq

/-- Whether keys are in increasing order: each is below the next, so none is there twice. -/
def increasing : List Key → Bool
  | first :: second :: rest => decide (first.code < second.code) && increasing (second :: rest)
  | _ => true

/-- The key of an operation that a vocabulary lists; an operation of a kind is not listed: it
is the kind's. -/
def OperationKey.listed? : OperationKey → Option Key
  | .declared key => some key
  | .ofKind _ _ => none

/-- Whether the declarations of a vocabulary are well formed, whatever their keys: each list
in increasing order of keys, each declaration's types written over its own static
parameters, each kind of data, and no function's result written with a handle. The core
vocabulary is well formed. -/
def Vocabulary.wellFormed (vocabulary : Vocabulary) : Except CheckError Unit := do
  unless increasing (vocabulary.types.map (·.key)) do throw (.order "types")
  unless increasing (vocabulary.functions.map (·.key)) do throw (.order "functions")
  match vocabulary.operations.mapM (·.key.listed?) with
  | some keys => unless increasing keys do throw (.order "operations")
  | none => throw (.order "operations")
  unless increasing (vocabulary.kinds.map (·.key)) do throw (.order "kinds")
  vocabulary.functions.forM fun declaration => do
    unless (declaration.result :: declaration.parameters).all
        (·.wellScoped declaration.statics.naturals (declaration.statics.families.map (·.arity)) 0) do
      throw (.scope "function")
    unless declaration.result.isData fun _ => true do throw (.type "function")
  vocabulary.operations.forM fun declaration =>
    unless (declaration.reply :: declaration.parameters).all
        (·.wellScoped declaration.statics.naturals (declaration.statics.types.map fun _ => 0) 0) do
      throw (.scope "operation")
  vocabulary.kinds.forM fun kind => do
    unless [kind.payload, kind.index, kind.answer].all
        (·.wellScoped kind.statics.naturals (kind.statics.types.map fun _ => 0) 0) do
      throw (.scope "kind")
    unless kind.isData do throw (.type "kind")

/-- Whether a vocabulary is one of a unit: well formed, and with no key of the core
declarations. -/
def Vocabulary.check (vocabulary : Vocabulary) : Except CheckError Unit := do
  vocabulary.wellFormed
  vocabulary.types.forM fun declaration =>
    unless (Core.vocabulary.type? declaration.key).isNone do throw (.core declaration.key)
  vocabulary.functions.forM fun declaration =>
    unless (Core.vocabulary.function? declaration.key).isNone do throw (.core declaration.key)
  vocabulary.operations.forM fun declaration =>
    unless (Core.vocabulary.operation? declaration.key).isNone do
      throw (.core (declaration.key.listed?.getD ⟨0⟩))
  vocabulary.kinds.forM fun kind =>
    unless (Core.vocabulary.kind? kind.key).isNone do throw (.core kind.key)

set_option warn.sorry false in
/-- Whether a definition is one that the printer prints.

HOLE(datum.check.definition): the body. -/
@[no_expose] def Def.check (definition : Def) : Except CheckError Unit := sorry

set_option warn.sorry false in
/-- Whether a package is one that the printer prints.

HOLE(datum.check.package): the body. -/
@[no_expose] def Package.check (package : Package) : Except CheckError Unit := sorry

set_option warn.sorry false in
/-- Whether a description is one whose programs and decision are checked definitions.

HOLE(datum.check.description): the body. -/
@[no_expose] def Description.check (description : Description) : Except CheckError Unit := sorry

end

end Quod.Datum
