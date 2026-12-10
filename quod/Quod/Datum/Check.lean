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

- A vocabulary: each list in increasing order of keys, and no key of the core declarations.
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

SKELETON: the signatures are real; the four bodies are holes.
-/

namespace Quod.Datum

public section

/-- Why a datum is refused. -/
inductive CheckError where
  | scope (what : String)
  | type (what : String)
  | undeclared (key : Key)
  | order (what : String)
  /-- A role may not do this here. -/
  | role (what : String)

set_option warn.sorry false in
/-- Whether a vocabulary is one of a unit.

HOLE(datum.check.vocabulary): the body. -/
def Vocabulary.check (vocabulary : Vocabulary) : Except CheckError Unit := sorry

set_option warn.sorry false in
/-- Whether a definition is one that the printer prints.

HOLE(datum.check.definition): the body. -/
def Def.check (definition : Def) : Except CheckError Unit := sorry

set_option warn.sorry false in
/-- Whether a package is one that the printer prints.

HOLE(datum.check.package): the body. -/
def Package.check (package : Package) : Except CheckError Unit := sorry

set_option warn.sorry false in
/-- Whether a description is one whose programs and decision are checked definitions.

HOLE(datum.check.description): the body. -/
def Description.check (description : Description) : Except CheckError Unit := sorry

end

end Quod.Datum
