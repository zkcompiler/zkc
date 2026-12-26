module

public import Quod.Datum.Def

/-!
# What data mentions

An item mentions what its header, its signature and its code write by key: a type or a kind in a
written type, a function, an operation or a kind in an expression or a statement, and the
operations and kinds that an interface or the signature of a package lists. What an instance
supplies is not the item's: a type that fills a family is judged in the vocabulary of the use.

The check asks that what is mentioned is declared. Where something is not, it names one such mention
and the place that has it (`Quod.Datum.Vocabulary.refusal`), in the order in which it reads the
places. The least vocabulary of an item is computed from what it mentions (`Quod.Datum.Least`).
-/

namespace Quod.Datum

@[expose] public section

/-! ## What data mentions -/

/-- A mention of a declaration, by the list of a vocabulary that declares it and its key. -/
inductive Mention where
  | type (key : Key)
  | function (key : Key)
  | operation (key : OperationKey)
  | kind (key : Key)
  deriving DecidableEq

mutual

/-- What a written type mentions: primitive types, and the kinds of handles. -/
def Ty.mentions : Ty → List Mention
  | .bool | .nat | .bytes | .bounded _ | .parameter _ _ => []
  | .primitive key => [.type key]
  | .sequence item _ => item.mentions
  | .tuple items | .variant items => Ty.mentionsAll items
  | .handle kind _ types => .kind kind :: Ty.mentionsAll types
termination_by structural type => type

/-- What the types of a list mention. -/
def Ty.mentionsAll : List Ty → List Mention
  | [] => []
  | type :: rest => type.mentions ++ Ty.mentionsAll rest
termination_by structural types => types

end

/-- What static arguments mention, in their types. -/
def StaticArgs.mentions (statics : StaticArgs) : List Mention := Ty.mentionsAll statics.families

/-- What an operation is a mention of: itself, or its kind. -/
def OperationKey.mention : OperationKey → Mention
  | .declared key => .operation (.declared key)
  | .ofKind kind _ => .kind kind

/-- What an interface mentions: the operations that it lists. -/
def Interface.mentions (interface : Interface) : List Mention :=
  interface.keys.map OperationKey.mention

/-- What the signature of a definition mentions. -/
def Signature.mentions (signature : Signature) : List Mention :=
  Ty.mentionsAll (signature.result :: signature.parameters) ++ signature.interface.mentions

/-- What the signature of a package mentions. -/
def PackageSignature.mentions (signature : PackageSignature) : List Mention :=
  Ty.mentionsAll (signature.state :: signature.parameters) ++
    signature.provides.map OperationKey.mention ++ signature.uses.mentions ++
    signature.holds.map .kind

/-- What an expression mentions. -/
def Expression.mentions : Expression → List Mention
  | .function key statics _ => .function key :: statics.mentions
  | .namedHandle kind statics _ => .kind kind :: statics.mentions
  | .natural _ | .boolean _ | .bytes _ | .tuple _ | .project _ _ | .inject _ _ | .sequence _
  | .handleName _ => []

mutual

/-- What a statement mentions, in the code inside it too. -/
def Statement.mentions : Statement → List Mention
  | .compute type value => type.mentions ++ value.mentions
  | .call type _ _ _ => type.mentions
  | .op type key statics _ => key.mention :: type.mentions ++ statics.mentions
  | .exit _ => []
  | .branch type _ _ arms => type.mentions ++ Body.mentionsAll arms
  | .loop type _ state _ _ item body => Ty.mentionsAll [type, state, item] ++ body.mentions
  | .search type _ state _ _ result body => Ty.mentionsAll [type, state, result] ++ body.mentions
  | .run type body _ _ _ _ => type.mentions ++ body.mentions
termination_by structural statement => statement

/-- What a body mentions. -/
def Body.mentions : Body → List Mention
  | .mk statements _ => Statement.mentionsAll statements
termination_by structural body => body

/-- What statements mention. -/
def Statement.mentionsAll : List Statement → List Mention
  | [] => []
  | statement :: rest => statement.mentions ++ Statement.mentionsAll rest
termination_by structural statements => statements

/-- What bodies mention. -/
def Body.mentionsAll : List Body → List Mention
  | [] => []
  | body :: rest => body.mentions ++ Body.mentionsAll rest
termination_by structural bodies => bodies

end

/-- What the slots and the packages of a header mention. -/
def Header.mentions (header : Header) : List Mention :=
  header.slots.flatMap Signature.mentions ++ header.packages.flatMap PackageSignature.mentions

/-- What a definition mentions. -/
def Def.mentions (definition : Def) : List Mention :=
  definition.toHeader.mentions ++ definition.signature.mentions ++ definition.body.mentions

/-- What a package mentions. -/
def Package.mentions (package : Package) : List Mention :=
  package.toHeader.mentions ++ package.signature.mentions ++
    Body.mentionsAll (package.operations.map (·.2)) ++ Ty.mentionsAll (package.holds.map (·.2))

/-! ## What a declaration mentions -/

/-- What a declaration of a function mentions. -/
def FunctionDecl.mentions (declaration : FunctionDecl) : List Mention :=
  Ty.mentionsAll (declaration.result :: declaration.parameters)

/-- What a declaration of an operation mentions. -/
def OperationDecl.mentions (declaration : OperationDecl) : List Mention :=
  Ty.mentionsAll (declaration.reply :: declaration.parameters)

/-- What a kind of oracle message mentions: the function that reads it, and its types. -/
def KindDecl.mentions (kind : KindDecl) : List Mention :=
  .function kind.read :: kind.readArgs.mentions ++
    Ty.mentionsAll [kind.payload, kind.index, kind.answer]

end

end Quod.Datum
