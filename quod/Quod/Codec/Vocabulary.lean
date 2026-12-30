module

public import Quod.Datum.Vocabulary
public import Quod.Codec.Ty

/-!
# The canonical bytes of declarations

The declarations that a definition holds, as bytes: the classes of type parameters, static
signatures and arguments, primitive types, functions, operations and kinds of oracle message,
the names of operations, and a vocabulary. A constructor is written as its tag, then its
fields in order; a structure as its fields in order; a list as its count, then its items.
Each is read back from its bytes (`Vocabulary.read_write` and the laws before it).
-/

namespace Quod.Datum

open Bytes

@[expose] public section

/-! ## Writing -/

/-- The pieces of the class of a type parameter. -/
def TypeClass.pieces : TypeClass → Pieces
  | .any => .natural 0
  | .data => .natural 1
  | .coin => .natural 2

/-- The canonical bytes of the class of a type parameter. -/
abbrev TypeClass.write (bound : TypeClass) : List UInt8 := bound.pieces.write

/-- The pieces of a family among the static parameters of a declaration. -/
def FamilySignature.pieces (family : FamilySignature) : Pieces :=
  .natural family.arity ++ family.bound.pieces

/-- The canonical bytes of a family among the static parameters of a declaration. -/
abbrev FamilySignature.write (family : FamilySignature) : List UInt8 := family.pieces.write

/-- The pieces of the static parameters of a declaration. -/
def StaticSignature.pieces (statics : StaticSignature) : Pieces :=
  .natural statics.naturals ++ .listOf FamilySignature.pieces statics.families

/-- The canonical bytes of the static parameters of a declaration. -/
abbrev StaticSignature.write (statics : StaticSignature) : List UInt8 := statics.pieces.write

/-- The pieces of the static parameters of an operation or a kind. -/
def OperationStatics.pieces (statics : OperationStatics) : Pieces :=
  .natural statics.naturals ++ .listOf TypeClass.pieces statics.types

/-- The canonical bytes of the static parameters of an operation or a kind. -/
abbrev OperationStatics.write (statics : OperationStatics) : List UInt8 := statics.pieces.write

/-- The pieces of static arguments at a use. -/
def StaticArgs.pieces (statics : StaticArgs) : Pieces :=
  .listOf Size.pieces statics.naturals ++ .listOf Ty.pieces statics.families

/-- The canonical bytes of static arguments at a use. -/
abbrev StaticArgs.write (statics : StaticArgs) : List UInt8 := statics.pieces.write

/-- The pieces of a primitive type. -/
def TypeDecl.pieces (declaration : TypeDecl) : Pieces :=
  declaration.key.pieces ++ .bool declaration.coin

/-- The canonical bytes of a primitive type. -/
abbrev TypeDecl.write (declaration : TypeDecl) : List UInt8 := declaration.pieces.write

/-- The pieces of a primitive function. -/
def FunctionDecl.pieces (declaration : FunctionDecl) : Pieces :=
  declaration.key.pieces ++ declaration.statics.pieces ++
    .listOf Ty.pieces declaration.parameters ++ declaration.result.pieces ++
    .bool declaration.guarded ++ .bool declaration.statementOnly

/-- The canonical bytes of a primitive function. -/
abbrev FunctionDecl.write (declaration : FunctionDecl) : List UInt8 := declaration.pieces.write

/-- The pieces of an operation of a kind. -/
def KindOperation.pieces : KindOperation → Pieces
  | .send => .natural 0
  | .receive => .natural 1
  | .query => .natural 2

/-- The canonical bytes of an operation of a kind. -/
abbrev KindOperation.write (operation : KindOperation) : List UInt8 := operation.pieces.write

/-- The pieces of the name of an operation. -/
def OperationKey.pieces : OperationKey → Pieces
  | .declared key => .natural 0 ++ key.pieces
  | .ofKind kind operation => .natural 1 ++ kind.pieces ++ operation.pieces

/-- The canonical bytes of the name of an operation. -/
abbrev OperationKey.write (key : OperationKey) : List UInt8 := key.pieces.write

/-- The pieces of an operation. -/
def OperationDecl.pieces (declaration : OperationDecl) : Pieces :=
  declaration.key.pieces ++ declaration.statics.pieces ++
    .listOf Ty.pieces declaration.parameters ++ declaration.reply.pieces

/-- The canonical bytes of an operation. -/
abbrev OperationDecl.write (declaration : OperationDecl) : List UInt8 := declaration.pieces.write

/-- The pieces of a kind of oracle message. -/
def KindDecl.pieces (kind : KindDecl) : Pieces :=
  kind.key.pieces ++ kind.statics.pieces ++ kind.payload.pieces ++ kind.index.pieces ++
    kind.answer.pieces ++ kind.read.pieces ++ kind.readArgs.pieces

/-- The canonical bytes of a kind of oracle message. -/
abbrev KindDecl.write (kind : KindDecl) : List UInt8 := kind.pieces.write

/-- The pieces of a vocabulary: its four lists in order. -/
def Vocabulary.pieces (vocabulary : Vocabulary) : Pieces :=
  .listOf TypeDecl.pieces vocabulary.types ++ .listOf FunctionDecl.pieces vocabulary.functions ++
    .listOf OperationDecl.pieces vocabulary.operations ++ .listOf KindDecl.pieces vocabulary.kinds

/-- The canonical bytes of a vocabulary: its four lists in order. -/
abbrev Vocabulary.write (vocabulary : Vocabulary) : List UInt8 := vocabulary.pieces.write

/-! ## Reading -/

/-- The class of a type parameter. -/
def TypeClass.read : Reader TypeClass := do
  match ← natural with
  | 0 => return .any
  | 1 => return .data
  | 2 => return .coin
  | tag => throw (.unknownTag "class of a type" tag)

/-- A family among the static parameters of a declaration. -/
def FamilySignature.read : Reader FamilySignature := do
  let arity ← natural
  return ⟨arity, ← TypeClass.read⟩

/-- The static parameters of a declaration. -/
def StaticSignature.read : Reader StaticSignature := do
  let naturals ← natural
  return ⟨naturals, ← list FamilySignature.read⟩

/-- The static parameters of an operation or a kind. -/
def OperationStatics.read : Reader OperationStatics := do
  let naturals ← natural
  return ⟨naturals, ← list TypeClass.read⟩

/-- Static arguments at a use. -/
def StaticArgs.read : Reader StaticArgs := do
  let naturals ← list Size.read
  return ⟨naturals, ← list Ty.read⟩

/-- A primitive type. -/
def TypeDecl.read : Reader TypeDecl := do
  let key ← Key.read
  return ⟨key, ← boolean⟩

/-- A primitive function. -/
def FunctionDecl.read : Reader FunctionDecl := do
  let key ← Key.read
  let statics ← StaticSignature.read
  let parameters ← list Ty.read
  let result ← Ty.read
  let guarded ← boolean
  return ⟨key, statics, parameters, result, guarded, ← boolean⟩

/-- An operation of a kind. -/
def KindOperation.read : Reader KindOperation := do
  match ← natural with
  | 0 => return .send
  | 1 => return .receive
  | 2 => return .query
  | tag => throw (.unknownTag "operation of a kind" tag)

/-- The name of an operation. -/
def OperationKey.read : Reader OperationKey := do
  match ← natural with
  | 0 => .declared <$> Key.read
  | 1 => do
    let kind ← Key.read
    return .ofKind kind (← KindOperation.read)
  | tag => throw (.unknownTag "name of an operation" tag)

/-- An operation. -/
def OperationDecl.read : Reader OperationDecl := do
  let key ← OperationKey.read
  let statics ← OperationStatics.read
  let parameters ← list Ty.read
  return ⟨key, statics, parameters, ← Ty.read⟩

/-- A kind of oracle message. (The name `read` is the kind's field: the key of its reader.) -/
def KindDecl.readKind : Reader KindDecl := do
  let key ← Key.read
  let statics ← OperationStatics.read
  let payload ← Ty.read
  let index ← Ty.read
  let answer ← Ty.read
  let read ← Key.read
  return ⟨key, statics, payload, index, answer, read, ← StaticArgs.read⟩

/-- A vocabulary. -/
def Vocabulary.read : Reader Vocabulary := do
  let types ← list TypeDecl.read
  let functions ← list FunctionDecl.read
  let operations ← list OperationDecl.read
  return ⟨types, functions, operations, ← list KindDecl.readKind⟩

end

/-! ## The bytes read back -/

public section

theorem TypeClass.write_ne_nil (bound : TypeClass) : bound.write ≠ [] := by
  cases bound <;> simp [TypeClass.write, TypeClass.pieces, Pieces.writes, writeNatural_ne_nil]

theorem TypeClass.read_write : ReadsBack TypeClass.read TypeClass.write := by
  intro bound rest
  cases bound <;> simp [TypeClass.read, TypeClass.write, TypeClass.pieces, Pieces.writes,
    StateT.run_bind, natural_write, ok_bind]
    <;> rfl

theorem FamilySignature.write_ne_nil (family : FamilySignature) : family.write ≠ [] := by
  simp [FamilySignature.write, FamilySignature.pieces, Pieces.writes, writeNatural_ne_nil]

theorem FamilySignature.read_write : ReadsBack FamilySignature.read FamilySignature.write := by
  intro family rest
  simp [FamilySignature.read, FamilySignature.write, FamilySignature.pieces, Pieces.writes,
    StateT.run_bind, natural_write, ok_bind, TypeClass.read_write]
  rfl

theorem StaticSignature.read_write : ReadsBack StaticSignature.read StaticSignature.write := by
  intro statics rest
  simp [StaticSignature.read, StaticSignature.write, StaticSignature.pieces, Pieces.writes,
    StateT.run_bind, natural_write, ok_bind,
    list_readsBack FamilySignature.read_write FamilySignature.write_ne_nil]
  rfl

theorem OperationStatics.read_write : ReadsBack OperationStatics.read OperationStatics.write := by
  intro statics rest
  simp [OperationStatics.read, OperationStatics.write, OperationStatics.pieces, Pieces.writes,
    StateT.run_bind, natural_write, ok_bind,
    list_readsBack TypeClass.read_write TypeClass.write_ne_nil]
  rfl

theorem StaticArgs.read_write : ReadsBack StaticArgs.read StaticArgs.write := by
  intro statics rest
  simp [StaticArgs.read, StaticArgs.write, StaticArgs.pieces, Pieces.writes, StateT.run_bind,
    ok_bind, list_readsBack Size.read_write Size.write_ne_nil,
    list_readsBack Ty.read_write Ty.write_ne_nil]
  rfl

theorem TypeDecl.write_ne_nil (declaration : TypeDecl) : declaration.write ≠ [] := by
  simp [TypeDecl.write, TypeDecl.pieces, Pieces.writes, Key.write_ne_nil]

theorem TypeDecl.read_write : ReadsBack TypeDecl.read TypeDecl.write := by
  intro declaration rest
  simp [TypeDecl.read, TypeDecl.write, TypeDecl.pieces, Pieces.writes, StateT.run_bind, ok_bind,
    Key.read_write, boolean_readsBack]
  rfl

theorem FunctionDecl.write_ne_nil (declaration : FunctionDecl) : declaration.write ≠ [] := by
  simp [FunctionDecl.write, FunctionDecl.pieces, Pieces.writes, Key.write_ne_nil]

theorem FunctionDecl.read_write : ReadsBack FunctionDecl.read FunctionDecl.write := by
  intro declaration rest
  simp [FunctionDecl.read, FunctionDecl.write, FunctionDecl.pieces, Pieces.writes, StateT.run_bind,
    ok_bind, Key.read_write, StaticSignature.read_write,
    list_readsBack Ty.read_write Ty.write_ne_nil, Ty.read_write, boolean_readsBack]
  rfl

theorem KindOperation.read_write : ReadsBack KindOperation.read KindOperation.write := by
  intro operation rest
  cases operation <;>
    simp [KindOperation.read, KindOperation.write, KindOperation.pieces, Pieces.writes,
      StateT.run_bind, natural_write, ok_bind] <;> rfl

theorem OperationKey.write_ne_nil (key : OperationKey) : key.write ≠ [] := by
  cases key <;> simp [OperationKey.write, OperationKey.pieces, Pieces.writes, writeNatural_ne_nil]

theorem OperationKey.read_write : ReadsBack OperationKey.read OperationKey.write := by
  intro key rest
  cases key <;>
    simp [OperationKey.read, OperationKey.write, OperationKey.pieces, Pieces.writes,
      StateT.run_bind, natural_write, ok_bind, Key.read_write, KindOperation.read_write,
      StateT.run_map, map_ok] <;> rfl

theorem OperationDecl.write_ne_nil (declaration : OperationDecl) : declaration.write ≠ [] := by
  simp [OperationDecl.write, OperationDecl.pieces, Pieces.writes, OperationKey.write_ne_nil]

theorem OperationDecl.read_write : ReadsBack OperationDecl.read OperationDecl.write := by
  intro declaration rest
  simp [OperationDecl.read, OperationDecl.write, OperationDecl.pieces, Pieces.writes,
    StateT.run_bind, ok_bind, OperationKey.read_write, OperationStatics.read_write,
    list_readsBack Ty.read_write Ty.write_ne_nil, Ty.read_write]
  rfl

theorem KindDecl.write_ne_nil (kind : KindDecl) : kind.write ≠ [] := by
  simp [KindDecl.write, KindDecl.pieces, Pieces.writes, Key.write_ne_nil]

theorem KindDecl.read_write : ReadsBack KindDecl.readKind KindDecl.write := by
  intro kind rest
  simp [KindDecl.readKind, KindDecl.write, KindDecl.pieces, Pieces.writes, StateT.run_bind, ok_bind,
    Key.read_write, OperationStatics.read_write, Ty.read_write, StaticArgs.read_write]
  rfl

theorem Vocabulary.read_write : ReadsBack Vocabulary.read Vocabulary.write := by
  intro vocabulary rest
  simp [Vocabulary.read, Vocabulary.write, Vocabulary.pieces, Pieces.writes, StateT.run_bind,
    ok_bind, list_readsBack TypeDecl.read_write TypeDecl.write_ne_nil,
    list_readsBack FunctionDecl.read_write FunctionDecl.write_ne_nil,
    list_readsBack OperationDecl.read_write OperationDecl.write_ne_nil,
    list_readsBack KindDecl.read_write KindDecl.write_ne_nil]
  rfl

end

end Quod.Datum
