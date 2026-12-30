module

public import Quod.Datum.Def
public import Quod.Codec.NatExpr
public import Quod.Codec.Vocabulary

/-!
# The canonical bytes of a definition and of a package

A definition as bytes: its header (the vocabulary, the families, the bounds of its interfaces'
parameters, the signatures of its slots and of its packages), its signature and its body. A
package as bytes: its header, its naturals, parameters, state and interface of uses, each
operation that it provides with its body, and each kind that it holds with the type held. A
constructor is written as its tag, then its fields in order; a structure as its fields in order;
a list as its count, then its items. Each is read back from its bytes (`Def.read_write`,
`Package.read_write` and the laws before them), so two definitions with the same bytes are the
same definition.
-/

namespace Quod.Datum

open Bytes

@[expose] public section

/-! ## Writing -/

/-- The pieces of the bound of a parameter of an interface. -/
def InterfaceBound.pieces : InterfaceBound → Pieces
  | .queries => .natural 0
  | .localOnly => .natural 1
  | .sent => .natural 2
  | .any => .natural 3

/-- The canonical bytes of the bound of a parameter of an interface. -/
abbrev InterfaceBound.write (bound : InterfaceBound) : List UInt8 := bound.pieces.write

/-- The pieces of a use of a parameter of an interface. -/
def InterfaceUse.pieces : InterfaceUse → Pieces
  | .direct index => .natural 0 ++ .natural index
  | .hear index => .natural 1 ++ .natural index

/-- The canonical bytes of a use of a parameter of an interface. -/
abbrev InterfaceUse.write (use : InterfaceUse) : List UInt8 := use.pieces.write

/-- The pieces of an interface: its keys and its parameters, in the order written. -/
def Interface.pieces (interface : Interface) : Pieces :=
  .listOf OperationKey.pieces interface.keys ++ .listOf InterfaceUse.pieces interface.parameters

/-- The canonical bytes of an interface. -/
abbrev Interface.write (interface : Interface) : List UInt8 := interface.pieces.write

/-- The pieces of the type of a definition or a slot. -/
def Signature.pieces (signature : Signature) : Pieces :=
  .natural signature.naturals ++ .listOf Ty.pieces signature.parameters ++
    signature.result.pieces ++ signature.interface.pieces

/-- The canonical bytes of the type of a definition or a slot. -/
abbrev Signature.write (signature : Signature) : List UInt8 := signature.pieces.write

/-- The pieces of the type of a package or a slot for one. -/
def PackageSignature.pieces (signature : PackageSignature) : Pieces :=
  .natural signature.naturals ++ .listOf Ty.pieces signature.parameters ++
    signature.state.pieces ++ .listOf OperationKey.pieces signature.provides ++
    signature.uses.pieces ++ .listOf Key.pieces signature.holds

/-- The canonical bytes of the type of a package or a slot for one. -/
abbrev PackageSignature.write (signature : PackageSignature) : List UInt8 := signature.pieces.write

/-- The pieces of an expression. -/
def Expression.pieces : Expression → Pieces
  | .function key statics arguments =>
    .natural 0 ++ key.pieces ++ statics.pieces ++ .listOf .natural arguments
  | .natural value => .natural 1 ++ value.pieces
  | .boolean value => .natural 2 ++ .bool value
  | .bytes value => .natural 3 ++ .bytes value.data.toList
  | .tuple items => .natural 4 ++ .listOf .natural items
  | .project source position => .natural 5 ++ .natural source ++ .natural position
  | .inject position payload => .natural 6 ++ .natural position ++ .natural payload
  | .sequence items => .natural 7 ++ .listOf .natural items
  | .handleName handle => .natural 8 ++ .natural handle
  | .namedHandle kind statics name =>
    .natural 9 ++ kind.pieces ++ statics.pieces ++ .natural name

/-- The canonical bytes of an expression. -/
abbrev Expression.write (value : Expression) : List UInt8 := value.pieces.write

/-- The pieces of an exit. -/
def Exit.pieces : Exit → Pieces
  | .stop => .natural 0
  | .reject => .natural 1

/-- The canonical bytes of an exit. -/
abbrev Exit.write (which : Exit) : List UInt8 := which.pieces.write

/-- The pieces of the form of a branch. -/
def BranchForm.pieces : BranchForm → Pieces
  | .boolean => .natural 0
  | .natural => .natural 1
  | .variant => .natural 2

/-- The canonical bytes of the form of a branch. -/
abbrev BranchForm.write (form : BranchForm) : List UInt8 := form.pieces.write

mutual

/-- The pieces of a statement. -/
def Statement.pieces : Statement → Pieces
  | .compute type value => .natural 0 ++ type.pieces ++ value.pieces
  | .call type slot naturals arguments =>
    .natural 1 ++ type.pieces ++ .natural slot ++ .listOf Size.pieces naturals ++
      .listOf .natural arguments
  | .op type key statics arguments =>
    .natural 2 ++ type.pieces ++ key.pieces ++ statics.pieces ++ .listOf .natural arguments
  | .exit which => .natural 3 ++ which.pieces
  | .branch type form subject arms =>
    .natural 4 ++ type.pieces ++ form.pieces ++ .natural subject ++ .list (Body.piecesAll arms)
  | .loop type bound state initial over item body =>
    .natural 5 ++ type.pieces ++ bound.pieces ++ state.pieces ++ .natural initial ++
      .listOf .natural over ++ item.pieces ++ body.pieces
  | .search type bound state initial over result body =>
    .natural 6 ++ type.pieces ++ bound.pieces ++ state.pieces ++ .natural initial ++
      .listOf .natural over ++ result.pieces ++ body.pieces
  | .run type body package naturals arguments state =>
    .natural 7 ++ type.pieces ++ body.pieces ++ .natural package ++
      .listOf Size.pieces naturals ++ .listOf .natural arguments ++ .natural state
termination_by structural statement => statement

/-- The pieces of each of some statements. -/
def Statement.piecesAll : List Statement → List Pieces
  | [] => []
  | statement :: rest => statement.pieces :: Statement.piecesAll rest
termination_by structural statements => statements

/-- The pieces of a body: its statements, then the position of its result. -/
def Body.pieces : Body → Pieces
  | .mk statements result => .list (Statement.piecesAll statements) ++ .natural result
termination_by structural body => body

/-- The pieces of each of some bodies. -/
def Body.piecesAll : List Body → List Pieces
  | [] => []
  | body :: rest => body.pieces :: Body.piecesAll rest
termination_by structural bodies => bodies

end

/-- The canonical bytes of a statement. -/
abbrev Statement.write (statement : Statement) : List UInt8 := statement.pieces.write

/-- The canonical bytes of a body. -/
abbrev Body.write (body : Body) : List UInt8 := body.pieces.write

/-- The pieces of what a definition, a package and a description share. -/
def Header.pieces (header : Header) : Pieces :=
  header.vocabulary.pieces ++ .listOf FamilySignature.pieces header.families ++
    .listOf InterfaceBound.pieces header.interfaces ++ .listOf Signature.pieces header.slots ++
    .listOf PackageSignature.pieces header.packages

/-- The canonical bytes of what a definition, a package and a description share. -/
abbrev Header.write (header : Header) : List UInt8 := header.pieces.write

/-- The pieces of a definition: its header, its signature and its body. -/
def Def.pieces (code : Def) : Pieces :=
  code.toHeader.pieces ++ code.signature.pieces ++ code.body.pieces

/-- The canonical bytes of a definition. -/
abbrev Def.write (code : Def) : List UInt8 := code.pieces.write

/-- The pieces of an operation that a package provides, with its body. -/
def Package.operationPieces (operation : OperationKey × Body) : Pieces :=
  operation.1.pieces ++ operation.2.pieces

/-- The canonical bytes of an operation that a package provides. -/
abbrev Package.writeOperation (operation : OperationKey × Body) : List UInt8 :=
  (Package.operationPieces operation).write

/-- The pieces of a kind that a package holds, with the type held. -/
def Package.heldPieces (held : Key × Ty) : Pieces := held.1.pieces ++ held.2.pieces

/-- The canonical bytes of a kind that a package holds. -/
abbrev Package.writeHeld (held : Key × Ty) : List UInt8 := (Package.heldPieces held).write

/-- The pieces of a package: its header, its naturals, parameters, state and interface of uses, each
operation that it provides with its body, and each kind that it holds with the type held. -/
def Package.pieces (package : Package) : Pieces :=
  package.toHeader.pieces ++ .natural package.naturals ++ .listOf Ty.pieces package.parameters ++
    package.state.pieces ++ package.uses.pieces ++
    .listOf Package.operationPieces package.operations ++ .listOf Package.heldPieces package.holds

/-- The canonical bytes of a package. -/
abbrev Package.write (package : Package) : List UInt8 := package.pieces.write

/-! ## Reading -/

/-- The bound of a parameter of an interface. -/
def InterfaceBound.read : Reader InterfaceBound := do
  match ← Bytes.natural with
  | 0 => return .queries
  | 1 => return .localOnly
  | 2 => return .sent
  | 3 => return .any
  | tag => throw (.unknownTag "bound of an interface" tag)

/-- A use of a parameter of an interface. (The name `read` is the reading of a use at
bindings.) -/
def InterfaceUse.readUse : Reader InterfaceUse := do
  match ← Bytes.natural with
  | 0 => .direct <$> Bytes.natural
  | 1 => .hear <$> Bytes.natural
  | tag => throw (.unknownTag "use of an interface" tag)

/-- An interface. -/
def Interface.read : Reader Interface := do
  let keys ← list OperationKey.read
  return ⟨keys, ← list InterfaceUse.readUse⟩

/-- The type of a definition or a slot. -/
def Signature.read : Reader Signature := do
  let naturals ← Bytes.natural
  let parameters ← list Ty.read
  let result ← Ty.read
  return ⟨naturals, parameters, result, ← Interface.read⟩

/-- The type of a package or a slot for one. -/
def PackageSignature.read : Reader PackageSignature := do
  let naturals ← Bytes.natural
  let parameters ← list Ty.read
  let state ← Ty.read
  let provides ← list OperationKey.read
  let uses ← Interface.read
  return ⟨naturals, parameters, state, provides, uses, ← list Key.read⟩

/-- An expression. -/
def Expression.read : Reader Expression := do
  match ← Bytes.natural with
  | 0 => do
    let key ← Key.read
    let statics ← StaticArgs.read
    return .function key statics (← list Bytes.natural)
  | 1 => .natural <$> NatExpr.read
  | 2 => .boolean <$> Bytes.boolean
  | 3 => do return .bytes ⟨(← Bytes.bytes).toArray⟩
  | 4 => .tuple <$> list Bytes.natural
  | 5 => do
    let source ← Bytes.natural
    return .project source (← Bytes.natural)
  | 6 => do
    let position ← Bytes.natural
    return .inject position (← Bytes.natural)
  | 7 => .sequence <$> list Bytes.natural
  | 8 => .handleName <$> Bytes.natural
  | 9 => do
    let kind ← Key.read
    let statics ← StaticArgs.read
    return .namedHandle kind statics (← Bytes.natural)
  | tag => throw (.unknownTag "expression" tag)

/-- An exit. -/
def Exit.read : Reader Exit := do
  match ← Bytes.natural with
  | 0 => return .stop
  | 1 => return .reject
  | tag => throw (.unknownTag "exit" tag)

/-- The form of a branch. -/
def BranchForm.read : Reader BranchForm := do
  match ← Bytes.natural with
  | 0 => return .boolean
  | 1 => return .natural
  | 2 => return .variant
  | tag => throw (.unknownTag "form of a branch" tag)

mutual

/-- A statement that is nested at most `depth` deep. -/
def Statement.readWithin : (depth : Nat) → Reader Statement
  | 0 => throw .truncated
  | depth + 1 => do
    match ← Bytes.natural with
    | 0 => do
      let type ← Ty.read
      return .compute type (← Expression.read)
    | 1 => do
      let type ← Ty.read
      let slot ← Bytes.natural
      let naturals ← list Size.read
      return .call type slot naturals (← list Bytes.natural)
    | 2 => do
      let type ← Ty.read
      let key ← OperationKey.read
      let statics ← StaticArgs.read
      return .op type key statics (← list Bytes.natural)
    | 3 => .exit <$> Exit.read
    | 4 => do
      let type ← Ty.read
      let form ← BranchForm.read
      let subject ← Bytes.natural
      return .branch type form subject (← list (Body.readWithin depth))
    | 5 => do
      let type ← Ty.read
      let bound ← Size.read
      let state ← Ty.read
      let initial ← Bytes.natural
      let over ← list Bytes.natural
      let item ← Ty.read
      return .loop type bound state initial over item (← Body.readWithin depth)
    | 6 => do
      let type ← Ty.read
      let bound ← Size.read
      let state ← Ty.read
      let initial ← Bytes.natural
      let over ← list Bytes.natural
      let result ← Ty.read
      return .search type bound state initial over result (← Body.readWithin depth)
    | 7 => do
      let type ← Ty.read
      let body ← Body.readWithin depth
      let package ← Bytes.natural
      let naturals ← list Size.read
      let arguments ← list Bytes.natural
      return .run type body package naturals arguments (← Bytes.natural)
    | tag => throw (.unknownTag "statement" tag)

/-- A body that is nested at most `depth` deep. -/
def Body.readWithin : (depth : Nat) → Reader Body
  | 0 => throw .truncated
  | depth + 1 => do
    let statements ← list (Statement.readWithin depth)
    return .mk statements (← Bytes.natural)

end

/-- A body. A body is nested less deep than it has bytes. -/
def Body.read : Reader Body := do
  Body.readWithin (← get).length

/-- What a definition, a package and a description share. -/
def Header.read : Reader Header := do
  let vocabulary ← Vocabulary.read
  let families ← list FamilySignature.read
  let interfaces ← list InterfaceBound.read
  let slots ← list Signature.read
  return ⟨vocabulary, families, interfaces, slots, ← list PackageSignature.read⟩

/-- A definition. -/
def Def.read : Reader Def := do
  let header ← Header.read
  let signature ← Signature.read
  let body ← Body.read
  return { toHeader := header, signature := signature, body := body }

/-- An operation that a package provides, with its body. -/
def Package.readOperation : Reader (OperationKey × Body) := do
  let key ← OperationKey.read
  return (key, ← Body.read)

/-- A kind that a package holds, with the type held. -/
def Package.readHeld : Reader (Key × Ty) := do
  let kind ← Key.read
  return (kind, ← Ty.read)

/-- A package. -/
def Package.read : Reader Package := do
  let header ← Header.read
  let naturals ← Bytes.natural
  let parameters ← list Ty.read
  let state ← Ty.read
  let uses ← Interface.read
  let operations ← list Package.readOperation
  return ⟨header, naturals, parameters, state, uses, operations, ← list Package.readHeld⟩

end

/-! ## The bytes read back -/

public section

theorem InterfaceBound.write_ne_nil (bound : InterfaceBound) : bound.write ≠ [] := by
  cases bound <;> simp [InterfaceBound.write, InterfaceBound.pieces, Pieces.writes,
    writeNatural_ne_nil]

theorem InterfaceBound.read_write : ReadsBack InterfaceBound.read InterfaceBound.write := by
  intro bound rest
  cases bound <;>
    simp [InterfaceBound.read, InterfaceBound.write, InterfaceBound.pieces, Pieces.writes,
      StateT.run_bind, natural_write, ok_bind] <;>
    rfl

theorem InterfaceUse.write_ne_nil (use : InterfaceUse) : use.write ≠ [] := by
  cases use <;> simp [InterfaceUse.write, InterfaceUse.pieces, Pieces.writes, writeNatural_ne_nil]

theorem InterfaceUse.read_write : ReadsBack InterfaceUse.readUse InterfaceUse.write := by
  intro use rest
  cases use <;>
    simp [InterfaceUse.readUse, InterfaceUse.write, InterfaceUse.pieces, Pieces.writes,
      StateT.run_bind, natural_write, ok_bind, StateT.run_map, map_ok]

theorem Interface.read_write : ReadsBack Interface.read Interface.write := by
  intro interface rest
  simp [Interface.read, Interface.write, Interface.pieces, Pieces.writes, StateT.run_bind, ok_bind,
    list_readsBack OperationKey.read_write OperationKey.write_ne_nil,
    list_readsBack InterfaceUse.read_write InterfaceUse.write_ne_nil]
  rfl

theorem Signature.write_ne_nil (signature : Signature) : signature.write ≠ [] := by
  simp [Signature.write, Signature.pieces, Pieces.writes, writeNatural_ne_nil]

theorem Signature.read_write : ReadsBack Signature.read Signature.write := by
  intro signature rest
  simp [Signature.read, Signature.write, Signature.pieces, Pieces.writes, StateT.run_bind, ok_bind,
    natural_write, list_readsBack Ty.read_write Ty.write_ne_nil, Ty.read_write,
    Interface.read_write]
  rfl

theorem PackageSignature.write_ne_nil (signature : PackageSignature) : signature.write ≠ [] := by
  simp [PackageSignature.write, PackageSignature.pieces, Pieces.writes, writeNatural_ne_nil]

theorem PackageSignature.read_write : ReadsBack PackageSignature.read PackageSignature.write := by
  intro signature rest
  simp [PackageSignature.read, PackageSignature.write, PackageSignature.pieces, Pieces.writes,
    StateT.run_bind, ok_bind, natural_write, list_readsBack Ty.read_write Ty.write_ne_nil,
    Ty.read_write, list_readsBack OperationKey.read_write OperationKey.write_ne_nil,
    Interface.read_write, list_readsBack Key.read_write Key.write_ne_nil]
  rfl

theorem Expression.read_write : ReadsBack Expression.read Expression.write := by
  intro value rest
  cases value with
  | bytes value =>
    simp [Expression.read, Expression.write, Expression.pieces, Pieces.writes, StateT.run_bind,
      natural_write, ok_bind, bytes_readsBack]
    rfl
  | _ =>
    simp [Expression.read, Expression.write, Expression.pieces, Pieces.writes, StateT.run_bind,
      natural_write, ok_bind, Key.read_write, StaticArgs.read_write,
      list_readsBack natural_readsBack writeNatural_ne_nil, NatExpr.read_write, boolean_readsBack,
      StateT.run_map, map_ok] <;> rfl

theorem Exit.read_write : ReadsBack Exit.read Exit.write := by
  intro which rest
  cases which <;> simp [Exit.read, Exit.write, Exit.pieces, Pieces.writes, StateT.run_bind,
    natural_write, ok_bind] <;> rfl

theorem BranchForm.read_write : ReadsBack BranchForm.read BranchForm.write := by
  intro form rest
  cases form <;>
    simp [BranchForm.read, BranchForm.write, BranchForm.pieces, Pieces.writes, StateT.run_bind,
      natural_write, ok_bind] <;> rfl

theorem Statement.piecesAll_eq (statements : List Statement) :
    Statement.piecesAll statements = statements.map Statement.pieces := by
  induction statements with
  | nil => rfl
  | cons statement rest ih => rw [Statement.piecesAll, ih, List.map_cons]

theorem Body.piecesAll_eq (bodies : List Body) :
    Body.piecesAll bodies = bodies.map Body.pieces := by
  induction bodies with
  | nil => rfl
  | cons body rest ih => rw [Body.piecesAll, ih, List.map_cons]

theorem Statement.write_ne_nil (statement : Statement) : statement.write ≠ [] := by
  cases statement <;> simp [Statement.write, Statement.pieces, Pieces.writes, writeNatural_ne_nil]

theorem Body.write_ne_nil (body : Body) : body.write ≠ [] := by
  cases body
  simp [Body.write, Body.pieces, Statement.piecesAll_eq, Pieces.writes, writeList_ne_nil]

mutual

/-- A statement is read back from its bytes at any depth that its bytes are within. -/
theorem Statement.readWithin_write : (statement : Statement) → (depth : Nat) →
    statement.pieces.write.length ≤ depth → ∀ rest,
      (Statement.readWithin depth).run (statement.pieces.write ++ rest) = .ok (statement, rest)
  | statement, 0, within, _ =>
    absurd (List.length_pos_iff.mpr (Statement.write_ne_nil statement)) (Nat.not_lt.mpr within)
  | .compute type value, depth + 1, _, rest => by
    simp [Statement.readWithin, Statement.pieces, Pieces.writes, StateT.run_bind, natural_write,
      ok_bind, Ty.read_write, Expression.read_write]
    rfl
  | .call type slot naturals arguments, depth + 1, _, rest => by
    simp [Statement.readWithin, Statement.pieces, Pieces.writes, StateT.run_bind, natural_write,
      ok_bind, Ty.read_write, list_readsBack Size.read_write Size.write_ne_nil,
      list_readsBack natural_readsBack writeNatural_ne_nil]
    rfl
  | .op type key statics arguments, depth + 1, _, rest => by
    simp [Statement.readWithin, Statement.pieces, Pieces.writes, StateT.run_bind, natural_write,
      ok_bind, Ty.read_write, OperationKey.read_write, StaticArgs.read_write,
      list_readsBack natural_readsBack writeNatural_ne_nil]
    rfl
  | .exit which, depth + 1, _, rest => by
    simp [Statement.readWithin, Statement.pieces, Pieces.writes, StateT.run_bind, natural_write,
      ok_bind, Exit.read_write, StateT.run_map, map_ok]
  | .branch type form subject arms, depth + 1, within, rest => by
    simp only [Statement.pieces, Body.piecesAll_eq, Pieces.writes, List.length_append,
      List.append_assoc] at within ⊢
    simp only [Statement.readWithin, StateT.run_bind, natural_write, ok_bind, Ty.read_write,
      BranchForm.read_write]
    rw [Pieces.list_write arms
      (fun arm member shorter => Body.readWithin_write arm depth (by omega))
      (fun arm _ => Body.write_ne_nil arm) rest]
    rfl
  | .loop type bound state initial over item body, depth + 1, within, rest
  | .search type bound state initial over item body, depth + 1, within, rest => by
    have := length_writeNatural_pos 5; have := length_writeNatural_pos 6
    simp only [Statement.pieces, Pieces.writes, List.length_append] at within
    simp only [Statement.readWithin, Statement.pieces, Pieces.writes, StateT.run_bind,
      List.append_assoc, natural_write, ok_bind, Ty.read_write, Size.read_write,
      list_readsBack natural_readsBack writeNatural_ne_nil,
      Body.readWithin_write body depth (by omega)]
    rfl
  | .run type body package naturals arguments state, depth + 1, within, rest => by
    have := length_writeNatural_pos 7
    simp only [Statement.pieces, Pieces.writes, List.length_append] at within
    simp only [Statement.readWithin, Statement.pieces, Pieces.writes, StateT.run_bind,
      List.append_assoc, natural_write, ok_bind, Ty.read_write,
      Body.readWithin_write body depth (by omega), list_readsBack Size.read_write Size.write_ne_nil,
      list_readsBack natural_readsBack writeNatural_ne_nil]
    rfl
termination_by statement => sizeOf statement
decreasing_by
  all_goals first
    | (have := List.sizeOf_lt_of_mem member; simp_wf; omega)
    | (simp_wf; omega)

/-- A body is read back from its bytes at any depth that its bytes are within. -/
theorem Body.readWithin_write : (body : Body) → (depth : Nat) → body.pieces.write.length ≤ depth →
    ∀ rest, (Body.readWithin depth).run (body.pieces.write ++ rest) = .ok (body, rest)
  | body, 0, within, _ =>
    absurd (List.length_pos_iff.mpr (Body.write_ne_nil body)) (Nat.not_lt.mpr within)
  | .mk statements result, depth + 1, within, rest => by
    simp only [Body.pieces, Statement.piecesAll_eq, Pieces.writes, List.length_append,
      List.append_assoc] at within ⊢
    simp only [Body.readWithin, StateT.run_bind]
    rw [Pieces.list_write statements
      (fun statement member shorter => Statement.readWithin_write statement depth (by omega))
      (fun statement _ => Statement.write_ne_nil statement) _]
    simp only [ok_bind, natural_write]
    rfl
termination_by body => sizeOf body
decreasing_by
  all_goals first
    | (have := List.sizeOf_lt_of_mem member; simp_wf; omega)
    | (simp_wf; omega)

end

theorem Body.read_write : ReadsBack Body.read Body.write := by
  intro body rest
  simp only [Body.read, StateT.run_bind, StateT.run_get]
  exact Body.readWithin_write body _ (by simp) rest

theorem Header.read_write : ReadsBack Header.read Header.write := by
  intro header rest
  simp [Header.read, Header.write, Header.pieces, Pieces.writes, StateT.run_bind, ok_bind,
    Vocabulary.read_write, list_readsBack FamilySignature.read_write FamilySignature.write_ne_nil,
    list_readsBack InterfaceBound.read_write InterfaceBound.write_ne_nil,
    list_readsBack Signature.read_write Signature.write_ne_nil,
    list_readsBack PackageSignature.read_write PackageSignature.write_ne_nil]
  rfl

theorem Def.read_write : ReadsBack Def.read Def.write := by
  intro code rest
  simp [Def.read, Def.write, Def.pieces, Pieces.writes, StateT.run_bind, ok_bind, Header.read_write,
    Signature.read_write, Body.read_write]
  rfl

theorem Def.write_injective : Function.Injective Def.write := Def.read_write.injective

theorem Def.write_ne_nil (code : Def) : code.write ≠ [] := by
  simp [Def.write, Def.pieces, Header.pieces, Vocabulary.pieces, Pieces.writes, writeList_ne_nil]

theorem Package.writeOperation_ne_nil (operation : OperationKey × Body) :
    Package.writeOperation operation ≠ [] := by
  simp [Package.writeOperation, Package.operationPieces, Pieces.writes, OperationKey.write_ne_nil]

theorem Package.readOperation_write : ReadsBack Package.readOperation Package.writeOperation := by
  intro operation rest
  simp [Package.readOperation, Package.writeOperation, Package.operationPieces, Pieces.writes,
    StateT.run_bind, ok_bind, OperationKey.read_write, Body.read_write]
  rfl

theorem Package.writeHeld_ne_nil (held : Key × Ty) : Package.writeHeld held ≠ [] := by
  simp [Package.writeHeld, Package.heldPieces, Pieces.writes, Key.write_ne_nil]

theorem Package.readHeld_write : ReadsBack Package.readHeld Package.writeHeld := by
  intro held rest
  simp [Package.readHeld, Package.writeHeld, Package.heldPieces, Pieces.writes, StateT.run_bind,
    ok_bind, Key.read_write, Ty.read_write]
  rfl

theorem Package.read_write : ReadsBack Package.read Package.write := by
  intro package rest
  simp [Package.read, Package.write, Package.pieces, Pieces.writes, StateT.run_bind, ok_bind,
    Header.read_write, natural_write, list_readsBack Ty.read_write Ty.write_ne_nil, Ty.read_write,
    Interface.read_write, list_readsBack Package.readOperation_write Package.writeOperation_ne_nil,
    list_readsBack Package.readHeld_write Package.writeHeld_ne_nil]
  rfl

theorem Package.write_injective : Function.Injective Package.write := Package.read_write.injective

theorem Package.write_ne_nil (package : Package) : package.write ≠ [] := by
  simp [Package.write, Package.pieces, Header.pieces, Vocabulary.pieces, Pieces.writes,
    writeList_ne_nil]

end

end Quod.Datum
