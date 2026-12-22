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

/-- The canonical bytes of the bound of a parameter of an interface. -/
def InterfaceBound.write : InterfaceBound → List UInt8
  | .queries => writeNatural 0
  | .localOnly => writeNatural 1
  | .sent => writeNatural 2
  | .any => writeNatural 3

/-- The canonical bytes of a use of a parameter of an interface. -/
def InterfaceUse.write : InterfaceUse → List UInt8
  | .direct index => writeNatural 0 ++ writeNatural index
  | .hear index => writeNatural 1 ++ writeNatural index

/-- The canonical bytes of an interface: its keys and its parameters, in the order written. -/
def Interface.write (interface : Interface) : List UInt8 :=
  writeList OperationKey.write interface.keys ++ writeList InterfaceUse.write interface.parameters

/-- The canonical bytes of the type of a definition or a slot. -/
def Signature.write (signature : Signature) : List UInt8 :=
  writeNatural signature.naturals ++ writeList Ty.write signature.parameters ++
    signature.result.write ++ signature.interface.write

/-- The canonical bytes of the type of a package or a slot for one. -/
def PackageSignature.write (signature : PackageSignature) : List UInt8 :=
  writeNatural signature.naturals ++ writeList Ty.write signature.parameters ++
    signature.state.write ++ writeList OperationKey.write signature.provides ++
    signature.uses.write ++ writeList Key.write signature.holds

/-- The canonical bytes of an expression. -/
def Expression.write : Expression → List UInt8
  | .function key statics arguments =>
    writeNatural 0 ++ key.write ++ statics.write ++ writeList writeNatural arguments
  | .natural value => writeNatural 1 ++ value.write
  | .boolean value => writeNatural 2 ++ writeBool value
  | .bytes value => writeNatural 3 ++ writeBytes value.data.toList
  | .tuple items => writeNatural 4 ++ writeList writeNatural items
  | .project source position => writeNatural 5 ++ writeNatural source ++ writeNatural position
  | .inject position payload => writeNatural 6 ++ writeNatural position ++ writeNatural payload
  | .sequence items => writeNatural 7 ++ writeList writeNatural items
  | .handleName handle => writeNatural 8 ++ writeNatural handle
  | .namedHandle kind statics name =>
    writeNatural 9 ++ kind.write ++ statics.write ++ writeNatural name

/-- The canonical bytes of an exit. -/
def Exit.write : Exit → List UInt8
  | .stop => writeNatural 0
  | .reject => writeNatural 1

/-- The canonical bytes of the form of a branch. -/
def BranchForm.write : BranchForm → List UInt8
  | .boolean => writeNatural 0
  | .natural => writeNatural 1
  | .variant => writeNatural 2

mutual

/-- The canonical bytes of a statement. -/
def Statement.write : Statement → List UInt8
  | .compute type value => writeNatural 0 ++ type.write ++ value.write
  | .call type slot naturals arguments =>
    writeNatural 1 ++ type.write ++ writeNatural slot ++ writeList Size.write naturals ++
      writeList writeNatural arguments
  | .op type key statics arguments =>
    writeNatural 2 ++ type.write ++ key.write ++ statics.write ++ writeList writeNatural arguments
  | .exit which => writeNatural 3 ++ which.write
  | .branch type form subject arms =>
    writeNatural 4 ++ type.write ++ form.write ++ writeNatural subject ++
      writeNatural arms.length ++ Body.writeAll arms
  | .loop type bound state initial over item body =>
    writeNatural 5 ++ type.write ++ bound.write ++ state.write ++ writeNatural initial ++
      writeList writeNatural over ++ item.write ++ body.write
  | .search type bound state initial over result body =>
    writeNatural 6 ++ type.write ++ bound.write ++ state.write ++ writeNatural initial ++
      writeList writeNatural over ++ result.write ++ body.write
  | .run type body package naturals arguments state =>
    writeNatural 7 ++ type.write ++ body.write ++ writeNatural package ++
      writeList Size.write naturals ++ writeList writeNatural arguments ++ writeNatural state
termination_by structural statement => statement

/-- The bytes of the statements of a list, one after another, without their count. -/
def Statement.writeAll : List Statement → List UInt8
  | [] => []
  | statement :: rest => statement.write ++ Statement.writeAll rest
termination_by structural statements => statements

/-- The canonical bytes of a body: its statements, then the position of its result. -/
def Body.write : Body → List UInt8
  | .mk statements result =>
    writeNatural statements.length ++ Statement.writeAll statements ++ writeNatural result
termination_by structural body => body

/-- The bytes of the bodies of a list, one after another, without their count. -/
def Body.writeAll : List Body → List UInt8
  | [] => []
  | body :: rest => body.write ++ Body.writeAll rest
termination_by structural bodies => bodies

end

/-- The canonical bytes of what a definition, a package and a description share. -/
def Header.write (header : Header) : List UInt8 :=
  header.vocabulary.write ++ writeList FamilySignature.write header.families ++
    writeList InterfaceBound.write header.interfaces ++ writeList Signature.write header.slots ++
    writeList PackageSignature.write header.packages

/-- The canonical bytes of a definition: its header, its signature and its body. -/
def Def.write (code : Def) : List UInt8 :=
  code.toHeader.write ++ code.signature.write ++ code.body.write

/-- The canonical bytes of an operation that a package provides, with its body. -/
def Package.writeOperation (operation : OperationKey × Body) : List UInt8 :=
  operation.1.write ++ operation.2.write

/-- The canonical bytes of a kind that a package holds, with the type held. -/
def Package.writeHeld (held : Key × Ty) : List UInt8 :=
  held.1.write ++ held.2.write

/-- The canonical bytes of a package: its header, its naturals, parameters, state and
interface of uses, each operation that it provides with its body, and each kind that it holds
with the type held. -/
def Package.write (package : Package) : List UInt8 :=
  package.toHeader.write ++ writeNatural package.naturals ++
    writeList Ty.write package.parameters ++ package.state.write ++ package.uses.write ++
    writeList Package.writeOperation package.operations ++
    writeList Package.writeHeld package.holds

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
  cases bound <;> simp [InterfaceBound.write, writeNatural_ne_nil]

theorem InterfaceBound.read_write : ReadsBack InterfaceBound.read InterfaceBound.write := by
  intro bound rest
  cases bound <;>
    simp [InterfaceBound.read, InterfaceBound.write, StateT.run_bind, natural_write, ok_bind] <;>
    rfl

theorem InterfaceUse.write_ne_nil (use : InterfaceUse) : use.write ≠ [] := by
  cases use <;> simp [InterfaceUse.write, writeNatural_ne_nil]

theorem InterfaceUse.read_write : ReadsBack InterfaceUse.readUse InterfaceUse.write := by
  intro use rest
  cases use <;>
    simp [InterfaceUse.readUse, InterfaceUse.write, StateT.run_bind, natural_write, ok_bind,
      StateT.run_map, map_ok]

theorem Interface.write_ne_nil (interface : Interface) : interface.write ≠ [] := by
  simp [Interface.write, writeList_ne_nil]

theorem Interface.read_write : ReadsBack Interface.read Interface.write := by
  intro interface rest
  simp [Interface.read, Interface.write, StateT.run_bind, ok_bind,
    list_readsBack OperationKey.read_write OperationKey.write_ne_nil,
    list_readsBack InterfaceUse.read_write InterfaceUse.write_ne_nil]
  rfl

theorem Signature.write_ne_nil (signature : Signature) : signature.write ≠ [] := by
  simp [Signature.write, writeNatural_ne_nil]

theorem Signature.read_write : ReadsBack Signature.read Signature.write := by
  intro signature rest
  simp [Signature.read, Signature.write, StateT.run_bind, ok_bind, natural_write,
    list_readsBack Ty.read_write Ty.write_ne_nil, Ty.read_write, Interface.read_write]
  rfl

theorem PackageSignature.write_ne_nil (signature : PackageSignature) : signature.write ≠ [] := by
  simp [PackageSignature.write, writeNatural_ne_nil]

theorem PackageSignature.read_write : ReadsBack PackageSignature.read PackageSignature.write := by
  intro signature rest
  simp [PackageSignature.read, PackageSignature.write, StateT.run_bind, ok_bind, natural_write,
    list_readsBack Ty.read_write Ty.write_ne_nil, Ty.read_write,
    list_readsBack OperationKey.read_write OperationKey.write_ne_nil, Interface.read_write,
    list_readsBack Key.read_write Key.write_ne_nil]
  rfl

theorem Expression.write_ne_nil (value : Expression) : value.write ≠ [] := by
  cases value <;> simp [Expression.write, writeNatural_ne_nil]

theorem Expression.read_write : ReadsBack Expression.read Expression.write := by
  intro value rest
  cases value with
  | bytes value =>
    simp [Expression.read, Expression.write, StateT.run_bind, natural_write, ok_bind,
      bytes_readsBack]
    rfl
  | _ =>
    simp [Expression.read, Expression.write, StateT.run_bind, natural_write, ok_bind,
      Key.read_write, StaticArgs.read_write, list_readsBack natural_readsBack writeNatural_ne_nil,
      NatExpr.read_write, boolean_readsBack, StateT.run_map, map_ok] <;> rfl

theorem Exit.read_write : ReadsBack Exit.read Exit.write := by
  intro which rest
  cases which <;> simp [Exit.read, Exit.write, StateT.run_bind, natural_write, ok_bind] <;> rfl

theorem BranchForm.read_write : ReadsBack BranchForm.read BranchForm.write := by
  intro form rest
  cases form <;>
    simp [BranchForm.read, BranchForm.write, StateT.run_bind, natural_write, ok_bind] <;> rfl

theorem Statement.writeAll_eq (statements : List Statement) :
    Statement.writeAll statements = statements.flatMap Statement.write := by
  induction statements with
  | nil => rfl
  | cons statement rest ih => simp [Statement.writeAll, ih]

theorem Body.writeAll_eq (bodies : List Body) :
    Body.writeAll bodies = bodies.flatMap Body.write := by
  induction bodies with
  | nil => rfl
  | cons body rest ih => simp [Body.writeAll, ih]

theorem Statement.write_ne_nil (statement : Statement) : statement.write ≠ [] := by
  cases statement <;> simp [Statement.write, writeNatural_ne_nil]

theorem Body.write_ne_nil (body : Body) : body.write ≠ [] := by
  cases body; simp [Body.write, writeNatural_ne_nil]

mutual

/-- A statement is read back from its bytes at any depth that its bytes are within. -/
theorem Statement.readWithin_write : (statement : Statement) → (depth : Nat) →
    statement.write.length ≤ depth → ∀ rest,
      (Statement.readWithin depth).run (statement.write ++ rest) = .ok (statement, rest)
  | statement, 0, within, _ => absurd within (by
      have := List.length_pos_iff.mpr (Statement.write_ne_nil statement); omega)
  | .compute type value, depth + 1, _, rest => by
    simp [Statement.readWithin, Statement.write, StateT.run_bind, natural_write, ok_bind,
      Ty.read_write, Expression.read_write]
    rfl
  | .call type slot naturals arguments, depth + 1, _, rest => by
    simp [Statement.readWithin, Statement.write, StateT.run_bind, natural_write, ok_bind,
      Ty.read_write, list_readsBack Size.read_write Size.write_ne_nil,
      list_readsBack natural_readsBack writeNatural_ne_nil]
    rfl
  | .op type key statics arguments, depth + 1, _, rest => by
    simp [Statement.readWithin, Statement.write, StateT.run_bind, natural_write, ok_bind,
      Ty.read_write, OperationKey.read_write, StaticArgs.read_write,
      list_readsBack natural_readsBack writeNatural_ne_nil]
    rfl
  | .exit which, depth + 1, _, rest => by
    simp [Statement.readWithin, Statement.write, StateT.run_bind, natural_write, ok_bind,
      Exit.read_write, StateT.run_map, map_ok]
  | .branch type form subject arms, depth + 1, within, rest => by
    have := length_writeNatural_pos 4
    simp only [Statement.write, List.length_append, Body.writeAll_eq] at within
    simp only [Statement.readWithin, Statement.write, StateT.run_bind, List.append_assoc,
      natural_write, ok_bind, Ty.read_write, BranchForm.read_write, Body.writeAll_eq]
    rw [show writeNatural arms.length ++ (arms.flatMap Body.write ++ rest) =
      writeList Body.write arms ++ rest by simp [writeList],
      list_write arms
        (fun arm member => Body.readWithin_write arm depth
          (by have := length_le_flatMap_of_mem (write := Body.write) member; omega))
        (fun arm _ => Body.write_ne_nil arm) rest]
    rfl
  | .loop type bound state initial over item body, depth + 1, within, rest
  | .search type bound state initial over item body, depth + 1, within, rest => by
    have := length_writeNatural_pos 5; have := length_writeNatural_pos 6
    simp only [Statement.write, List.length_append] at within
    simp only [Statement.readWithin, Statement.write, StateT.run_bind, List.append_assoc,
      natural_write, ok_bind, Ty.read_write, Size.read_write,
      list_readsBack natural_readsBack writeNatural_ne_nil,
      Body.readWithin_write body depth (by omega)]
    rfl
  | .run type body package naturals arguments state, depth + 1, within, rest => by
    have := length_writeNatural_pos 7
    simp only [Statement.write, List.length_append] at within
    simp only [Statement.readWithin, Statement.write, StateT.run_bind, List.append_assoc,
      natural_write, ok_bind, Ty.read_write, Body.readWithin_write body depth (by omega),
      list_readsBack Size.read_write Size.write_ne_nil,
      list_readsBack natural_readsBack writeNatural_ne_nil]
    rfl
termination_by statement => sizeOf statement
decreasing_by
  all_goals first
    | (have := List.sizeOf_lt_of_mem member; simp_wf; omega)
    | (simp_wf; omega)

/-- A body is read back from its bytes at any depth that its bytes are within. -/
theorem Body.readWithin_write : (body : Body) → (depth : Nat) → body.write.length ≤ depth →
    ∀ rest, (Body.readWithin depth).run (body.write ++ rest) = .ok (body, rest)
  | body, 0, within, _ => absurd within (by
      have := List.length_pos_iff.mpr (Body.write_ne_nil body); omega)
  | .mk statements result, depth + 1, within, rest => by
    have := length_writeNatural_pos statements.length
    simp only [Body.write, List.length_append, Statement.writeAll_eq] at within
    simp only [Body.readWithin, Body.write, StateT.run_bind, List.append_assoc,
      Statement.writeAll_eq]
    rw [show writeNatural statements.length ++ (statements.flatMap Statement.write ++
        (writeNatural result ++ rest)) =
      writeList Statement.write statements ++ (writeNatural result ++ rest) by simp [writeList],
      list_write statements
        (fun statement member => Statement.readWithin_write statement depth
          (by have := length_le_flatMap_of_mem (write := Statement.write) member; omega))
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
  simp [Header.read, Header.write, StateT.run_bind, ok_bind, Vocabulary.read_write,
    list_readsBack FamilySignature.read_write FamilySignature.write_ne_nil,
    list_readsBack InterfaceBound.read_write InterfaceBound.write_ne_nil,
    list_readsBack Signature.read_write Signature.write_ne_nil,
    list_readsBack PackageSignature.read_write PackageSignature.write_ne_nil]
  rfl

theorem Def.read_write : ReadsBack Def.read Def.write := by
  intro code rest
  simp [Def.read, Def.write, StateT.run_bind, ok_bind, Header.read_write, Signature.read_write,
    Body.read_write]
  rfl

theorem Def.write_injective : Function.Injective Def.write := Def.read_write.injective

theorem Def.write_ne_nil (code : Def) : code.write ≠ [] := by
  simp [Def.write, Header.write, Vocabulary.write, writeList_ne_nil]

theorem Package.writeOperation_ne_nil (operation : OperationKey × Body) :
    Package.writeOperation operation ≠ [] := by
  simp [Package.writeOperation, OperationKey.write_ne_nil]

theorem Package.readOperation_write : ReadsBack Package.readOperation Package.writeOperation := by
  intro operation rest
  simp [Package.readOperation, Package.writeOperation, StateT.run_bind, ok_bind,
    OperationKey.read_write, Body.read_write]
  rfl

theorem Package.writeHeld_ne_nil (held : Key × Ty) : Package.writeHeld held ≠ [] := by
  simp [Package.writeHeld, Key.write_ne_nil]

theorem Package.readHeld_write : ReadsBack Package.readHeld Package.writeHeld := by
  intro held rest
  simp [Package.readHeld, Package.writeHeld, StateT.run_bind, ok_bind, Key.read_write,
    Ty.read_write]
  rfl

theorem Package.read_write : ReadsBack Package.read Package.write := by
  intro package rest
  simp [Package.read, Package.write, StateT.run_bind, ok_bind, Header.read_write, natural_write,
    list_readsBack Ty.read_write Ty.write_ne_nil, Ty.read_write, Interface.read_write,
    list_readsBack Package.readOperation_write Package.writeOperation_ne_nil,
    list_readsBack Package.readHeld_write Package.writeHeld_ne_nil]
  rfl

theorem Package.write_injective : Function.Injective Package.write := Package.read_write.injective

theorem Package.write_ne_nil (package : Package) : package.write ≠ [] := by
  simp [Package.write, Header.write, Vocabulary.write, writeList_ne_nil]

end

end Quod.Datum
