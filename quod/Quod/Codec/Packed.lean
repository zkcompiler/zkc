module

public import Quod.Codec.Resolved
public import Quod.Bytes.Packed

/-!
# The canonical bytes of code as one natural

Every writer of the canonical bytes of code has a packed form here, which gives the same bytes as
one natural with their number (`Quod.Bytes.Packed`): `X.pack` for `X.write`, clause by clause, with
`++` for `++`. The kernel computes the canonical bytes of code by the packed forms, and the writers
are what the bytes are: each packed form gives the packed bytes of what the writer gives
(`X.pack_eq`, for code in hand `Resolved.pack_eq`). So a change of a writer alone breaks its law.
-/

namespace Quod.Datum

open Bytes

@[expose] public noncomputable section

/-- The packed form of `Key.write`. -/
def Key.pack (key : Key) : Packed :=
  packBytes key.bytes.data.toList

/-- The packed form of `NatExpr.write`. -/
def NatExpr.pack : NatExpr → Packed
  | .literal value => packNatural 0 ++ packNatural value
  | .parameter position => packNatural 1 ++ packNatural position
  | .index depth => packNatural 2 ++ packNatural depth
  | .add left right => packNatural 3 ++ left.pack ++ right.pack
  | .sub left right => packNatural 4 ++ left.pack ++ right.pack
  | .mul left right => packNatural 5 ++ left.pack ++ right.pack
  | .div left right => packNatural 6 ++ left.pack ++ right.pack
  | .pow base exponent => packNatural 7 ++ base.pack ++ exponent.pack
  | .bitLength value => packNatural 8 ++ value.pack

mutual

/-- The packed form of `Size.write`. -/
def Size.pack : Size → Packed
  | .mk terms => packNatural terms.length ++ joined (Term.packAll terms)
termination_by structural size => size

/-- The packed form of `Term.writeAll`. -/
def Term.packAll : List Term → List Packed
  | [] => []
  | term :: rest => term.pack :: Term.packAll rest
termination_by structural terms => terms

/-- The packed form of `Term.write`. -/
def Term.pack : Term → Packed
  | .mk coefficient atoms exponent =>
    packNatural coefficient ++ packNatural atoms.length ++ joined (Atom.packAll atoms) ++
      exponent.pack
termination_by structural term => term

/-- The packed form of `Atom.writeAll`. -/
def Atom.packAll : List Atom → List Packed
  | [] => []
  | atom :: rest => atom.pack :: Atom.packAll rest
termination_by structural atoms => atoms

/-- The packed form of `Atom.write`. -/
def Atom.pack : Atom → Packed
  | .parameter position => packNatural 0 ++ packNatural position
  | .index depth => packNatural 1 ++ packNatural depth
  | .select values position => packNatural 2 ++ packList packNatural values ++ position.pack
  | .sum body count => packNatural 3 ++ body.pack ++ count.pack
termination_by structural atom => atom

end

mutual

/-- The packed form of `Ty.write`. -/
def Ty.pack : Ty → Packed
  | .bool => packNatural 0
  | .nat => packNatural 1
  | .bounded bound => packNatural 2 ++ bound.pack
  | .bytes => packNatural 3
  | .primitive key => packNatural 4 ++ key.pack
  | .sequence item length => packNatural 5 ++ item.pack ++ length.pack
  | .tuple items => packNatural 6 ++ packNatural items.length ++ joined (Ty.packAll items)
  | .variant cases => packNatural 7 ++ packNatural cases.length ++ joined (Ty.packAll cases)
  | .parameter position arguments =>
    packNatural 8 ++ packNatural position ++ packList Size.pack arguments
  | .handle kind sizes types =>
    packNatural 9 ++ kind.pack ++ packList Size.pack sizes ++ packNatural types.length ++
      joined (Ty.packAll types)
termination_by structural type => type

/-- The packed form of `Ty.writeAll`. -/
def Ty.packAll : List Ty → List Packed
  | [] => []
  | type :: rest => type.pack :: Ty.packAll rest
termination_by structural types => types

end

/-- The packed form of `TypeClass.write`. -/
def TypeClass.pack : TypeClass → Packed
  | .any => packNatural 0
  | .data => packNatural 1
  | .coin => packNatural 2

/-- The packed form of `FamilySignature.write`. -/
def FamilySignature.pack (family : FamilySignature) : Packed :=
  packNatural family.arity ++ family.bound.pack

/-- The packed form of `StaticSignature.write`. -/
def StaticSignature.pack (statics : StaticSignature) : Packed :=
  packNatural statics.naturals ++ packList FamilySignature.pack statics.families

/-- The packed form of `OperationStatics.write`. -/
def OperationStatics.pack (statics : OperationStatics) : Packed :=
  packNatural statics.naturals ++ packList TypeClass.pack statics.types

/-- The packed form of `StaticArgs.write`. -/
def StaticArgs.pack (statics : StaticArgs) : Packed :=
  packList Size.pack statics.naturals ++ packList Ty.pack statics.families

/-- The packed form of `TypeDecl.write`. -/
def TypeDecl.pack (declaration : TypeDecl) : Packed :=
  declaration.key.pack ++ packBool declaration.coin

/-- The packed form of `FunctionDecl.write`. -/
def FunctionDecl.pack (declaration : FunctionDecl) : Packed :=
  declaration.key.pack ++ declaration.statics.pack ++
    packList Ty.pack declaration.parameters ++ declaration.result.pack ++
    packBool declaration.guarded ++ packBool declaration.statementOnly

/-- The packed form of `KindOperation.write`. -/
def KindOperation.pack : KindOperation → Packed
  | .send => packNatural 0
  | .receive => packNatural 1
  | .query => packNatural 2

/-- The packed form of `OperationKey.write`. -/
def OperationKey.pack : OperationKey → Packed
  | .declared key => packNatural 0 ++ key.pack
  | .ofKind kind operation => packNatural 1 ++ kind.pack ++ operation.pack

/-- The packed form of `OperationDecl.write`. -/
def OperationDecl.pack (declaration : OperationDecl) : Packed :=
  declaration.key.pack ++ declaration.statics.pack ++
    packList Ty.pack declaration.parameters ++ declaration.reply.pack

/-- The packed form of `KindDecl.write`. -/
def KindDecl.pack (kind : KindDecl) : Packed :=
  kind.key.pack ++ kind.statics.pack ++ kind.payload.pack ++ kind.index.pack ++
    kind.answer.pack ++ kind.read.pack ++ kind.readArgs.pack

/-- The packed form of `Vocabulary.write`. -/
def Vocabulary.pack (vocabulary : Vocabulary) : Packed :=
  packList TypeDecl.pack vocabulary.types ++ packList FunctionDecl.pack vocabulary.functions ++
    packList OperationDecl.pack vocabulary.operations ++ packList KindDecl.pack vocabulary.kinds

/-- The packed form of `InterfaceBound.write`. -/
def InterfaceBound.pack : InterfaceBound → Packed
  | .queries => packNatural 0
  | .localOnly => packNatural 1
  | .sent => packNatural 2
  | .any => packNatural 3

/-- The packed form of `InterfaceUse.write`. -/
def InterfaceUse.pack : InterfaceUse → Packed
  | .direct index => packNatural 0 ++ packNatural index
  | .hear index => packNatural 1 ++ packNatural index

/-- The packed form of `Interface.write`. -/
def Interface.pack (interface : Interface) : Packed :=
  packList OperationKey.pack interface.keys ++ packList InterfaceUse.pack interface.parameters

/-- The packed form of `Signature.write`. -/
def Signature.pack (signature : Signature) : Packed :=
  packNatural signature.naturals ++ packList Ty.pack signature.parameters ++
    signature.result.pack ++ signature.interface.pack

/-- The packed form of `PackageSignature.write`. -/
def PackageSignature.pack (signature : PackageSignature) : Packed :=
  packNatural signature.naturals ++ packList Ty.pack signature.parameters ++
    signature.state.pack ++ packList OperationKey.pack signature.provides ++
    signature.uses.pack ++ packList Key.pack signature.holds

/-- The packed form of `Expression.write`. -/
def Expression.pack : Expression → Packed
  | .function key statics arguments =>
    packNatural 0 ++ key.pack ++ statics.pack ++ packList packNatural arguments
  | .natural value => packNatural 1 ++ value.pack
  | .boolean value => packNatural 2 ++ packBool value
  | .bytes value => packNatural 3 ++ packBytes value.data.toList
  | .tuple items => packNatural 4 ++ packList packNatural items
  | .project source position => packNatural 5 ++ packNatural source ++ packNatural position
  | .inject position payload => packNatural 6 ++ packNatural position ++ packNatural payload
  | .sequence items => packNatural 7 ++ packList packNatural items
  | .handleName handle => packNatural 8 ++ packNatural handle
  | .namedHandle kind statics name =>
    packNatural 9 ++ kind.pack ++ statics.pack ++ packNatural name

/-- The packed form of `Exit.write`. -/
def Exit.pack : Exit → Packed
  | .stop => packNatural 0
  | .reject => packNatural 1

/-- The packed form of `BranchForm.write`. -/
def BranchForm.pack : BranchForm → Packed
  | .boolean => packNatural 0
  | .natural => packNatural 1
  | .variant => packNatural 2

mutual

/-- The packed form of `Statement.write`. -/
def Statement.pack : Statement → Packed
  | .compute type value => packNatural 0 ++ type.pack ++ value.pack
  | .call type slot naturals arguments =>
    packNatural 1 ++ type.pack ++ packNatural slot ++ packList Size.pack naturals ++
      packList packNatural arguments
  | .op type key statics arguments =>
    packNatural 2 ++ type.pack ++ key.pack ++ statics.pack ++ packList packNatural arguments
  | .exit which => packNatural 3 ++ which.pack
  | .branch type form subject arms =>
    packNatural 4 ++ type.pack ++ form.pack ++ packNatural subject ++
      packNatural arms.length ++ joined (Body.packAll arms)
  | .loop type bound state initial over item body =>
    packNatural 5 ++ type.pack ++ bound.pack ++ state.pack ++ packNatural initial ++
      packList packNatural over ++ item.pack ++ body.pack
  | .search type bound state initial over result body =>
    packNatural 6 ++ type.pack ++ bound.pack ++ state.pack ++ packNatural initial ++
      packList packNatural over ++ result.pack ++ body.pack
  | .run type body package naturals arguments state =>
    packNatural 7 ++ type.pack ++ body.pack ++ packNatural package ++
      packList Size.pack naturals ++ packList packNatural arguments ++ packNatural state
termination_by structural statement => statement

/-- The packed form of `Statement.writeAll`. -/
def Statement.packAll : List Statement → List Packed
  | [] => []
  | statement :: rest => statement.pack :: Statement.packAll rest
termination_by structural statements => statements

/-- The packed form of `Body.write`. -/
def Body.pack : Body → Packed
  | .mk statements result =>
    packNatural statements.length ++ joined (Statement.packAll statements) ++ packNatural result
termination_by structural body => body

/-- The packed form of `Body.writeAll`. -/
def Body.packAll : List Body → List Packed
  | [] => []
  | body :: rest => body.pack :: Body.packAll rest
termination_by structural bodies => bodies

end

/-- The packed form of `Header.write`. -/
def Header.pack (header : Header) : Packed :=
  header.vocabulary.pack ++ packList FamilySignature.pack header.families ++
    packList InterfaceBound.pack header.interfaces ++ packList Signature.pack header.slots ++
    packList PackageSignature.pack header.packages

/-- The packed form of `Def.write`. -/
def Def.pack (code : Def) : Packed :=
  code.toHeader.pack ++ code.signature.pack ++ code.body.pack

/-- The packed form of `Package.writeOperation`. -/
def Package.packOperation (operation : OperationKey × Body) : Packed :=
  operation.1.pack ++ operation.2.pack

/-- The packed form of `Package.writeHeld`. -/
def Package.packHeld (held : Key × Ty) : Packed :=
  held.1.pack ++ held.2.pack

/-- The packed form of `Package.write`. -/
def Package.pack (package : Package) : Packed :=
  package.toHeader.pack ++ packNatural package.naturals ++
    packList Ty.pack package.parameters ++ package.state.pack ++ package.uses.pack ++
    packList Package.packOperation package.operations ++
    packList Package.packHeld package.holds

mutual

/-- The packed form of `Resolved.write`. -/
def Resolved.pack : Resolved → Packed
  | .mk code naturals families interfaces slots packages =>
    code.pack ++ packNatural naturals ++ packList Ty.pack families ++
      packList (packList OperationKey.pack) interfaces ++
      packNatural slots.length ++ joined (Resolved.packSlots slots) ++
      packNatural packages.length ++ joined (ResolvedPackage.packSlots packages)
termination_by structural code => code

/-- The packed form of `Resolved.writeSlots`. -/
def Resolved.packSlots : List (Resolved × List Size) → List Packed
  | [] => []
  | (filler, leading) :: rest =>
    (filler.pack ++ packList Size.pack leading) :: Resolved.packSlots rest
termination_by structural slots => slots

/-- The packed form of `ResolvedPackage.write`. -/
def ResolvedPackage.pack : ResolvedPackage → Packed
  | .mk code naturals families interfaces slots packages =>
    code.pack ++ packNatural naturals ++ packList Ty.pack families ++
      packList (packList OperationKey.pack) interfaces ++
      packNatural slots.length ++ joined (Resolved.packSlots slots) ++
      packNatural packages.length ++ joined (ResolvedPackage.packSlots packages)
termination_by structural code => code

/-- The packed form of `ResolvedPackage.writeSlots`. -/
def ResolvedPackage.packSlots : List (ResolvedPackage × List Size) → List Packed
  | [] => []
  | (filler, leading) :: rest =>
    (filler.pack ++ packList Size.pack leading) :: ResolvedPackage.packSlots rest
termination_by structural packages => packages

end

end

/-! ## The packed forms give the bytes of the writers -/

public section

theorem Key.pack_eq (key : Key) : key.pack = .of key.write := packBytes_eq _

theorem NatExpr.pack_eq (value : NatExpr) : value.pack = .of value.write := by
  induction value <;> simp only [NatExpr.pack, NatExpr.write, packNatural_eq, Packed.of_append, *]

private theorem packNaturals_eq (values : List Nat) :
    packList packNatural values = .of (writeList writeNatural values) :=
  packList_eq packNatural_eq values

mutual

theorem Size.pack_eq : (size : Size) → size.pack = .of size.write
  | .mk terms => by
    simp only [Size.pack, Size.write, packNatural_eq, Packed.of_append, Term.packAll_eq terms]

theorem Term.packAll_eq : (terms : List Term) →
    joined (Term.packAll terms) = .of (Term.writeAll terms)
  | [] => rfl
  | term :: rest => by
        simp only [Term.packAll, joined_cons, Term.writeAll, Packed.of_append, Term.pack_eq term,
          Term.packAll_eq rest]

theorem Term.pack_eq : (term : Term) → term.pack = .of term.write
  | .mk coefficient atoms exponent => by
    simp only [Term.pack, Term.write, packNatural_eq, Packed.of_append, Atom.packAll_eq atoms,
      Size.pack_eq exponent]

theorem Atom.packAll_eq : (atoms : List Atom) →
    joined (Atom.packAll atoms) = .of (Atom.writeAll atoms)
  | [] => rfl
  | atom :: rest => by
        simp only [Atom.packAll, joined_cons, Atom.writeAll, Packed.of_append, Atom.pack_eq atom,
          Atom.packAll_eq rest]

theorem Atom.pack_eq : (atom : Atom) → atom.pack = .of atom.write
  | .parameter _ => by simp only [Atom.pack, Atom.write, packNatural_eq, Packed.of_append]
  | .index _ => by simp only [Atom.pack, Atom.write, packNatural_eq, Packed.of_append]
  | .select _ position => by
    simp only [Atom.pack, Atom.write, packNatural_eq, packNaturals_eq, Packed.of_append,
      Size.pack_eq position]
  | .sum body count => by
    simp only [Atom.pack, Atom.write, packNatural_eq, Packed.of_append, Size.pack_eq body,
      Size.pack_eq count]

end

mutual

theorem Ty.pack_eq : (type : Ty) → type.pack = .of type.write
  | .bool | .nat | .bytes => by simp only [Ty.pack, Ty.write, packNatural_eq]
  | .bounded bound => by
    simp only [Ty.pack, Ty.write, packNatural_eq, Packed.of_append, Size.pack_eq]
  | .primitive key => by
    simp only [Ty.pack, Ty.write, packNatural_eq, Packed.of_append, Key.pack_eq]
  | .sequence item length => by
    simp only [Ty.pack, Ty.write, packNatural_eq, Packed.of_append, Ty.pack_eq item, Size.pack_eq]
  | .tuple items | .variant items => by
    simp only [Ty.pack, Ty.write, packNatural_eq, Packed.of_append, Ty.packAll_eq items]
  | .parameter _ _ => by
    simp only [Ty.pack, Ty.write, packNatural_eq, Packed.of_append, packList_eq Size.pack_eq]
  | .handle _ _ types => by
    simp only [Ty.pack, Ty.write, packNatural_eq, Packed.of_append, Key.pack_eq, packList_eq
      Size.pack_eq, Ty.packAll_eq types]

theorem Ty.packAll_eq : (types : List Ty) → joined (Ty.packAll types) = .of (Ty.writeAll types)
  | [] => rfl
  | type :: rest => by
    simp only [Ty.packAll, joined_cons, Ty.writeAll, Packed.of_append, Ty.pack_eq type,
      Ty.packAll_eq rest]

end

theorem TypeClass.pack_eq (value : TypeClass) : value.pack = .of value.write := by
  cases value <;> simp only [TypeClass.pack, TypeClass.write, packNatural_eq]

theorem FamilySignature.pack_eq (value : FamilySignature) : value.pack = .of value.write := by
  simp only [FamilySignature.pack, FamilySignature.write, packNatural_eq, Packed.of_append,
    TypeClass.pack_eq]

theorem StaticSignature.pack_eq (value : StaticSignature) : value.pack = .of value.write := by
  simp only [StaticSignature.pack, StaticSignature.write, packNatural_eq, Packed.of_append,
    packList_eq FamilySignature.pack_eq]

theorem OperationStatics.pack_eq (value : OperationStatics) : value.pack = .of value.write := by
  simp only [OperationStatics.pack, OperationStatics.write, packNatural_eq, Packed.of_append,
    packList_eq TypeClass.pack_eq]

theorem StaticArgs.pack_eq (value : StaticArgs) : value.pack = .of value.write := by
  simp only [StaticArgs.pack, StaticArgs.write, Packed.of_append, packList_eq Size.pack_eq,
    packList_eq Ty.pack_eq]

theorem TypeDecl.pack_eq (value : TypeDecl) : value.pack = .of value.write := by
  simp only [TypeDecl.pack, TypeDecl.write, packBool_eq, Packed.of_append, Key.pack_eq]

theorem FunctionDecl.pack_eq (value : FunctionDecl) : value.pack = .of value.write := by
  simp only [FunctionDecl.pack, FunctionDecl.write, packBool_eq, Packed.of_append, Key.pack_eq,
    StaticSignature.pack_eq, Ty.pack_eq, packList_eq Ty.pack_eq]

theorem KindOperation.pack_eq (value : KindOperation) : value.pack = .of value.write := by
  cases value <;> simp only [KindOperation.pack, KindOperation.write, packNatural_eq]

theorem OperationKey.pack_eq (value : OperationKey) : value.pack = .of value.write := by
  cases value <;> simp only [OperationKey.pack, OperationKey.write, packNatural_eq,
    Packed.of_append, Key.pack_eq, KindOperation.pack_eq]

theorem OperationDecl.pack_eq (value : OperationDecl) : value.pack = .of value.write := by
  simp only [OperationDecl.pack, OperationDecl.write, Packed.of_append, OperationKey.pack_eq,
    OperationStatics.pack_eq, Ty.pack_eq, packList_eq Ty.pack_eq]

theorem KindDecl.pack_eq (value : KindDecl) : value.pack = .of value.write := by
  simp only [KindDecl.pack, KindDecl.write, Packed.of_append, Key.pack_eq,
    OperationStatics.pack_eq, StaticArgs.pack_eq, Ty.pack_eq]

theorem Vocabulary.pack_eq (value : Vocabulary) : value.pack = .of value.write := by
  simp only [Vocabulary.pack, Vocabulary.write, Packed.of_append, packList_eq TypeDecl.pack_eq,
    packList_eq FunctionDecl.pack_eq, packList_eq OperationDecl.pack_eq,
    packList_eq KindDecl.pack_eq]

theorem InterfaceBound.pack_eq (value : InterfaceBound) : value.pack = .of value.write := by
  cases value <;> simp only [InterfaceBound.pack, InterfaceBound.write, packNatural_eq]

theorem InterfaceUse.pack_eq (value : InterfaceUse) : value.pack = .of value.write := by
  cases value <;> simp only [InterfaceUse.pack, InterfaceUse.write, packNatural_eq,
    Packed.of_append]

theorem Interface.pack_eq (value : Interface) : value.pack = .of value.write := by
  simp only [Interface.pack, Interface.write, Packed.of_append,
    packList_eq OperationKey.pack_eq, packList_eq InterfaceUse.pack_eq]

theorem Signature.pack_eq (value : Signature) : value.pack = .of value.write := by
  simp only [Signature.pack, Signature.write, packNatural_eq, Packed.of_append, Ty.pack_eq,
    Interface.pack_eq, packList_eq Ty.pack_eq]

theorem PackageSignature.pack_eq (value : PackageSignature) : value.pack = .of value.write := by
  simp only [PackageSignature.pack, PackageSignature.write, packNatural_eq, Packed.of_append,
    Ty.pack_eq, Interface.pack_eq, packList_eq Ty.pack_eq, packList_eq OperationKey.pack_eq,
    packList_eq Key.pack_eq]

theorem Expression.pack_eq (value : Expression) : value.pack = .of value.write := by
  cases value <;> simp only [Expression.pack, Expression.write, packNatural_eq, packBool_eq,
    packBytes_eq, Packed.of_append, packNaturals_eq, Key.pack_eq, StaticArgs.pack_eq,
    NatExpr.pack_eq]

theorem Exit.pack_eq (value : Exit) : value.pack = .of value.write := by
  cases value <;> simp only [Exit.pack, Exit.write, packNatural_eq]

theorem BranchForm.pack_eq (value : BranchForm) : value.pack = .of value.write := by
  cases value <;> simp only [BranchForm.pack, BranchForm.write, packNatural_eq]

mutual

theorem Statement.pack_eq : (statement : Statement) → statement.pack = .of statement.write
  | .compute _ _ | .call _ _ _ _ | .op _ _ _ _ | .exit _ => by
    simp only [Statement.pack, Statement.write, packNatural_eq, Packed.of_append, Ty.pack_eq,
      Expression.pack_eq, packList_eq Size.pack_eq, packNaturals_eq, OperationKey.pack_eq,
      StaticArgs.pack_eq, Exit.pack_eq]
  | .branch _ _ _ arms => by
    simp only [Statement.pack, Statement.write, packNatural_eq, Packed.of_append, Ty.pack_eq,
      BranchForm.pack_eq, Body.packAll_eq arms]
  | .loop _ _ _ _ _ _ body | .search _ _ _ _ _ _ body | .run _ body _ _ _ _ => by
    simp only [Statement.pack, Statement.write, packNatural_eq, Packed.of_append, Ty.pack_eq,
      Size.pack_eq, packList_eq Size.pack_eq, packNaturals_eq, Body.pack_eq body]

theorem Statement.packAll_eq : (statements : List Statement) →
    joined (Statement.packAll statements) = .of (Statement.writeAll statements)
  | [] => rfl
  | statement :: rest => by
    simp only [Statement.packAll, joined_cons, Statement.writeAll, Packed.of_append,
      Statement.pack_eq statement, Statement.packAll_eq rest]

theorem Body.pack_eq : (body : Body) → body.pack = .of body.write
  | .mk statements _ => by
    simp only [Body.pack, Body.write, packNatural_eq, Packed.of_append,
      Statement.packAll_eq statements]

theorem Body.packAll_eq : (bodies : List Body) →
    joined (Body.packAll bodies) = .of (Body.writeAll bodies)
  | [] => rfl
  | body :: rest => by
    simp only [Body.packAll, joined_cons, Body.writeAll, Packed.of_append, Body.pack_eq body,
      Body.packAll_eq rest]

end

theorem Header.pack_eq (value : Header) : value.pack = .of value.write := by
  simp only [Header.pack, Header.write, Packed.of_append, Vocabulary.pack_eq,
    packList_eq FamilySignature.pack_eq, packList_eq InterfaceBound.pack_eq,
    packList_eq Signature.pack_eq,
    packList_eq PackageSignature.pack_eq]

theorem Def.pack_eq (value : Def) : value.pack = .of value.write := by
  simp only [Def.pack, Def.write, Packed.of_append, Header.pack_eq, Signature.pack_eq,
    Body.pack_eq]

theorem Package.packOperation_eq (operation : OperationKey × Body) :
    packOperation operation = .of (writeOperation operation) := by
  simp only [packOperation, writeOperation, Packed.of_append, OperationKey.pack_eq, Body.pack_eq]

theorem Package.packHeld_eq (held : Key × Ty) : packHeld held = .of (writeHeld held) := by
  simp only [packHeld, writeHeld, Packed.of_append, Key.pack_eq, Ty.pack_eq]

theorem Package.pack_eq (value : Package) : value.pack = .of value.write := by
  simp only [Package.pack, Package.write, packNatural_eq, Packed.of_append, Header.pack_eq,
    Ty.pack_eq, Interface.pack_eq, packList_eq Ty.pack_eq, packList_eq Package.packOperation_eq,
    packList_eq Package.packHeld_eq]

mutual

theorem Resolved.pack_eq : (code : Resolved) → code.pack = .of code.write
  | .mk code _ _ _ slots packages => by
    simp only [Resolved.pack, Resolved.write, packNatural_eq, Packed.of_append, code.pack_eq,
      packList_eq Ty.pack_eq, packList_eq (packList_eq OperationKey.pack_eq),
      Resolved.packSlots_eq slots, ResolvedPackage.packSlots_eq packages]

theorem Resolved.packSlots_eq : (slots : List (Resolved × List Size)) →
    joined (Resolved.packSlots slots) = .of (Resolved.writeSlots slots)
  | [] => rfl
  | (filler, _) :: rest => by
    simp only [Resolved.packSlots, joined_cons, Resolved.writeSlots, Packed.of_append,
      Resolved.pack_eq filler, packList_eq Size.pack_eq, Resolved.packSlots_eq rest]

theorem ResolvedPackage.pack_eq : (code : ResolvedPackage) → code.pack = .of code.write
  | .mk code _ _ _ slots packages => by
    simp only [ResolvedPackage.pack, ResolvedPackage.write, packNatural_eq, Packed.of_append,
      code.pack_eq, packList_eq Ty.pack_eq, packList_eq (packList_eq OperationKey.pack_eq),
      Resolved.packSlots_eq slots, ResolvedPackage.packSlots_eq packages]

theorem ResolvedPackage.packSlots_eq : (slots : List (ResolvedPackage × List Size)) →
    joined (ResolvedPackage.packSlots slots) = .of (ResolvedPackage.writeSlots slots)
  | [] => rfl
  | (filler, _) :: rest => by
    simp only [ResolvedPackage.packSlots, joined_cons, ResolvedPackage.writeSlots, Packed.of_append,
      ResolvedPackage.pack_eq filler, packList_eq Size.pack_eq,
      ResolvedPackage.packSlots_eq rest]

end

end

end Quod.Datum
