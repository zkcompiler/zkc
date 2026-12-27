module

public meta import Lean.Elab.Term
public meta import Quod.Bytes.Digest
public meta import Quod.Codec.Digest
public meta import Quod.Codec.Instance

/-!
# Code in hand as words

A second text of code in hand, which does not come from its canonical bytes: the names of the
constructors and fields of the data, with the naturals, keys and bytes that they hold. Lean
derives the printers, so no name here is written by hand, and a reader in another language that
takes one tag for another gives other words for the same bytes.

`language` is the list of the forms of the data, read off their declarations: a line for each
constructor and each structure, with the names of its parts in order.
-/

namespace QuodTests.Codec

open Quod.Datum

public meta section

/-! ## The words of a value -/

/-- The bytes of a key as text where each is a letter, a digit or one of `.`, `_`, `-` and `/`,
and in hexadecimal otherwise. -/
def keyWord (key : Key) : String :=
  let plain := key.bytes.data.all fun byte =>
    byte < 128 && ((Char.ofNat byte.toNat).isAlphanum || "._-/".contains (Char.ofNat byte.toNat))
  if plain then "key:" ++ String.ofList (key.bytes.data.toList.map (Char.ofNat ·.toNat))
  else "key:0x" ++ Bytes.hex key.bytes

instance (priority := high) : Repr Key := ⟨fun key _ => keyWord key⟩

instance : Repr ByteArray := ⟨fun bytes _ => "bytes:" ++ Bytes.hex bytes⟩

deriving instance Repr for NatExpr
deriving instance Repr for Atom, Term, Size
deriving instance Repr for Ty
deriving instance Repr for TypeClass, FamilySignature, StaticSignature, OperationStatics,
  StaticArgs, TypeDecl, FunctionDecl, KindOperation, OperationKey, OperationDecl, KindDecl,
  Vocabulary
deriving instance Repr for InterfaceBound, InterfaceUse, Interface, Signature, PackageSignature,
  Expression, Exit, BranchForm
deriving instance Repr for Statement, Body
deriving instance Repr for Header, Def, Package
deriving instance Repr for Resolved, ResolvedPackage

/-! The records of a deployment and of an instance. A digest and a purpose are written as bytes. -/

instance (priority := high) : Repr DigestNumber :=
  ⟨fun digest _ => "digest:" ++ Bytes.hex digest.write.toByteArray⟩

instance (priority := high) : Repr (List UInt8) :=
  ⟨fun bytes _ => "bytes:" ++ Bytes.hex bytes.toByteArray⟩

deriving instance Repr for UnitName, Implementation, UnitUse, CommitmentUse, Carrier,
  DeploymentChoices, Pin, ClosedDeployment, InstanceRecord

/-- The derived text of a value as words. It has no round brackets, since a constructor has a
fixed number of parts, and the header of a definition or of a package is named `header`. -/
def wordsOf {α : Type} [Repr α] (value : α) : List String :=
  let spaced := (toString (repr value)).foldl (init := "") fun text c =>
    if c == '(' || c == ')' || c == '\n' then text.push ' '
    else if "[]{},".contains c then ((text.push ' ').push c).push ' '
    else text.push c
  let words := (spaced.replace "Quod.Datum." "").splitOn " "
  words.filterMap fun word =>
    if word == "" then none else if word == "toHeader" then some "header" else some word

/-- The words of a value, one space between two. -/
def words {α : Type} [Repr α] (value : α) : String :=
  String.intercalate " " (wordsOf value)

#guard words (Statement.compute (.tuple [.bool, .bounded (.parameter 2)]) (.project 4 1)) ==
  "Statement.compute Ty.tuple [ Ty.bool , Ty.bounded Size.mk [ Term.mk 1 [ Atom.parameter 2 ] " ++
    "Size.mk [ ] ] ] Expression.project 4 1"
#guard words (TypeDecl.mk key% "group/scalar" true) ==
  "{ key := key:group/scalar , coin := true }"
#guard words (Expression.bytes ⟨#[0, 171]⟩) == "Expression.bytes bytes:00ab"
#guard words key% "a b" == "key:0x612062"
#guard words (Carrier.line [2, 171] ⟨key% "line", ⟨key% "transport", 1⟩, [1], []⟩) ==
  "Carrier.line bytes:02ab { key := key:line , unit := { key := key:transport , version := 1 } " ++
    ", arguments := [ 1 ] , implementations := [ ] }"
#guard words (Pin.mk 1 0) == "{ declarations := digest:" ++ String.ofList (List.replicate 63 '0') ++
  "1 , meaning := digest:" ++ String.ofList (List.replicate 64 '0') ++ " }"

/-! ## The forms of the language -/

section

open Lean Elab Meta

/-- The forms of some types and of every type of the data that is a part of one, sorted. A key, a
digest and a sequence of bytes have no form: they are written as their bytes. Each type is recorded
as used, since the strings that are made of it do not name it. -/
def formsFrom (roots : List Name) : MetaM (List String) := do
  let mut lines : Array String := #[]
  let mut seen : NameSet := NameSet.empty.insert ``Key |>.insert ``Digest
  let mut waiting := roots
  while !waiting.isEmpty do
    let type := waiting.head!
    waiting := waiting.tail!
    if seen.contains type then continue
    seen := seen.insert type
    let some (.inductInfo info) := (← getEnv).find? type | continue
    recordExtraModUseFromDecl (isMeta := false) type
    let own := type.getString!
    for constructor in info.ctors do
      let (parts, below) ← forallTelescope (← getConstInfo constructor).type fun parts _ => do
        let names ← parts.mapM fun part => return (← part.fvarId!.getUserName).toString
        let types ← parts.mapM fun part => return (← inferType part).getUsedConstants
        return (names.toList, types.toList.flatMap Array.toList)
      let named := parts.map fun part => if part == "toHeader" then "header" else part
      let form := if isStructure (← getEnv) type then own else s!"{own}.{constructor.getString!}"
      lines := lines.push (String.intercalate " " (form :: named))
      waiting := waiting ++ below.filter (`Quod.Datum).isPrefixOf
  return (lines.qsort (· < ·)).toList

/-- The forms of some types and of their parts, as a list of strings. -/
elab "forms_of% " types:ident+ : term => do
  return toExpr (← formsFrom (← types.mapM (realizeGlobalConstNoOverloadWithInfo ·)).toList)

end

/-- The forms of code in hand, of a node and of the record of an instance: a line for each, its name
and then the names of its parts. -/
def language : List String := forms_of% Resolved Node InstanceRecord

/-- The forms of code in hand that are constructors of a type with a choice, by name: each is a word
of a value that holds it. -/
def constructors : List String :=
  ((forms_of% Resolved).map fun form => (form.splitOn " ").head!).filter (·.contains '.')

#guard language.contains "Statement.loop type bound state initial over item body"
#guard language.contains "Def header signature body"
#guard language.contains "Node part naturals families interfaces slots packages"
#guard language.contains "DeploymentChoices format carrier commitments uses"
#guard constructors.contains "BranchForm.variant"

end

end QuodTests.Codec
