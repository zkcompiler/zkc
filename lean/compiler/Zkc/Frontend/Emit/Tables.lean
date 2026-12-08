module

public import Zkc.Frontend.Basic.CompileM
import Zkc.Frontend.Emit.Bindings
import Zkc.Frontend.Semantics.StandardTypes
import Zkc.Frontend.Static.Basic
import Zkc.Frontend.Static.Types

public section
set_option autoImplicit false

namespace Zkc.Frontend.Typing

open Zkc.Vocabulary.Project

open Static Emit

local instance : Repr Exhaustion where
  reprPrec exhaustion prec := reprPrec exhaustion.describe prec

inductive EmitFailure where
  | waiting (reason : String)
  | defect (message : String)
  | noCoreForm (reason : String)
  | exhausted (exhaustion : Exhaustion)
  deriving Inhabited, Repr

abbrev EmitM := ReaderT Compile.State (Except EmitFailure)

def defect {α : Type} (message : String) : EmitM α := throw (.defect message)

/-- Resolve each aggregate against its actual source declaration. A recursive aggregate
would have an infinite Core type. Only the current expansion path counts as a cycle. -/
partial def toTy (type : ClosedType) (active : List InstanceId := []) : EmitM LinkedType := do
  let fields (ts : Array ClosedType) (path : List InstanceId) := do
    return (← ts.toList.mapM fun t => toTy t path).foldr Core.Tys.cons .nil
  match type with
  | .bool => return .bool
  | .nat => return .nat
  | .index n => return .fin n
  | .seq item n => return .seq (← toTy item active) n
  | .tuple items _ => return .tuple (← fields items active)
  | .record i | .variant i =>
    if active.contains i then throw (.noCoreForm s!"recursive aggregate at instance {i}")
    match type, (← read).table.content? i with
    | .record _, some (.record linear members) =>
      return .record ⟨i⟩ linear (← fields (members.map (·.2)) (i :: active))
    | .variant _, some (.variant variants) =>
      return .variant ⟨i⟩ (← fields (variants.map fun (_, ts) => payloadType ts) (i :: active))
    | _, _ => defect s!"missing aggregate declaration for instance {i}"
  | .nonzero _ | .nominal .. =>
    -- A handle and a claim are a type of the project here: a function that names one in its
    -- signature is checked for its facts and is applied by no deployed code (OR2). A protocol
    -- body has such a value by its parts (`viewTy`) and never by this type.
    if let some t := StandardNames.typeOf? type then return t.mapNominal Sum.inl
    return .nominal (.inr (parameterOfType type))
  | .rational | .specification _ => throw (.noCoreForm "specification type in executable code")
  | .opaque .. => throw (.waiting "an unresolved module member in executable code")

/-! ## Handles and claims

A value with a handle or a claim of an oracle in it is no one value of a stored program. It has
three parts, each held by the roles that the placement `@H -> R` gives it:

- the shared part, at the roles of `H` and at the reader `R`: the token of a handle, and every
  leaf that is no handle and no claim;
- the holders' part, at the roles of `H`: of a handle the pair of what the commitment keeps and
  the data, of a claim the pair of what the commitment keeps and the position;
- the reader's part, at `R`: of a claim the linear record of the token, the position and the row.

A tuple and a collection have the tuple and the collection of each part. A part with nothing in
it is the unit, and a value whose type has no such part at all has no name for it.

The names of a kind are functions of its module instance: the sealed name of its token and the
key of its claims are the instance, and the keys of its three requests follow it. Under no
commitment scheme the token is a number that the world gives, and what the commitment keeps, the
proof of an opening, the keys and the blinding are the unit.
-/

/-- A part of a value with a handle or a claim in it. -/
inductive View where
  | shared
  | holders
  | reader
  deriving BEq, Repr, Inhabited

def View.all : List View := [.shared, .holders, .reader]

/-- The roles that hold a part of a value placed at `roles` with the reader `reader`. -/
def View.roles (roles : List Nat) (reader : Nat) : View → List Nat
  | .shared => roles
  | .holders => roles.erase reader
  | .reader => if roles.contains reader then [reader] else []

/-- Whether a value of the type has the part. -/
partial def hasView (view : View) (type : ClosedType) : Bool :=
  if !type.placed then view == .shared else
  match type with
  | .nominal "oracle.handle" _ => view != .reader
  | .nominal "oracle.claim" _ => view != .shared
  | .seq element _ => hasView view element
  | .tuple components _ => components.any (hasView view)
  | _ => false

def unitTy : LinkedType := .tuple .nil

/-- The three requests of a kind of oracle. -/
inductive OracleRequest where
  | commit
  | opening
  | check

/-- The key of a request of the kind at the module instance `kind`. -/
def OracleRequest.key (kind : InstanceId) : OracleRequest → Core.Key
  | .commit => ⟨3 * kind⟩
  | .opening => ⟨3 * kind + 1⟩
  | .check => ⟨3 * kind + 2⟩

/-- The token of the kind: a number under the sealed name of the kind. -/
def tokenTy (kind : InstanceId) : LinkedType := .sealed ⟨kind⟩ .nat

/-- What a commitment keeps at the holder, the proof of an opening, a key and a blinding: the
unit, under no commitment scheme. -/
def keptTy : LinkedType := unitTy
def proofTy : LinkedType := unitTy

/-- The types of a kind: its data, its positions and its rows. -/
structure KindTypes where
  data : LinkedType
  position : LinkedType
  row : LinkedType

def kindTypes (kind : InstanceId) : EmitM KindTypes := do
  let some (.«module» _ members) := (← read).table.content? kind
    | throw (.waiting "a kind of oracle that is a module parameter, in executable code")
  let member (name : String) : EmitM LinkedType := do
    match members.find? (·.1 == name) with
    | some (_, .type type) => toTy type
    | _ => throw (.waiting s!"the type member `{name}` of a kind of oracle, in executable code")
  return ⟨← member "Data", ← member "Position", ← member "Row"⟩

def kindOf (type : ClosedType) : EmitM InstanceId := do
  let .nominal _ #[.«module» kind] := type | defect "a handle or a claim without its kind"
  return kind

/-- The type of the claims of a kind at their reader: the linear record of the token, the
position and the row, under the key of the kind. -/
def claimTy (kind : InstanceId) (types : KindTypes) : LinkedType :=
  .record ⟨kind⟩ true (.cons (tokenTy kind) (.cons types.position (.cons types.row .nil)))

/-- The type of a part of a value with a handle or a claim in it. -/
partial def viewTy (view : View) (type : ClosedType) : EmitM LinkedType := do
  unless hasView view type do return unitTy
  unless type.placed do return ← toTy type
  match type with
  | .nominal "oracle.handle" _ =>
    let kind ← kindOf type
    match view with
    | .shared => return tokenTy kind
    | _ => return .tuple (.cons keptTy (.cons (← kindTypes kind).data .nil))
  | .nominal "oracle.claim" _ =>
    let kind ← kindOf type
    let types ← kindTypes kind
    match view with
    | .holders => return .tuple (.cons keptTy (.cons types.position .nil))
    | _ => return claimTy kind types
  | .seq element size => return .seq (← viewTy view element) size
  | .tuple components _ =>
    return .tuple ((← components.toList.mapM (viewTy view)).foldr Core.Tys.cons .nil)
  | _ => defect "a part of a type that has no handle and no claim"

def primitiveSignature (row : Row) : EmitM PrimitiveSignature := do
  return ⟨← row.inputs.toList.mapM (toTy ·), ← row.outputs.toList.mapM (toTy ·)⟩

/-- Check the declared source ABI before choosing the owner of an executable row. -/
def standardKey? (row : Row) : EmitM (Option Zkc.Vocabulary.RowKey) := do
  let request : RowRequest := ⟨row.key.name, row.key.statics⟩
  if let some expected := rowOf? request then
    unless sameRowSignature row expected do defect s!"conflicting signature of {request.name}"
    if let some key := StandardRow.resolve request then
      if (Zkc.Vocabulary.row key).isSome then return some key
  else if reservedRow request.name then
    defect s!"invalid static arguments of {request.name}"
  match row.kind with
  | .pure => return none
  | .sampling => throw (.noCoreForm s!"sampling law {request.name} in local code")
  | .restricted _ => throw (.noCoreForm s!"unresolved domain of {request.name}")

def linkRow (b : Bindings) (row : Row) : EmitM Bindings := do
  if (← standardKey? row).isSome then return b
  match b.insert (primitiveName row.key) (← primitiveSignature row) with
  | .ok next => return next
  | .error k => defect s!"conflicting primitive declarations for {k.name}"

def rowKey (b : Bindings) (row : Row) : EmitM b.vocabulary.RowKey := do
  if let some k ← standardKey? row then return .inl k
  let key := primitiveName row.key
  unless b.signature key = some (← primitiveSignature row) do
    defect s!"missing or incompatible primitive binding for {key.name}"
  return .inr key

end Zkc.Frontend.Typing
