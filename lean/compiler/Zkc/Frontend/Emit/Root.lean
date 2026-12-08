module

public import Zkc.Frontend.Emit.Named
import Zkc.Core.Evidence.ProtocolReadback
import Zkc.Frontend.Emit.Definitions
import Zkc.Frontend.Emit.Dependencies
import Zkc.Frontend.Emit.NamedProtocol

public section
set_option autoImplicit false
namespace Zkc.Frontend.Emit

open Zkc.Vocabulary.Project
open Static
open Typing (EmitM EmitFailure)

inductive ReachableBody where
  | fn (body : Typed.FunctionBody) (result : ClosedType)
  | protocol (body : Typed.ProtocolBody) (roles : Typed.Roles)
  /-- A function bound to a row, asked for as a root: the row that it applies. -/
  | row (row : Typing.Row)
  deriving Inhabited

structure Reachable where
  bindings : Bindings := {}
  bodies : Array (InstanceId × ReachableBody) := #[]
  visited : Std.HashSet InstanceId := {}

/-- The root currently undergoing its per-definition check already has a numbered
protocol tree. A waiting dependency cannot enter an executable package. A function bound to a
row has no body of its own (a caller applies the row), except where it is a root that is
`named`: the package then holds a definition that applies the row, for who names the function
without calling it, as the declaration of a scheme does. Only a pure row has one. -/
def runtimeBody (inst : InstanceId) (named : Bool := false) : EmitM ReachableBody := do
  let results := (← read).results
  match results.body? inst, named with
  | some (.row id), true =>
    let some row := results.rows[id]? | Typing.defect s!"missing primitive row {id}"
    unless row.kind matches .pure do
      throw (.noCoreForm s!"the row {row.key.name} is not pure: no definition applies it alone")
    return .row row
  | some (.waiting reason), _ => throw (.waiting reason)
  | some (.exhausted exhaustion), _ => throw (.exhausted exhaustion)
  | some .failed, _ => throw (.waiting s!"rejected source instance {inst}")
  | some (.done fn), _ =>
    if let some why := fn.waiting then throw (.waiting why)
    if fn.external.isSome then throw (.noCoreForm s!"external function {fn.name}")
    let some tree := results.trees.result? inst | Typing.defect s!"missing function tree {inst}"
    let .function body := tree.body | Typing.defect s!"expected function {inst}"
    let #[result] := fn.outputs | Typing.defect s!"function {inst} needs one result"
    return .fn body result
  | bodyState, _ =>
    if let some (.protocol code) := bodyState then
      if let some why := code.waiting then throw (.waiting why)
    let some checked := results.checked? inst | throw (.waiting s!"no checked protocol {inst}")
    let .protocol body := checked.definition.body | Typing.defect s!"expected protocol {inst}"
    return .protocol body checked.roles

partial def visit (inst : InstanceId) (active : List InstanceId) (found : Reachable)
    (named : Bool := false) : EmitM Reachable := do
  if found.visited.contains inst then return found
  if active.contains inst then Typing.defect s!"cyclic dependency of instance {inst}"
  let source ← runtimeBody inst named
  let (calls, protocols) := match source with
    | .fn fn _ => (calledIn fn, #[])
    | .protocol body _ => (protocolFunctions body, appliedIn #[] body.statements)
    | .row _ => (#[], #[])
  let bindings ← match source with
    | .row row => Typing.linkRow found.bindings row
    | _ => bindCalls found.bindings calls
  let mut next := {found with bindings}
  let results := (← read).results
  for callee in calls do
    if let some (.row _) := results.body? callee then continue
    next ← visit callee (inst :: active) next
  for callee in protocols do next ← visit callee (inst :: active) next
  return { next with bodies := next.bodies.push (inst, source), visited := next.visited.insert inst }

structure DefinitionOrigin where
  definition : Core.Key
  nodes : Array Typed.NodeId
  specification : Array Named.ApplicationArguments
  dynamicLoops : Array (Core.Key × List Core.Role)

/-- The emitted definitions and their source-level attachments share the concrete keys.
Admission is given its explicit specification association by the consumer. -/
structure RootEmission where
  bindings : Bindings
  named : Core.NamedProgram bindings.vocabulary
  origins : Array DefinitionOrigin

def RootEmission.package (e : RootEmission) (association : Core.Association) : SourcePackage :=
  ⟨e.bindings,e.named,association⟩

/-- The definitions that roots reach, in one package: what the first root reaches in the order
of its own package, then what each later root adds. A definition that two roots reach is there
once, and the bindings are those that any of them links. With `named`, a root that is bound
to a row is a definition that applies the row. -/
def emitReachableFrom (roots : List InstanceId) (named : Bool := false) : EmitM RootEmission := do
  let found ← roots.foldlM (fun found root => visit root [] found named) {}
  let context ← bodyContext found.bindings
  let mut definitions := #[]
  let mut origins := #[]
  for (inst, source) in found.bodies do
    let key : Core.Key := ⟨inst⟩
    let (definition, nodes, specification, dynamicLoops) ← match source with
      | .fn body out => do
        let (definition, nodes) ← Named.functionDefinition context key out body
        pure (definition, nodes, #[], #[])
      | .protocol body roles => do
        let result ← Named.emitProtocol context ⟨roles,body.roster⟩ key body
        pure (result.definition, result.sourceNodes, result.specification, result.dynamicLoops)
      | .row row => do
        let inputs ← row.inputs.toList.mapM (Typing.toTy ·)
        let outputs ← row.outputs.toList.mapM (Typing.toTy ·)
        let parameters := List.range inputs.length
        let results := (List.range outputs.length).map (· + inputs.length)
        let applied : Core.LocalRaw found.bindings.vocabulary := .row (← Typing.rowKey found.bindings row)
        pure (.fn key inputs outputs false ⟨[], []⟩
          (.mk parameters [.op ⟨1⟩ results applied parameters] results), #[], #[], #[])
    definitions := definitions.push definition
    origins := origins.push ⟨key,nodes,specification,dynamicLoops⟩
  return ⟨found.bindings,⟨definitions.toList⟩,origins⟩

def emitReachable (root : InstanceId) : EmitM RootEmission := emitReachableFrom [root]

/-- Physical block paths from one typed definition. The source records static iteration
numbers and an instruction key. Two candidates at that coordinate make resolution fail. -/
structure SiteAddresses where
  paths : Std.HashMap (List Nat × Nat) (Option (List (Core.Key × Nat))) := {}

def SiteAddresses.ofAddresses (addresses : List (List (Core.Key × Nat) × Core.Key)) : SiteAddresses := Id.run do
  let mut found : SiteAddresses := {}
  for (blocks, key) in addresses do
    let coordinate := (blocks.map Prod.snd, key.number)
    found := ⟨found.paths.insert coordinate (if found.paths.contains coordinate then none else some blocks)⟩
  return found

def SiteAddresses.forProtocol {V : Core.Vocabulary} (p : Core.Typed V) (key : Core.Key) : Option SiteAddresses := do
  let ⟨_, member⟩ ← p.findProtocol key
  let entry := p.defs.protocolEntry p.distinct member
  return ofAddresses (entry.body.addresses [])

def SiteAddresses.resolve (index : SiteAddresses) (entry : Typing.SiteEntry) :
    Option (List (Core.Key × Nat) × Core.Key) := do
  let key ← entry.instruction
  let blocks ← (index.paths[(entry.iteration.toList, key)]?).join
  return (blocks, ⟨key⟩)

end Zkc.Frontend.Emit

namespace Zkc.Frontend.Typing

def emitRoot (state : Compile.State) (root : InstanceId) : Except EmitFailure Emit.RootEmission :=
  (Emit.emitReachable root).run { toState := state }

/-- The package of several roots of one state (`Emit.emitReachableFrom`). -/
def emitRoots (state : Compile.State) (roots : List InstanceId) :
    Except EmitFailure Emit.RootEmission :=
  (Emit.emitReachableFrom roots).run { toState := state }

/-- The package of the definitions that a declaration names, with what they reach: a named
function that is bound to a row is a definition that applies the row. `commitments` is the
commitment of each kind of oracle under the scheme that the declaration is of. -/
def emitNamed (state : Compile.State) (roots : List InstanceId)
    (commitments : Std.HashMap InstanceId KindCommitment := {}) :
    Except EmitFailure Emit.RootEmission :=
  (Emit.emitReachableFrom roots (named := true)).run { toState := state, commitments }

end Zkc.Frontend.Typing
