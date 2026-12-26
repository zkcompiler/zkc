module

public import Quod.Frontend.Protocol

/-!
# Relations in a text

`relation R of S: e` says which witnesses are witnesses of a claim of the protocol `S`. The claim is
what everyone is given at the ports of `S`, and the witness what its one role beside the public
verifier is given. The body reads the ports and the static naturals of `S` by their names, gives a
truth value and asks nothing.

A relation is no definition: no name of a function stands for it, and a body does not call it.
-/

namespace Quod.Frontend

open Quod.Datum

@[expose] public section

/-- The role of a protocol whose input is the witness of a relation: the one beside a public
verifier that is given nothing alone. -/
def ProtocolDefinition.prover? (protocol : ProtocolDefinition) : Option Nat :=
  let (verifiers, provers) := protocol.code.signature.roles.zipIdx.partition (·.1.publicVerifier)
  match verifiers, provers with
  | [(_, verifier)], [(_, prover)] =>
    if protocol.ports.any (·.who = some verifier) then none else some prover
  | _, _ => none

/-- **The relation that a declaration gives.** The names of the protocol are in scope, so a
declaration that stands between the two and has one of them is refused at the name of the
protocol. -/
def relate (environment : Environment) (item : RelationItem) : Except Refusal Relation := do
  let place := item.protocol.position
  let some protocol := environment.protocols.find? (·.name = item.protocol.key)
    | refuse place (.unknown .protocol)
  let some prover := protocol.prover? | refuse place .related
  let scope ←
    environment.scope item.name (protocol.naturals.map fun key => ⟨place, key, false⟩) .inScope
  if let some port := protocol.ports.find? (scope.uses ·.name) then
    refuse place (.inScope port.name)
  let naturals := protocol.naturals.length
  let holders := [none, some prover]
  let types := holders.map (bundled · protocol.ports)
  let start : State := {
    scope
    context := types.reverse
    names := holders.zipIdx.flatMap fun (who, level) => portNames who level protocol.ports }
  let head : Head :=
    ⟨item.name, item.exported, protocol.naturals, [key% "claim", key% "witness"]⟩
  let some body := Site.body ⟨environment, naturals, none⟩ item.name.position .bool item.code
    | refuse item.name.position .noReturn
  let made ← defineBody environment head ⟨naturals, types, .bool, ⟨[], []⟩⟩ [] start body
  if made.signature.interface.keys.isEmpty then return ⟨protocol.name, made⟩
  else refuse item.name.position .relationAsks

end

end Quod.Frontend
