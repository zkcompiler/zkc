module

public import Lean.Meta.Basic

namespace QuodProofs

open Lean Meta

/-- The reader names a closed proposition by an exposed definition. Take its body once,
preserving every binder and leaving the definitions it references intact. -/
public def proposition (name : Name) : MetaM Expr := do
  let some (.defnInfo info) := (← getEnv).find? name
    | throwError "[proof.interface] expected a definition at {name}"
  unless info.levelParams.isEmpty && info.type == .sort .zero do
    throwError "[proof.interface] expected a closed definition of type Prop at {name}"
  return info.value

end QuodProofs
