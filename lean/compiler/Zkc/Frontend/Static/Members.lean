module

public import Zkc.Frontend.Static.Evaluate

public section
set_option autoImplicit false

namespace Zkc.Frontend.Static

/-- **The instance of a function member of a module at values of the member's own static
parameters**: the definition that the module gives the member, at the module's arguments and
then the member's own, with the bounds and the `where` of the interface's member checked at
those values. A call makes the same instance from the values that it infers from its
arguments; this is for who names a member without calling it, as the lines of a scheme do.
Nothing where the module gives the member no definition in source: a module bound to the
vocabulary gives a row. -/
def memberInstance (inst : InstanceId) (name : String) (own : Array StaticValue)
    (requested : Frame) : CompileM (Option InstanceId) := do
  let some (.definition definition) ← lookupModuleMember inst name requested.span | return none
  let state ← get
  let program := state.program
  let some instanceKey := state.table.allocatedKey? inst
    | throw (.defect "a module instance without its key")
  let some (.«module» interfaces _) := state.table.content? inst
    | throw (.defect "a module instance without its members")
  if let some (_, _, member, interfaceArguments) := declaredMember? program interfaces name then
    unless (ownParameters program member).size == own.size do
      throw (.defect s!"`{name}` has {(ownParameters program member).size} static parameters of its own; {own.size} values are given")
    let env := { instanceEnv program member (interfaceArguments ++ own) with
      self? := some (.«module» inst) }
    checkIsolatedConditions do
      checkBounds env member name (ownOnly := true)
      checkWheres env member name false hasProofBoundArgument (ownOnly := true)
  some <$> instantiate definition (instanceKey.arguments ++ own) requested

end Zkc.Frontend.Static
