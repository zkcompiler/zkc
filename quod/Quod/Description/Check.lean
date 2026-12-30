module

public import Quod.Description.Project
public import Quod.Description.Typing

/-!
# Checking descriptions

Joint typing decides whether the source may be used. Also check the generated programs
for each role, the public verifiers together and the decision as ordinary definitions.
Consumers check the particular programs they install, including other groups.

A general decision may use declared local services. The public-coin class further
restricts both the verifier and the decision. Classifying a record does not check its body.
-/

namespace Quod.Datum

@[expose] public section

/-- Only queries, even at parameters. -/
def Interface.queriesOnly (bounds : List InterfaceBound) (interface : Interface) : Bool :=
  interface.keys.all InterfaceBound.queries.admits &&
    interface.parameters.all fun
      | .direct p => bounds[p]? == some .queries
      | .hear _ => false

/-- A listener may hear a public send, including one whose kind is chosen at linking,
or draw a coin. The latter must be explicit. -/
def Interface.observes (bounds : List InterfaceBound) (interface : Interface) : Bool :=
  interface.keys.all Core.heardOrDrawn &&
    interface.parameters.all fun
      | .hear p => bounds[p]? == some .sent
      | .direct _ => false

/-- Whether there are designated roles, their interface together lists only values heard and
coins drawn, and that of the decision lists only queries. This reads what the description
declares, independent of how replies are sampled. -/
def Description.publicCoin (description : Description) : Bool :=
  let signature := description.signature
  let heard := signature.interface (RoleSet.of signature signature.verifiers)
  !signature.verifiers.isEmpty && heard.observes description.interfaces &&
    signature.decisionInterface.queriesOnly description.interfaces

/-- Whether a definition that a description gives exists and is checked. -/
def checkGiven (found : Except ProjectError Def) : Except CheckError Unit :=
  match found with
  | .ok definition => definition.check
  | .error refused => .error refused.refusal

/-- The sets of roles whose programs the check of a description checks: each role alone, and
the public verifiers together where they are not one role. -/
def Description.checkedSets (description : Description) : List (List Nat) :=
  (List.range description.signature.roles.length).map ([·]) ++
    (if description.signature.verifiers.length = 1 then []
      else [description.signature.verifiers])

/-- Check the source first, preserving the error even when a projection erases the step. -/
def Description.check (description : Description) : Except CheckError Unit := do
  description.typed
  description.checkedSets.forM fun roles => checkGiven (project description roles)
  checkGiven (decision description)

end

end Quod.Datum
