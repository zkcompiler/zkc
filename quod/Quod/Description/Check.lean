module

public import Quod.Description.Project
public import Quod.Description.Typing

/-!
# Checking descriptions

Joint typing decides whether the source may be used. Also check the generated programs
for each role, the public verifiers together and the decision as ordinary definitions.
Consumers check the particular programs they install, including other groups.
The decision may use declared local services.
-/

namespace Quod.Datum

@[expose] public section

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
