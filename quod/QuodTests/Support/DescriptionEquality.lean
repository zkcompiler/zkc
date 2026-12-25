module

public import Quod.Datum.Equality
public import Quod.Description.Description

/-!
Whether two descriptions are the same, as the kernel evaluates it: a test that a changed text gives
another description compares the two in this way. A description is the same as itself
(`Description.same_refl`), so two that are not the same differ.
-/

@[expose] public section

namespace Quod.Datum

deriving instance DecidableEq for Holders, Bound, Carried, Action, Role, DescriptionSignature
deriving instance DecidableEq for Header

mutual

/-- Whether two steps are the same. -/
def Step.same : Step → Step → Bool
  | .own role action, .own role' action' => role == role' && action == action'
  | .perform role type key statics arguments, .perform role' type' key' statics' arguments' =>
    role == role' && type == type' && key == key' && statics == statics' && arguments == arguments'
  | .shared action, .shared action' => action == action'
  | .send sender type value, .send sender' type' value' =>
    sender == sender' && type == type' && value == value'
  | .sendTo sender receiver type value, .sendTo sender' receiver' type' value' =>
    sender == sender' && receiver == receiver' && type == type' && value == value'
  | .sendOracle sender kind statics payload, .sendOracle sender' kind' statics' payload' =>
    sender == sender' && kind == kind' && statics == statics' && payload == payload'
  | .coin verifier type, .coin verifier' type' => verifier == verifier' && type == type'
  | .tell check naturals arguments, .tell check' naturals' arguments' =>
    check == check' && naturals == naturals' && arguments == arguments'
  | .branch roles form subject results arms, .branch roles' form' subject' results' arms' =>
    roles == roles' && form == form' && subject == subject' && results == results' &&
      Protocol.sameAll arms arms'
  | .loop bound carried over body, .loop bound' carried' over' body' =>
    bound == bound' && carried == carried' && over == over' && body.same body'
  | .invoke protocol naturals roles claim witnesses output results transcript,
    .invoke protocol' naturals' roles' claim' witnesses' output' results' transcript' =>
    protocol == protocol' && naturals == naturals' && roles == roles' && claim == claim' &&
      witnesses == witnesses' && output == output' && results == results' &&
      transcript == transcript'
  | _, _ => false

/-- Whether two lists of steps are the same. -/
def Step.sameAll : List Step → List Step → Bool
  | [], [] => true
  | first :: rest, first' :: rest' => first.same first' && Step.sameAll rest rest'
  | _, _ => false

/-- Whether two blocks are the same. -/
def Protocol.same : Protocol → Protocol → Bool
  | .mk steps results, .mk steps' results' => Step.sameAll steps steps' && results == results'

/-- Whether two lists of blocks are the same. -/
def Protocol.sameAll : List Protocol → List Protocol → Bool
  | [], [] => true
  | first :: rest, first' :: rest' => first.same first' && Protocol.sameAll rest rest'
  | _, _ => false

end

/-- Whether two descriptions are the same. -/
def Description.same (first second : Description) : Bool :=
  first.toHeader == second.toHeader && first.signature == second.signature &&
    first.protocols == second.protocols && first.body.same second.body

instance : BEq Description := ⟨Description.same⟩

mutual

theorem Step.same_refl : (step : Step) → step.same step = true
  | .own .. | .perform .. | .shared .. | .send .. | .sendTo .. | .sendOracle .. | .coin ..
  | .tell .. | .invoke .. => by simp [Step.same]
  | .branch _ _ _ _ arms => by simp [Step.same, Protocol.sameAll_refl arms]
  | .loop _ _ _ body => by simp [Step.same, Protocol.same_refl body]

theorem Step.sameAll_refl : (steps : List Step) → Step.sameAll steps steps = true
  | [] => by simp [Step.sameAll]
  | first :: rest => by simp [Step.sameAll, Step.same_refl first, Step.sameAll_refl rest]

theorem Protocol.same_refl : (body : Protocol) → body.same body = true
  | .mk steps _ => by simp [Protocol.same, Step.sameAll_refl steps]

theorem Protocol.sameAll_refl : (bodies : List Protocol) → Protocol.sameAll bodies bodies = true
  | [] => by simp [Protocol.sameAll]
  | first :: rest => by
    simp [Protocol.sameAll, Protocol.same_refl first, Protocol.sameAll_refl rest]

end

/-- A description is the same as itself. -/
theorem Description.same_refl (description : Description) :
    description.same description = true := by
  simp [Description.same, Protocol.same_refl]

end Quod.Datum

end
