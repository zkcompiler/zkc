module

public meta import QuodProofs.Application

/-! A failed derivation counts only when the expected check refused it. -/

namespace QuodProofsTests.Application

open Lean Meta QuodProofs

public meta def refuses (reason : String) (action : MetaM Derivation) : MetaM Unit := do
  let error ← withoutModifyingState do
    try
      discard action
      return none
    catch e =>
      return some (← e.toMessageData.toString)
  let some message := error | throwError "expected [proof.{reason}]"
  unless message.contains s!"[proof.{reason}]" do
    throwError "expected [proof.{reason}], got {message}"

private theorem another : True := trivial
private theorem circular (h : True) : True := h
private theorem arbitrary {P : Prop} (_ : P) : True := trivial

private def LocalFact : Prop := True
private theorem transfer (given : LocalFact) : True := given
private theorem identityAt (n : Nat) : n = n := rfl
private def alreadyProved : Prop := ∀ n : Nat, n = n
private def share : Prop := ∀ p : Prop, p → p ∧ p

run_meta do
  let goal := mkConst ``True
  refuses "target" (derive (mkConst ``Nat) #[] #[])
  refuses "interface" (derive goal #[`notInScope] #[])
  refuses "interface" (derive goal #[``Nat.add] #[])
  refuses "interface" (derive goal #[``another] #[])
  refuses "rule" (derive goal #[] #[``Nat])
  refuses "rule" (derive goal #[] #[``id])
  refuses "unknown" (derive goal #[] #[``arbitrary])
  refuses "direct" (derive goal #[] #[``another])
  refuses "direct" (derive (← proposition ``alreadyProved) #[] #[``identityAt])
  refuses "ambiguous" (derive goal #[] #[``another, ``True.intro])
  refuses "ambiguous" (derive goal #[] #[``True.intro, ``another])
  refuses "cycle" (derive goal #[] #[``circular])
  refuses "depth" (derive goal #[] #[] 0)
  refuses "unsupported" (derive goal #[] #[])
  -- A surrounding proof cannot supply an unreported local fact.
  withLocalDeclD `external (mkConst ``LocalFact) fun _ =>
    refuses "unsupported" (derive goal #[] #[``transfer])
  let explicit ← derive goal #[``LocalFact] #[``transfer]
  unless explicit.inputs == #[``LocalFact] && !explicit.value.hasFVar do
    throwError "wrong abstraction over a permitted fact"
  -- A partial application of And.intro to the implication would lose the antecedent.
  let shared ← derive (← proposition ``share) #[] #[``And.intro]
  unless shared.inputs.isEmpty && shared.rules == #[``And.intro] do
    throwError "failed to share the introduced assumption"

end QuodProofsTests.Application
