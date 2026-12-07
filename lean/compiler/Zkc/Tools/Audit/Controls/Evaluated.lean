module

/-! A control of the audit, in no library: a definition that takes a classical instance in a
branch, and a decision of it that does not take that branch. The kernel accepts the decision.
The audit must refuse the definition: what a proof makes the kernel evaluate reaches
`Classical.choice` through definitions. -/

namespace Zkc.Tools.Audit.Controls

/-- Whether a number is below three; at seven, by a classical instance, which the kernel does
not reduce. Lean compiles no such definition, and says so; one that is marked as not compiled,
as a definition of a model is, is still one that the kernel evaluates. -/
noncomputable def belowThree (n : Nat) : Bool :=
  if n = 7 then @decide (n = 7) (Classical.propDecidable _) else decide (n < 3)

/-- A decision that the kernel accepts: it does not take the branch at seven. -/
theorem oneBelowThree : belowThree 1 = true := by decide

end Zkc.Tools.Audit.Controls
