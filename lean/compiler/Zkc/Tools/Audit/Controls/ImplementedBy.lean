module

/-! A control of the audit, in no library: a definition that carries `@[implemented_by]`, so that
its compiled code is another definition's. The audit must refuse this module. -/

namespace Zkc.Tools.Audit.Controls

/-- The code that runs for `slowSucc`. -/
def fastSucc (number : Nat) : Nat := number + 1

/-- The successor of a number, compiled to `fastSucc`. -/
@[implemented_by fastSucc]
public def slowSucc (number : Nat) : Nat := number + 1

@[implemented_by fastSucc]
private def privateSlowSucc (number : Nat) : Nat := number + 1

/-- A counterfeit `@[implemented_by <name>._unsafe_rec]` pointing to an unsafe definition. -/
unsafe def spoofUnsafeRec._unsafe_rec (number : Nat) : Nat := number

@[implemented_by spoofUnsafeRec._unsafe_rec]
public def spoofUnsafeRec (number : Nat) : Nat := number + 1

/-- A bare counterfeit `<name>._unsafe_rec` without `@[implemented_by]`, which the LCNF compiler
would still prefer over `hijack` if left unvalidated. -/
public def hijack._unsafe_rec (_number : Nat) : Nat := 0

public noncomputable def hijack (number : Nat) : Nat := number + 1

end Zkc.Tools.Audit.Controls
