module

@[expose] public section

/-!
The mark of an equation that the kernel finds by evaluation.
-/

namespace Zkc.Kernel

universe u

/-- **An equation that the kernel is asked to find by evaluating its two sides.** It is the
equation that it is given, and its proof term holds both sides: the audit reads from a proof
what the kernel was made to evaluate there, where a reflexivity alone holds one side and is
also the proof of every equation lemma. `kernel_rfl`, `kernel_ok` and `kernel_normal` state
their equations by it. -/
theorem evaluated {α : Sort u} (a b : α) (same : a = b) : a = b := same

end Zkc.Kernel
