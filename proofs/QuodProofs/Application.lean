module

/-!
# Applying an explicitly selected conditional theorem

The conclusion indexes the application. The premise is inferred from the selected theorem.
Projecting it does not need a proof of it. In particular the conditional function can be
checked, exported and replayed before loading any answers.
-/

namespace QuodProofs

@[expose] public section

/-- One remaining mathematical premise of a rule for `target`. -/
structure Application (target : Prop) where
  premise : Prop
  finish : premise → target

/-- Keep the actual domain of the implication as the request. -/
def select {law target : Prop} (rule : law → target) : Application target :=
  ⟨law, rule⟩

/-- Recheck a rendering at the use site. The assembler supplies `rfl`, so an edit to the
printed mathematical expression must preserve the actual premise by computation. -/
theorem Application.present {target : Prop} (a : Application target) (written : Prop)
    (same : written = a.premise) : written → target :=
  fun h => a.finish (same.mp h)

end

end QuodProofs
