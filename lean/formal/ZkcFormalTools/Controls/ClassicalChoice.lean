module

/-! A control of the interactive audit: uses `Classical.choice`. The 2-axiom interactive policy
(`propext` and `Quot.sound` only) must refuse this module under the axiom rule. -/

namespace ZkcFormalTools.Controls

public theorem usesChoice : ∃ _n : Nat, True := ⟨Classical.choice ⟨0⟩, trivial⟩

end ZkcFormalTools.Controls
