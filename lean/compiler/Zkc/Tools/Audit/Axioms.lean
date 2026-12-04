/-!
# The axioms that a theorem of the repository may rest on

One list, for every package: the audits of the compiler's libraries and of the formal package
read it, and so does every check that reads Lean's report of the axioms of a theorem.
-/

namespace Zkc.Tools.Audit

/-- The axioms that a constant of the repository may depend on. -/
def allowedAxioms : Array Lean.Name := #[``propext, ``Quot.sound, ``Classical.choice]

/-- The same axioms, as Lean prints their names in a report. -/
def allowedAxiomNames : List String := allowedAxioms.toList.map toString

end Zkc.Tools.Audit
