module

public import Demonstrandum.Source.Unsized.Speaking.Typed
public import QuodSchemesTests.Support.RandomMultiple.Nodes
public import QuodSchemesTests.Support.RandomMultiple.Steps

/-!
# The steps of the roles that speak in the protocols of the text `random_multiple`, where they run

`just data` writes this module from `random_multiple.quod`, the text beside it, and nothing here is
written by hand.

They say what a role computes of values without their lengths.
-/

namespace QuodSchemesTests.Support.RandomMultipleRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary Quod
    Demonstrandum.Source.Law OracleSpec OracleComp QuodSchemesTests.Support.RandomMultiple
open QuodLibrary.Arithmetic hiding meaning

public section

variable {v : Vocabulary} [Declared v] {I : Interpretation v} [Ring (Element I)] [OfRing I]

/-! ## `Multiple` -/

/-- The nodes of `Multiple` are seen by the roles that speak. -/
theorem Multiple.viewed : (Multiple.linked.source.view
    (Demonstrandum.Source.Round.speakers Multiple.linked)).isOk = true := by decide +kernel

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- `Multiple` calls no protocol. -/
theorem Multiple.quiet : acceptsLinked ([] : List (Exported v × List Nat)) Multiple.linked = true :=
  (acceptsLinked_congr (one := ([] : List (Exported v × List Nat)))
      (other := ([] : List (Exported Arithmetic.vocabulary × List Nat))) rfl Multiple.linked).trans
      (by decide +kernel)

/-! ## `Multiples` -/

/-- The nodes of `Multiples` are seen by the roles that speak. -/
theorem Multiples.viewed : (Multiples.linked.source.view
    (Demonstrandum.Source.Round.speakers Multiples.linked)).isOk = true := by decide +kernel

end

end QuodSchemesTests.Support.RandomMultipleRules
