module

public import QuodSchemes.EqualLogarithm.Datum
public import QuodSchemes.Record.OverLine
public import QuodLibrary.Catalogue.Line
public import QuodLibrary.Provers

/-!
# The record of the equality of two logarithms

The text says the scheme as one record. At the library's catalogue, with what makes provers beside
it, the record makes an instance and a prover, and it passes what is decided of a record over the
line alone for a goal of soundness and for one of completeness. No statement of a goal is proved
here.

The check of the protocol calls the sum of the group, which no line of the protocol itself
mentions. So the vocabulary of the protocol has no such function, and at that vocabulary projection
gives no program of the verifier. The programs of a record are what projection writes, at no
vocabulary (`Quod.Datum.Scheme.emitted`), and the check finds them at the vocabulary that the
catalogue means.
-/

namespace QuodSchemesTests.EqualLogarithm.Record

open Demonstrandum Quod.Datum QuodSchemes.EqualLogarithm
open QuodSchemes.OverLine (lineReady lineProves plainGoal)

set_option maxRecDepth 100000

public section

/-- The record makes an instance and a prover, at the library's catalogue. -/
theorem made : (Line.scheme.made [] QuodLibrary.catalogue QuodLibrary.provers).isSome = true := by
  decide +kernel

/-- The record passes the check for soundness. -/
theorem ready : (lineReady QuodLibrary.catalogue QuodLibrary.provers Line.scheme [] &&
    plainGoal Line.scheme.goals[(⟨0, Nat.zero_lt_two⟩ : Fin Line.scheme.goals.length)]
      Property.soundness) = true := by decide +kernel

/-- The record passes the checks for completeness. -/
theorem proves : (lineReady QuodLibrary.catalogue QuodLibrary.provers Line.scheme [] &&
    lineProves QuodLibrary.catalogue QuodLibrary.provers Line.scheme [] &&
    plainGoal Line.scheme.goals[(⟨1, Nat.one_lt_two⟩ : Fin Line.scheme.goals.length)]
      Property.completeness) = true := by decide +kernel

/-! ## The vocabulary of the protocol is not the one of its programs -/

-- The protocol does not mention the sum of the group, and its check does.
example :
    (Exchange.description.vocabulary.functions.map (·.key)).contains key% "group.add" = false ∧
      (check.code.vocabulary.functions.map (·.key)).contains key% "group.add" = true := by
  decide +kernel

-- So at the vocabulary of the protocol no role has a program and there is no hearer, and at the
-- vocabulary of the text each has the one of the record.
example : Exchange.linked.hearer? Exchange.description.vocabulary = none ∧
    Exchange.linked.roleProgram? Exchange.description.vocabulary .decide = none := by
  decide +kernel

example : Exchange.linked.hearer? equal_logarithm.vocabulary = some Line.scheme.hearer ∧
    Exchange.linked.roleProgram? equal_logarithm.vocabulary .decide = some Line.scheme.decision ∧
    Exchange.linked.roleProgram? equal_logarithm.vocabulary
      (.live (CheckedScheme.speakers Exchange.description.signature)) =
        some Line.scheme.speaker := by
  decide +kernel

/-! ## What the check refuses -/

-- The text takes no static natural: at one, no instance is made and the check refuses.
example : Line.scheme.made [7] QuodLibrary.catalogue QuodLibrary.provers = none := by decide +kernel
example : lineReady QuodLibrary.catalogue QuodLibrary.provers Line.scheme [7] = false := by
  decide +kernel

-- A goal is checked as the property that it names.
example : plainGoal Line.scheme.goals[(⟨1, Nat.one_lt_two⟩ : Fin Line.scheme.goals.length)]
    Property.soundness = false := by decide +kernel
example : plainGoal Line.scheme.goals[(⟨0, Nat.zero_lt_two⟩ : Fin Line.scheme.goals.length)]
    Property.completeness = false := by decide +kernel

-- A catalogue without the units that the text uses makes no instance of the record, and neither
-- does the library's with nothing that makes a prover beside it.
example : Line.scheme.made [] [] QuodLibrary.provers = none := by decide +kernel
example : lineReady [] QuodLibrary.provers Line.scheme [] = false := by decide +kernel
example : Line.scheme.made [] QuodLibrary.catalogue [] = none := by decide +kernel
example : lineReady QuodLibrary.catalogue [] Line.scheme [] = false := by decide +kernel

end

end QuodSchemesTests.EqualLogarithm.Record
