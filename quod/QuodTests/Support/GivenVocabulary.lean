module

public import Quod.Frontend.File
public import QuodTests.Support.SourceText

/-!
What the tests of the frontend share where a text is read beside one vocabulary that is written as
data. The vocabulary is what the one unit declares that the text can use, and the text has the line
that uses it, `use vocabulary 1`, after its first.
-/

@[expose] public section

namespace QuodTests.Frontend

open Quod.Datum Quod.Frontend

/-- The unit that declares a vocabulary. It owns all of it but the kinds, which no unit owns. -/
def declaring (vocabulary : Vocabulary) : UnitData :=
  ⟨⟨key% "vocabulary", 1⟩, vocabulary, { vocabulary with kinds := [] }⟩

/-- The line that uses this unit. -/
abbrev useLine : List Nat := characters% "use vocabulary 1\n"

/-- A text with this line after its first. -/
def withUse : List Nat → List Nat
  | [] => []
  | c :: rest => if c = 10 then c :: useLine ++ rest else c :: withUse rest

/-- What a text says that is given the line, beside this unit and records of units. -/
def readBeside (vocabulary : Vocabulary) (text : List Nat) (records : List UnitRecord := []) :
    Except Refusal Module :=
  elaborateWith [declaring vocabulary] (withUse text) records

/-- Whether a module that has this line after its first, and then these lines, is refused so. -/
def refusedBeside (vocabulary : Vocabulary) (stage : Stage) (rule : Rule) (marked : List Nat)
    (records : List UnitRecord := []) : Bool :=
  refusedIn (elaborateWith [declaring vocabulary] · records) stage rule (useLine ++ marked)

end QuodTests.Frontend

end
