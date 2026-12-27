module

public import QuodTests.Support.PrintedText
meta import QuodSchemes.OpenedEntry.Datum
meta import QuodSchemesTests.Support.Units
import QuodSchemes.OpenedEntry.Datum
import QuodSchemesTests.Support.Units

/-!
# The opened entry as a text

`opened_entry.quod` says the protocol, its check, the relation, and the scheme with its deployment
and its goals, and `just data` writes `QuodSchemes.OpenedEntry.Datum` from it. The kernel finds that
the text gives the values of that module, each under its name. The statement and the proofs of the
scheme speak of these values, so they are about what the text says. The text declares the kind of its
oracle message, and its deployment commits to it with a unit of the library. It uses no other unit
than those of its deployment.

Below are texts in which one passage is changed: each gives another value of the kind that the
passage says and the others as they are, and one is refused.
-/

namespace QuodSchemesTests.OpenedEntry.Text

open Quod.Datum Quod.Frontend QuodTests.Frontend QuodSchemes.OpenedEntry

file_gives_data "../../QuodSchemes/OpenedEntry/opened_entry.quod" textUnits textRecords
  QuodSchemes.OpenedEntry

/-! ## Texts of other schemes -/

/-- Which of these a text gives as the module has them: the code of the check, the description of
the protocol, the relation, what is chosen of the deployment, and the bounds of the goals. -/
def agrees (text : List Nat) : Option (Bool × Bool × Bool × Bool × Bool) :=
  valueOf (fun made => (made.definitions.map (·.code) == [some accepts.code],
    made.protocols.map (·.code) == [Opening.description],
    made.schemes.map (·.relation) == [Entry.relation],
    made.schemes.map (·.choices) == [Entry.choices],
    made.schemes.map (·.goals.map (·.error)) == [Entry.goals.map (·.error)]))
    (elaborateWith textUnits text textRecords)

/-- The text with one passage changed. -/
local macro "changed% " old:str new:str : term =>
  `(changed_characters% "../../QuodSchemes/OpenedEntry/opened_entry.quod" $old $new)

/-- With a check that asks at the first position alone, and with one that accepts a false claim
where the entry is zero. The protocol calls the check by name. -/
example : agrees (changed% "query(vector, split.1)" "query(vector, first)") =
    some (false, true, true, true, true) := by kernel_rfl

example : agrees (changed% "if claim then answer == 0 else hit" "answer == 0") =
    some (false, true, true, true, true) := by kernel_rfl

/-- With the vector sent after a coin. -/
example : agrees (changed% "    vector <- send values to V as oracle entries
    first <- draw Position from V to P
" "    first <- draw Position from V to P
    vector <- send values to V as oracle entries
") = some (true, false, true, true, true) := by kernel_rfl

/-- With a relation that does not ask for a true claim. -/
example : agrees (changed% "if claim then zeros else false" "zeros") =
    some (true, true, false, true, true) := by kernel_rfl

/-- With another purpose, another slot, and digests of another size. -/
example : agrees (changed% "purpose = \"\\x03\"" "purpose = \"\\x04\"") =
    some (true, true, true, false, true) := by kernel_rfl

example : agrees (changed% "slot = 32" "slot = 33") =
    some (true, true, true, false, true) := by kernel_rfl

example : agrees (changed% "digest = 32" "digest = 33") =
    some (true, true, true, false, true) := by kernel_rfl

/-- With a hash of the tree less in the bound, and with the goal of soundness alone. -/
example : agrees (changed% "hashes = entries::queries + 6" "hashes = entries::queries + 5") =
    some (true, true, true, true, false) := by kernel_rfl

example : agrees (changed% "    goal completeness <= 0\n" "") =
    some (true, true, true, true, false) := by kernel_rfl

/-- The check may not ask at the other part of the sum: it says how often the sum passes the length,
and is no position. -/
example : refusedText (elaborateWith textUnits · textRecords) .type .argument
    (changed% "query(vector, split.1)" "query(vector, ¶split.0)") = true := by kernel_rfl

/-- The kind is of the text that declares it, and another text does not have it. -/
example : refusedIn (elaborateWith textUnits) .name (.unknown .kind)
    (characters% "def same(vector: Oracle<¶entries>) -> bool: true
") = true := by kernel_rfl

end QuodSchemesTests.OpenedEntry.Text
