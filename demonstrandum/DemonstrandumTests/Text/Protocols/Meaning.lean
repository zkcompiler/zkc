module

public import Demonstrandum.Text.Meaning
public import DemonstrandumTests.Text.Protocols
import Demonstrandum.Semantics.Loops
import Demonstrandum.Semantics.Types.Size
import QuodTests.Support.TextLines

/-!
# The programs of the text with each form of a protocol

What projection writes for the sides of each protocol of the text does what the text says they do:
the roles beside the verifier together, and where there are two also each of them alone, all roles
together, the public verifiers, and the decision. The verifier of `Answers` has a value of its own
and says one. So there is no code of a verifier that only hears, and the line is of what it does.
`Alone` has public verifiers alone, and what the other roles do is there the program of nobody.
-/

namespace DemonstrandumTests.Text.Protocols

open Demonstrandum.Text QuodTests.Frontend
open Forms (records)

/-- The programs of the text, by what they are of. -/
@[expose] public def lines : List Line := [
  ⟨.definition key% "near", Printed.near.linked⟩,
  ⟨.live key% "Moves" [key% "P"],
    Printed.Moves.linked.roleProgram? Printed.protocols.vocabulary (.live [0])⟩,
  ⟨.live key% "Moves" [key% "P", key% "V"],
    Printed.Moves.linked.roleProgram? Printed.protocols.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Moves", Printed.Moves.linked.hearer? Printed.protocols.vocabulary⟩,
  ⟨.decision key% "Moves",
    Printed.Moves.linked.roleProgram? Printed.protocols.vocabulary .decide⟩,
  ⟨.live key% "Passes" [key% "P", key% "Q"],
    Printed.Passes.linked.roleProgram? Printed.protocols.vocabulary (.live [0, 1])⟩,
  ⟨.live key% "Passes" [key% "P", key% "Q", key% "V"],
    Printed.Passes.linked.roleProgram? Printed.protocols.vocabulary (.live [0, 1, 2])⟩,
  ⟨.live key% "Passes" [key% "P"],
    Printed.Passes.linked.roleProgram? Printed.protocols.vocabulary (.live [0])⟩,
  ⟨.live key% "Passes" [key% "Q"],
    Printed.Passes.linked.roleProgram? Printed.protocols.vocabulary (.live [1])⟩,
  ⟨.heard key% "Passes", Printed.Passes.linked.hearer? Printed.protocols.vocabulary⟩,
  ⟨.decision key% "Passes",
    Printed.Passes.linked.roleProgram? Printed.protocols.vocabulary .decide⟩,
  ⟨.live key% "Words" [key% "P"],
    Printed.Words.linked.roleProgram? Printed.protocols.vocabulary (.live [0])⟩,
  ⟨.live key% "Words" [key% "P", key% "V"],
    Printed.Words.linked.roleProgram? Printed.protocols.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Words", Printed.Words.linked.hearer? Printed.protocols.vocabulary⟩,
  ⟨.decision key% "Words",
    Printed.Words.linked.roleProgram? Printed.protocols.vocabulary .decide⟩,
  ⟨.live key% "Rounds" [key% "P"],
    Printed.Rounds.linked.roleProgram? Printed.protocols.vocabulary (.live [0])⟩,
  ⟨.live key% "Rounds" [key% "P", key% "V"],
    Printed.Rounds.linked.roleProgram? Printed.protocols.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Rounds", Printed.Rounds.linked.hearer? Printed.protocols.vocabulary⟩,
  ⟨.decision key% "Rounds",
    Printed.Rounds.linked.roleProgram? Printed.protocols.vocabulary .decide⟩,
  ⟨.live key% "Nested" [key% "P"],
    Printed.Nested.linked.roleProgram? Printed.protocols.vocabulary (.live [0])⟩,
  ⟨.live key% "Nested" [key% "P", key% "V"],
    Printed.Nested.linked.roleProgram? Printed.protocols.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Nested", Printed.Nested.linked.hearer? Printed.protocols.vocabulary⟩,
  ⟨.decision key% "Nested",
    Printed.Nested.linked.roleProgram? Printed.protocols.vocabulary .decide⟩,
  ⟨.live key% "Counted" [key% "P"],
    Printed.Counted.linked.roleProgram? Printed.protocols.vocabulary (.live [0])⟩,
  ⟨.live key% "Counted" [key% "P", key% "V"],
    Printed.Counted.linked.roleProgram? Printed.protocols.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Counted", Printed.Counted.linked.hearer? Printed.protocols.vocabulary⟩,
  ⟨.decision key% "Counted",
    Printed.Counted.linked.roleProgram? Printed.protocols.vocabulary .decide⟩,
  ⟨.live key% "Calls" [key% "A"],
    Printed.Calls.linked.roleProgram? Printed.protocols.vocabulary (.live [0])⟩,
  ⟨.live key% "Calls" [key% "A", key% "B"],
    Printed.Calls.linked.roleProgram? Printed.protocols.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Calls", Printed.Calls.linked.hearer? Printed.protocols.vocabulary⟩,
  ⟨.decision key% "Calls",
    Printed.Calls.linked.roleProgram? Printed.protocols.vocabulary .decide⟩,
  ⟨.live key% "Repeats" [key% "P"],
    Printed.Repeats.linked.roleProgram? Printed.protocols.vocabulary (.live [0])⟩,
  ⟨.live key% "Repeats" [key% "P", key% "V"],
    Printed.Repeats.linked.roleProgram? Printed.protocols.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Repeats", Printed.Repeats.linked.hearer? Printed.protocols.vocabulary⟩,
  ⟨.decision key% "Repeats",
    Printed.Repeats.linked.roleProgram? Printed.protocols.vocabulary .decide⟩,
  ⟨.live key% "Both" [key% "P"],
    Printed.Both.linked.roleProgram? Printed.protocols.vocabulary (.live [0])⟩,
  ⟨.live key% "Both" [key% "P", key% "V"],
    Printed.Both.linked.roleProgram? Printed.protocols.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Both", Printed.Both.linked.hearer? Printed.protocols.vocabulary⟩,
  ⟨.decision key% "Both",
    Printed.Both.linked.roleProgram? Printed.protocols.vocabulary .decide⟩,
  ⟨.live key% "Swaps" [key% "R", key% "S"],
    Printed.Swaps.linked.roleProgram? Printed.protocols.vocabulary (.live [0, 1])⟩,
  ⟨.live key% "Swaps" [key% "R", key% "S", key% "W"],
    Printed.Swaps.linked.roleProgram? Printed.protocols.vocabulary (.live [0, 1, 2])⟩,
  ⟨.live key% "Swaps" [key% "R"],
    Printed.Swaps.linked.roleProgram? Printed.protocols.vocabulary (.live [0])⟩,
  ⟨.live key% "Swaps" [key% "S"],
    Printed.Swaps.linked.roleProgram? Printed.protocols.vocabulary (.live [1])⟩,
  ⟨.heard key% "Swaps", Printed.Swaps.linked.hearer? Printed.protocols.vocabulary⟩,
  ⟨.decision key% "Swaps",
    Printed.Swaps.linked.roleProgram? Printed.protocols.vocabulary .decide⟩,
  ⟨.live key% "Keys" [key% "S"],
    Printed.Keys.linked.roleProgram? Printed.protocols.vocabulary (.live [0])⟩,
  ⟨.heard key% "Keys", Printed.Keys.linked.hearer? Printed.protocols.vocabulary⟩,
  ⟨.decision key% "Keys",
    Printed.Keys.linked.roleProgram? Printed.protocols.vocabulary .decide⟩,
  ⟨.live key% "Answers" [key% "P"],
    Printed.Answers.linked.roleProgram? Printed.protocols.vocabulary (.live [0])⟩,
  ⟨.live key% "Answers" [key% "P", key% "V"],
    Printed.Answers.linked.roleProgram? Printed.protocols.vocabulary (.live [0, 1])⟩,
  ⟨.live key% "Answers" [key% "V"],
    Printed.Answers.linked.roleProgram? Printed.protocols.vocabulary (.live [1])⟩,
  ⟨.decision key% "Answers",
    Printed.Answers.linked.roleProgram? Printed.protocols.vocabulary .decide⟩,
  ⟨.live key% "Alone" [],
    Printed.Alone.linked.roleProgram? Printed.protocols.vocabulary (.live [])⟩,
  ⟨.live key% "Alone" [key% "V", key% "W"],
    Printed.Alone.linked.roleProgram? Printed.protocols.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Alone", Printed.Alone.linked.hearer? Printed.protocols.vocabulary⟩,
  ⟨.decision key% "Alone",
    Printed.Alone.linked.roleProgram? Printed.protocols.vocabulary .decide⟩,
  ⟨.live key% "Level" [key% "P"],
    Printed.Level.linked.roleProgram? Printed.protocols.vocabulary (.live [0])⟩,
  ⟨.live key% "Level" [key% "P", key% "V"],
    Printed.Level.linked.roleProgram? Printed.protocols.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Level", Printed.Level.linked.hearer? Printed.protocols.vocabulary⟩,
  ⟨.decision key% "Level",
    Printed.Level.linked.roleProgram? Printed.protocols.vocabulary .decide⟩,
  ⟨.live key% "Later" [key% "P"],
    Printed.Later.linked.roleProgram? Printed.protocols.vocabulary (.live [0])⟩,
  ⟨.live key% "Later" [key% "P", key% "V"],
    Printed.Later.linked.roleProgram? Printed.protocols.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Later", Printed.Later.linked.hearer? Printed.protocols.vocabulary⟩,
  ⟨.decision key% "Later",
    Printed.Later.linked.roleProgram? Printed.protocols.vocabulary .decide⟩,
  ⟨.live key% "Folds" [key% "P"],
    Printed.Folds.linked.roleProgram? Printed.protocols.vocabulary (.live [0])⟩,
  ⟨.live key% "Folds" [key% "P", key% "V"],
    Printed.Folds.linked.roleProgram? Printed.protocols.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Folds", Printed.Folds.linked.hearer? Printed.protocols.vocabulary⟩,
  ⟨.decision key% "Folds",
    Printed.Folds.linked.roleProgram? Printed.protocols.vocabulary .decide⟩]

/-- **The programs do what the text says**, in each form of a protocol and at all static
naturals. -/
theorem code_as_said : Says Printed.protocols.vocabulary records characters lines := by
  text_says

/-- Each line has arguments where its naturals are ones. -/
theorem each_has_arguments : code_as_said.withoutArguments 1 = [] := by kernel_rfl

end DemonstrandumTests.Text.Protocols
