module

import DemonstrandumTests.Support.TextLines
import DemonstrandumTests.Text.Passages
import DemonstrandumTests.Text.Sequences
import QuodTests.Support.KernelRfl

/-!
# What the lines of the text with sequences find

Each change of a passage is found by the line of its definition or of one of its programs: another
item, another value that a round passes on, another end of a round, and another sequence that is
said or checked (`DemonstrandumTests.Text.Passages`).
-/

namespace DemonstrandumTests.Text.Sequences

open Quod.Datum Quod.Frontend QuodTests.Frontend Demonstrandum Demonstrandum.Text
open Forms (records)

/-- The sum and the product of the field, which tell their operands apart. -/
def functions : FunctionMeanings (fun _ => Nat) Printed.sequences.vocabulary.functions :=
  (.total fun _ values => weighted 1 2 values.1 values.2.1,
    .total fun _ values => weighted 3 5 values.1 values.2.1, ())

theorem checked : Printed.sequences.vocabulary.check = .ok () := by kernel_rfl

def field (value : Nat) : Numbered := .primitive key% "field" value
def fields (values : List Nat) : Numbered := .sequence (values.map field).toArray
def byte (value : Nat) : Numbered := .bytes ⟨#[.ofNat value]⟩

/-- Where a side has no value for the parties of a program. -/
def nothing : Numbered := .tuple []

/-- The passages, each with its changes. -/
def passages : List Passage := [
  { text := shared ++ recalls
    trials := [
      { subject := .live key% "Recalls" [key% "P"], naturals := [0, 0, 1]
        arguments := [nothing, .sequence #[fields [2], fields [3, 5]]] },
      { subject := .heard key% "Recalls", naturals := [0], arguments := [nothing] },
      { subject := .decision key% "Recalls", naturals := [0]
        arguments := [nothing, .tuple [
          .sequence #[.tuple [fields [1]], .tuple [fields [3, 4]]],
          .sequence #[fields [5], fields [6, 7]]]] }]
    changes := [
      change% "send lines from P" "send lines[1] from P",
      change% "return lines[1][1]" "return lines[1][0]",
      change% "return lines[1][1]" "return again[1][1]"] },
  { text := shared ++ recalls ++ twice
    trials := [
      { subject := .live key% "Twice" [key% "P"], naturals := [0, 1]
        arguments := [nothing, .sequence #[fields [2], fields [3, 5]]] },
      { subject := .heard key% "Twice", arguments := [nothing] },
      { subject := .decision key% "Twice"
        arguments := [nothing, .tuple [.tuple [
          .sequence #[.tuple [fields [1]], .tuple [fields [3, 4]]],
          .sequence #[fields [5], fields [6, 7]]], field 8]] }]
    changes := [
      change% "return lines[1][1]" "return lines[1][0]",
      change% "send item * item" "send item",
      change% "return square" "return item"] },
  { text := shared ++ folded ++ tables
    trials := [
      { subject := .live key% "Tables" [key% "P"], naturals := [2, 0, 1]
        arguments := [field 2, fields [3, 5, 7, 11]] },
      { subject := .heard key% "Tables", naturals := [2], arguments := [field 2] },
      { subject := .decision key% "Tables", naturals := [2]
        arguments := [field 2, .tuple [.sequence #[
          .tuple [field 7, field 8], .tuple [field 9, field 10]], fields [11]]] }]
    changes := [
      change% "xs[j]" "xs[0]",
      change% "low[j] + high[j] * r" "high[j] + low[j] * r",
      change% "start, rows[1]" "start, rows[0]",
      change% "(rows, r)" "(rows, a)",
      change% "return left[0]" "return start"] },
  { text := shared ++ folded ++ folds
    trials := [
      { subject := .live key% "Folds" [key% "P"], naturals := [2, 0, 1]
        arguments := [field 3, fields [3, 5, 7, 11]] },
      { subject := .heard key% "Folds", naturals := [2], arguments := [field 3] },
      { subject := .decision key% "Folds", naturals := [2]
        arguments := [field 3, .tuple [.handle key% "layer" [2] [] 4,
          .sequence #[.tuple [field 1, .nat 3, .handle key% "layer" [1] [] 5],
            .tuple [field 2, .nat 1, .handle key% "layer" [0] [] 6]],
          .sequence #[.tuple [.nat 1], .tuple [.nat 0]], fields [7]]] },
      { subject := .decision key% "Folds", naturals := [1]
        arguments := [field 3, .tuple [.handle key% "layer" [1] [] 4,
          .sequence #[.tuple [field 2, .nat 1, .handle key% "layer" [0] [] 5]],
          .sequence #[.tuple [.nat 0]], fields [7]]] },
      { subject := .decision key% "Folds", naturals := [1]
        arguments := [field 2, .tuple [.handle key% "layer" [1] [] 4,
          .sequence #[.tuple [field 1, .nat 1, .handle key% "layer" [0] [] 5]],
          .sequence #[.tuple [.nat 0]], fields [7]]] }]
    changes := [
      change% "return y == r" "return r == r",
      change% "return y == r" "return y == y",
      change% "(rows, r)" "(rows, start)",
      change% "return z == start" "return z == z",
      change% "return left[0]" "return start"] },
  { text := shared ++ words
    trials := [
      { subject := .live key% "Words" [key% "P"], naturals := [3, 0, 1]
        arguments := [byte 5, .sequence #[byte 3, byte 4, byte 4]] },
      { subject := .heard key% "Words", naturals := [2], arguments := [byte 5] },
      { subject := .decision key% "Words", naturals := [2]
        arguments := [byte 5, .tuple [
          .sequence #[.tuple [byte 3], .tuple [byte 4]],
          .sequence #[byte 4, byte 3], byte 6]] },
      { subject := .decision key% "Words", naturals := [2]
        arguments := [byte 5, .tuple [
          .sequence #[.tuple [byte 3], .tuple [byte 4]],
          .sequence #[byte 3, byte 4], byte 6]] }]
    changes := [
      change% "held == xs[i]" "held == w",
      change% "then both.1" "then both.0",
      change% "else xs[i]" "else xs[0]",
      change% "(held, both.0)" "(both.0, held)",
      change% "(held, both.0)" "(held, both.1)",
      change% "        held := x
        both := (held, both.0)
"
        "        both := (held, both.0)
        held := x
",
      change% "send words" "send xs",
      change% "y == words" "y == y",
      change% "send held" "send w",
      change% "return z" "return held"] },
  { text := shared ++ places
    trials := [
      { subject := .live key% "Places" [key% "P"], naturals := [1, 0, 1]
        arguments := [.nat 1, fields [2, 3, 5]] },
      { subject := .heard key% "Places", naturals := [1], arguments := [.nat 1] },
      { subject := .decision key% "Places", naturals := [1]
        arguments := [.nat 1, .tuple [.sequence #[.tuple [field 7, .nat 0],
          .tuple [field 8, .nat 2]], field 9]] }]
    changes := [
      change% "(xs, at)" "(xs, first)",
      change% "(xs, places[0])" "(xs, places[1])",
      change% "return at" "return first"] },
  { text := shared ++ rows
    trials := [
      { subject := .live key% "Rows" [key% "P"], naturals := [2, 0, 1]
        arguments := [nothing, .sequence #[fields [2, 3], fields [5, 7]]] },
      { subject := .heard key% "Rows", naturals := [2], arguments := [nothing] },
      { subject := .decision key% "Rows", naturals := [2]
        arguments := [nothing, .tuple [
          .sequence #[.tuple [fields [2, 3], .nat 1], .tuple [fields [5, 7], .nat 2]],
          .sequence #[fields [5, 7], fields [2, 3]], .sequence #[.nat 0, .nat 0]]] },
      { subject := .decision key% "Rows", naturals := [2]
        arguments := [nothing, .tuple [
          .sequence #[.tuple [fields [2, 3], .nat 1], .tuple [fields [5, 7], .nat 2]],
          .sequence #[fields [2, 3], fields [2, 3]], .sequence #[.nat 0, .nat 0]]] }]
    changes := [
      change% "rows[i]" "rows[0]",
      change% "[kept[1], kept[0]]" "[kept[0], kept[1]]",
      change% "turned<n, 3>" "turned<n, 2>",
      change% "send coins" "send [coins[1], coins[0]]",
      change% "[said[1], said[0]]" "said",
      change% "    guard @V again == [said[1], said[0]]
" "",
      change% "return (again, drawn)" "return (said, drawn)",
      change% "return (again, drawn)" "return (again, coins)"] },
  { text := shared ++ grid
    trials := [
      { subject := .live key% "Grid" [key% "P"], naturals := [2, 0, 1]
        arguments := [nothing, .tuple [.sequence #[fields [2, 3], fields [5, 7]], field 11]] },
      { subject := .heard key% "Grid", naturals := [2], arguments := [nothing] },
      { subject := .decision key% "Grid", naturals := [2]
        arguments := [nothing, .tuple [
          .sequence #[
            .tuple [.sequence #[.tuple [field 1], .tuple [field 2]], fields [3, 4], field 5],
            .tuple [.sequence #[.tuple [field 6], .tuple [field 7]], fields [8, 9], field 10]],
          .sequence #[fields [11, 12], fields [13, 14]], field 15]] }]
    changes := [
      change% "x[j] * held[j]" "x[j] * held[0]",
      change% "send cells" "send x",
      change% "send held[1]" "send held[0]",
      change% "held := row" "held := x",
      change% "send rows" "send xs",
      change% "both[1]" "both[0]"] },
  { text := shared ++ steps
    trials := [
      { subject := .live key% "Steps" [key% "P"], naturals := [2, 0, 1]
        arguments := [nothing, .sequence #[
          .tuple [field 2, fields [3, 5]], .tuple [field 7, fields [11, 13]]]] },
      { subject := .heard key% "Steps", naturals := [2], arguments := [nothing] },
      { subject := .decision key% "Steps", naturals := [2]
        arguments := [nothing, .tuple [.sequence #[.tuple [field 1], .tuple [field 2]],
          .sequence #[.tuple [field 3, fields [4, 5]], .tuple [field 6, fields [7, 8]]],
          field 9]] }]
    changes := [
      change% "[held[1], (x * r, rest)]" "[(x * r, rest), held[1]]",
      change% "x * r" "r * x",
      change% "said[1]" "said[0]",
      change% "send x from" "send x * x from"] },
  { text := shared ++ pairs
    trials := [
      { subject := .definition key% "nested", naturals := [2]
        arguments := [.sequence #[.sequence #[fields [1, 2], fields [3, 4]],
          .sequence #[fields [5, 6], fields [7, 8]]], .sequence #[fields [1, 2], fields [3, 4]]] },
      { subject := .live key% "Pairs" [key% "P"], naturals := [2, 0, 1]
        arguments := [nothing, .tuple [
          .sequence #[.sequence #[fields [1, 2], fields [3, 4]],
            .sequence #[fields [5, 6], fields [7, 8]]],
          .sequence #[fields [9, 10], fields [11, 12]]]] },
      { subject := .heard key% "Pairs", naturals := [2], arguments := [nothing] },
      { subject := .decision key% "Pairs", naturals := [1]
        arguments := [nothing, .tuple [.sequence #[.tuple [
          .sequence #[.tuple [fields [1]], .tuple [fields [2]]],
          .sequence #[fields [1], fields [2]]]]]] },
      { subject := .decision key% "Pairs", naturals := [1]
        arguments := [nothing, .tuple [.sequence #[.tuple [
          .sequence #[.tuple [fields [1]], .tuple [fields [1]]],
          .sequence #[fields [1], fields [2]]]]]] },
      { subject := .decision key% "Pairs", naturals := [1]
        arguments := [nothing, .tuple [.sequence #[.tuple [
          .sequence #[.tuple [fields [1]], .tuple [fields [1]]],
          .sequence #[fields [1], fields [1]]]]]] }]
    changes := [
      change% "row = rows[j]" "row = rows[0]",
      change% "if both == pair" "if both == rows",
      change% "then both[0]" "then both[1]",
      change% "else rows[1]" "else rows[0]",
      change% "send last[j]" "send last[0]",
      change% "both[0] == both[1]" "both[0] == both[0]",
      change% "[both[1], both[0]]" "both",
      change% "again == both" "again == again",
      change% "last := cube[i]" "last := start"] }]

/-- The code and the text do the same in each trial. -/
theorem isHeld : ∀ passage ∈ passages,
    passage.isHeld checked functions records lines = true := by
  each_member kernel_rfl

/-- Each decision accepts in a trial, so what it returns is seen in one. -/
theorem decisions_accept : ∀ line ∈ lines.filter (·.subject matches .decision _),
    isTried checked functions records lines passages line = true := by
  each_member kernel_rfl

/-- **Each change is found**: with it one of the lines does not hold. -/
theorem changes_are_found : ∀ passage ∈ passages, ∀ change ∈ passage.changes,
    passage.IsFound checked functions records lines change := by
  each_member each_member exact Passage.isFound checked functions records lines (by kernel_rfl)

end DemonstrandumTests.Text.Sequences
