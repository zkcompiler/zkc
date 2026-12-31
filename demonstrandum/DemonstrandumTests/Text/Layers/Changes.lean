module

import DemonstrandumTests.Support.TextLines
import DemonstrandumTests.Text.Layers
import DemonstrandumTests.Text.Passages
import QuodTests.Support.KernelRfl

/-!
# What the lines of the text whose rounds call a protocol find

Each change of a passage is found by the line of its definition or of one of its programs: another
first value of a loop, another item of a round, another check, and another claim that is passed on
(`DemonstrandumTests.Text.Passages`).
-/

namespace DemonstrandumTests.Text.Layers

open Quod.Datum Quod.Frontend QuodTests.Frontend Demonstrandum Demonstrandum.Text
open Forms (records)

/-- The sum and the product of the field, which tell their operands apart. -/
def functions : FunctionMeanings (fun _ => Nat) Printed.layers.vocabulary.functions :=
  (.total fun _ values => weighted 1 2 values.1 values.2.1,
    .total fun _ values => weighted 3 5 values.1 values.2.1, ())

theorem checked : Printed.layers.vocabulary.check = .ok () := by kernel_rfl

def field (value : Nat) : Numbered := .primitive key% "field" value
def fields (values : List Nat) : Numbered := .sequence (values.map field).toArray

/-- What everyone has: a zero, a one and a claim. -/
def given (claim : Nat) : Numbered := .tuple [field 2, field 3, field claim]

/-- What is said in the rounds of a sum-check: the coefficients of each message, and its coin. -/
def said (rounds : List (List Nat × Nat)) : Numbered :=
  .tuple [.sequence (rounds.map fun (message, coin) => .tuple [fields message, field coin]).toArray]

/-- The passages, each with its changes. -/
def passages : List Passage := [
  { text := shared ++ powers
    trials := [
      { subject := .definition key% "times", naturals := [1]
        arguments := [field 2, fields [3, 5], fields [7, 11]] },
      { subject := .definition key% "powers", naturals := [2, 2]
        arguments := [field 2, field 3, .sequence #[fields [5, 7], fields [11, 13]]] }]
    changes := [
      change% "(p, [zero])" "(p, [p[0]])",
      change% "([zero], p)" "([p[0]], p)",
      change% "kept[i] * factor[0]" "kept[i] * factor[1]",
      change% "(zero)" "(one)",
      change% "[one]" "[zero]",
      change% "pairs[j]" "pairs[0]",
      change% "sum[i] + p[i]" "p[i] + sum[i]",
      change% "sum := next" "sum := p"] },
  { text := shared ++ powers ++ squares
    trials := [
      { subject := .definition key% "bound", naturals := [2]
        arguments := [.sequence #[fields [2, 3], fields [5, 7]], field 11] },
      { subject := .live key% "Squares" [key% "P"], naturals := [2, 0, 1]
        arguments := [given 13, fields [3, 5, 7, 11]] },
      { subject := .heard key% "Squares", naturals := [2], arguments := [given 13] },
      { subject := .decision key% "Squares", naturals := [2]
        arguments := [given 13, said [([1, 2, 3], 4), ([1, 99, 100], 6)]] },
      { subject := .decision key% "Squares", naturals := [2]
        arguments := [given 13, said [([1, 2, 3], 4), ([1, 2, 3], 6)]] }]
    changes := [
      change% "pairs[j][0] + pairs[j][1] * r" "pairs[j][1] + pairs[j][0] * r",
      change% "(zero, one, pairs)" "(one, zero, pairs)",
      change% "held == p[0] + p[0]" "held == p[0] + p[1]",
      change% "held == p[0]" "claim == p[0]",
      change% "held := p[0] + (p[1]" "held := p[1] + (p[0]",
      change% "(pairs, r)" "(pairs, claim)",
      change% "return held" "return claim"] },
  { text := shared ++ powers ++ squares ++ layers
    trials := [
      { subject := .definition key% "level", naturals := [1, 1]
        arguments := [fields [2, 3, 5, 7]] },
      { subject := .live key% "Tree" [key% "P"], naturals := [2, 0, 1]
        arguments := [given 13, fields [3, 5, 7, 11]] },
      { subject := .heard key% "Tree", naturals := [2], arguments := [given 13] },
      { subject := .decision key% "Tree", naturals := [2]
        arguments := [given 13, .tuple [.sequence #[
          .tuple [said [([1, 2, 3], 4)]],
          .tuple [said [([1, 99, 100], 6), ([1, 6, 2300], 7)]]]]] }]
    changes := [
      change% "low[j] * high[j]" "high[j] * low[j]",
      change% "halves[1]" "halves[0]",
      change% "(zero, one, table, held)" "(zero, one, table, claim)",
      change% "held := next" "held := claim",
      change% "(xs)
    return held" "(xs)
    return claim"] }]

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

end DemonstrandumTests.Text.Layers
