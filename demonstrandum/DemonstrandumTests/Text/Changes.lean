module

import DemonstrandumTests.Support.TextLines
import DemonstrandumTests.Text.Meaning
import DemonstrandumTests.Text.Passages
import QuodTests.Frontend.Schemes
import QuodTests.Support.KernelRfl
import QuodTests.Support.SourceText

/-!
# What the line of a definition finds

Where one form of the language stands in the place of another, the line of the definition, of the
relation or of the decision does not hold: each is found by a run at values that are numbers
(`DemonstrandumTests.Text.Passages`).
-/

namespace DemonstrandumTests.Text

open Quod.Datum Quod.Frontend QuodTests.Frontend Demonstrandum Demonstrandum.Text

namespace Forms

/-! ## The text with each form -/

/-- The function in the place of the inverse. It has no value at zero. -/
def inverse (x : Nat) : Option Nat := if x = 0 then none else some (weighted 37 41 x 1)

/-- The functions of the units, no two of them the same, in the order of the vocabulary: the sum,
the inverse, the product, the power and the difference of the field, and the product of the group
with a number of the field on the right and on the left. -/
def functions : FunctionMeanings (fun _ => Nat) Printed.forms.vocabulary.functions :=
  (.total fun _ values => weighted 1 2 values.1 values.2.1,
    .guarded rfl fun _ values => inverse values.1,
    .total fun _ values => weighted 3 5 values.1 values.2.1,
    .total fun _ values => weighted 7 11 values.1 values.2.1,
    .total fun _ values => weighted 13 17 values.1 values.2.1,
    .total fun _ values => weighted 19 23 values.1 values.2.1,
    .total fun _ values => weighted 29 31 values.1 values.2.1, ())

theorem checked : Printed.forms.vocabulary.check = .ok () := by kernel_rfl

def field (value : Nat) : Numbered := .primitive key% "field" value
def group (value : Nat) : Numbered := .primitive key% "group" value
def fields (values : List Nat) : Numbered := .sequence (values.map field).toArray

/-- Where a side has no value for the parties of a program. -/
def nothing : Numbered := .tuple []

/-- The product of a number of the field and an element of the group. -/
def scaledBy (x g : Nat) : Numbered := group (weighted 29 31 x g)

/-- Another form, or another order, in the place of what a passage has. The reader refuses some of
the changed texts. Such a text says something all the same, and in one of the trials its run ends
with no fault. -/
def passages : List Passage := [
  { text := shared ++ constants
    trials := [
      { subject := .definition key% "constants", arguments := [field 2] }]
    changes := [
      change% "(3, true, false" "(4, true, false",
      change% "true, false, \"a" "true, true, \"a",
      change% "\"a\\x00\"" "\"a\\x01\"",
      change% "[x, (x)]" "[x]"] },
  { text := shared ++ sizes
    trials := [
      { subject := .definition key% "sizes", naturals := [3, 5]
        arguments := [
          .sequence (.replicate 8 (.bool true)), .nat 6, .sequence (.replicate 4 (.nat 5)),
          .tuple [fields [2, 3, 4], .sequence (.replicate 5 (.bool false))],
          .sequence #[.nat 0, .nat 1, .nat 2], .handle key% "row" [5] [] 8,
          .handle key% "codeword" [3] [.tuple [.primitive key% "field", .nat]] 9, .bytes ⟨#[1]⟩,
          .nat 2] }]
    changes := [
      change% "2 * (n + 1)]" "2 + (n + 1)]",
      change% "2 * (n + 1)]" "2 * (n * 1)]",
      change% "2 * (n + 1)]" "2 * n + 1]",
      change% "index<2 ^ k>, c" "index<2 * k>, c",
      change% "index<2 ^ k>, c" "index<k ^ 2>, c",
      change% "n + 3 - 2]" "n + 3 + 2]",
      change% "d: Row<n, k>" "d: Row<k, n>",
      change% "[index<i + 1> for i" "[index<n + 1> for i",
      change% "Oracle<row<k>>,
"
        "Oracle<row<n>>,
",
      change% "codeword<n, (field, nat)>" "codeword<n, (nat, field)>",
      change% "j: index<n>" "j: index<k>",
      change% "(nat, nat): (n, k)" "(nat, nat): (k, n)",
      change% "(nat, nat): (n, k)" "(nat, nat): (n, b)"] },
  { text := shared ++ parts
    trials := [
      { subject := .definition key% "parts"
        arguments := [.tuple [field 2, .tuple [field 3, field 4], field 5]] }]
    changes := [
      change% "(x, r, w) = p" "(w, r, x) = p",
      change% "(_, y) = r" "(y, _) = r",
      change% "p.1.0" "p.1.1"] },
  { text := shared ++ single
    trials := [
      { subject := .definition key% "single", arguments := [.tuple [field 2], field 3] }]
    changes := [
      change% "x * p.0" "p.0 * x",
      change% "p.0,), p.0" "p.0,), x",
      change% "p: (field,)" "p: (field, field)"] },
  { text := shared ++ items
    trials := [
      { subject := .definition key% "items"
        arguments := [fields [2, 3, 4],
          .sequence #[fields [5], fields [6, 7], fields [8, 9, 10]]] }]
    changes := [
      change% "(xs[2], ys" "(xs[1], ys",
      change% "ys[3 - 2]" "ys[3 - 1]"] },
  { text := shared ++ choices
    trials := [
      -- With these functions the product of 2 and 3 is 21, and their sum is 8.
      { subject := .definition key% "choices"
        arguments := [.bool true, field 2, field 3, field 21] },
      { subject := .definition key% "choices"
        arguments := [.bool true, field 2, field 3, field 8] },
      { subject := .definition key% "choices"
        arguments := [.bool false, field 2, field 3, field 8] }]
    changes := [
      change% "a and x * y" "a or x * y",
      change% "a and x * y" "a and y * x",
      change% "a or x + y" "a and x + y",
      change% "a or x + y" "a or y + x",
      change% "not a," "a,",
      change% "then x * y else y * x" "then y * x else x * y"] },
  { text := shared ++ signs
    trials := [
      { subject := .definition key% "signs", arguments := [field 2, field 3, group 4] }]
    changes := [
      change% "(x + y * x, x" "(x * y + x, x",
      change% "(x + y * x, x" "((x + y) * x, x",
      change% "x - y" "y - x",
      change% "x - y" "x + y",
      change% "x ^ y" "x * y",
      change% "(x + y) * g" "(x * y) * g",
      change% "g * x)" "x * g)"] },
  { text := shared ++ calls
    trials := [
      { subject := .definition key% "longer", naturals := [2, 5]
        arguments := [fields [2, 3], field 4] }]
    changes := [
      change% "append<n, 1, field>(xs, [x]), k" "append<1, n, field>([x], xs), k"] },
  { text := shared ++ calls
    trials := [
      { subject := .definition key% "twice", arguments := [fields [2, 3], field 4, field 5] }]
    changes := [
      change% "longer<2, 5>(xs, x)" "longer<2, 5>(xs, y)",
      change% "longer<3, 7>" "longer<3, 8>"] },
  { text := shared ++ orders
    trials := [
      { subject := .definition key% "orders", arguments := [field 7, field 1, field 3] },
      { subject := .definition key% "orders", arguments := [field 7, field 5, field 3] }]
    changes := [
      change% "second(x: field, y: field)" "second(y: field, x: field)",
      change% "asked(x) * asked(y)" "asked(y) * asked(x)",
      change% "[asked(y), asked(z)]" "[asked(z), asked(y)]",
      change% "second(asked(z), asked(x))" "second(asked(x), asked(z))",
      change% "then asked(y) else asked(z)" "then asked(z) else asked(y)"] },
  { text := shared ++ orders ++ skips
    trials := [
      { subject := .definition key% "skips", arguments := [field 2, field 1] },
      { subject := .definition key% "skips", arguments := [field 2, field 5] },
      { subject := .definition key% "skips", arguments := [field 5, field 3] }]
    changes := [
      change% "asked(x) == y and asked(y) == x" "asked(y) == x and asked(x) == y",
      change% "asked(x) == y and asked(y) == x" "asked(x) == y or asked(y) == x",
      change% "asked(y) == x or asked(x) == y" "asked(x) == y or asked(y) == x",
      change% "asked(y) == x or asked(x) == y" "asked(y) == x and asked(x) == y"] },
  { text := shared ++ orders ++ declines
    trials := [
      { subject := .definition key% "declines", arguments := [field 2, field 3] },
      { subject := .definition key% "declines", arguments := [field 0, field 3] }]
    changes := [
      -- At zero the run stops, and then nothing is asked.
      change% "z = field::inv(x)
    w = asked(z)"
        "w = asked(x)
    z = field::inv(x)",
      change% "w * y" "y * w"] },
  { text := shared ++ updates
    trials := [
      { subject := .definition key% "updates", arguments := [field 2, field 3] }]
    changes := [
      change% "z := z * w
    w := z * w"
        "w := z * w
    z := z * w",
      change% "z := z * w
"
        "mut v = z * w
"] },
  { text := shared ++ questions
    trials := [
      { subject := .definition key% "questions"
        arguments := [group 2, .handle key% "row" [2] [] 3,
          .handle key% "codeword" [3] [.primitive key% "field"] 4, .nat 1, .nat 2] }]
    changes := [
      change% "a <- ask group::hash(g)
    b <- ask row::query<2>(w, at)"
        "b <- ask row::query<2>(w, at)
    a <- ask group::hash(g)",
      change% "((b, c))" "((c, b))",
      change% "(_, e) <- ask" "(e, _) <- ask",
      change% "ask mark<2>()" "ask mark<3>()"] },
  { text := shared ++ rounds
    trials := [
      { subject := .definition key% "rounds", arguments := [fields [2, 3], field 4] }]
    changes := [
      change% "b := i" "b := b",
      change% "a * xs[i]" "a * xs[0]",
      change% "a := c" "a := a",
      change% "for i in 0..2:
        b"
        "for i in 0..1:
        b"] },
  { text := shared ++ grows
    trials := [
      { subject := .definition key% "grows", arguments := [field 2, field 3] }]
    changes := [
      change% "for i in 0..2 carry" "for i in 0..1 carry",
      change% "append<i + 1, 1, field>(xs, [y])" "append<i + 1, 1, field>(xs, [x])"] },
  { text := shared ++ widens
    trials := [
      { subject := .definition key% "widens", arguments := [field 2, field 3] }]
    changes := [
      change% "(xs, [y])" "(xs, [x])",
      change% "[5, 6]" "[6, 5]",
      change% "append<i + 2, 1, nat>(ns, [i])" "append<1, i + 2, nat>([i], ns)"] },
  { text := shared ++ table
    trials := [
      { subject := .definition key% "table", naturals := [2, 3]
        arguments := [.sequence #[fields [2, 3, 4], fields [5, 6, 7]], field 1] }]
    changes := [
      change% "i in 0..n" "i in 0..1",
      change% "j in 0..m" "j in 0..n",
      change% "rows[i]" "rows[0]",
      change% "b := a
        ys = rows[i]
        for j in 0..m:
"
        "ys = rows[i]
        for j in 0..m:
            b := a
"] },
  { text := shared ++ collects
    trials := [
      { subject := .definition key% "collects", arguments := [fields [2, 3]] }]
    changes := [
      change% "one = (i, j," "one = (j, i,",
      change% "asked(xs[j])" "asked(xs[i])"] },
  { text := shared ++ ramps
    trials := [
      { subject := .definition key% "ramps", naturals := [2]
        arguments := [.sequence #[fields [2], fields [3, 5], fields [7, 11, 13]]] }]
    changes := [
      change% "lines[n][n]" "lines[n][0]",
      change% "lines[n][n]" "lines[0][0]"] },
  { text := shared ++ keeps
    trials := [
      { subject := .definition key% "keeps", arguments := [fields [2, 3], field 4] }]
    changes := [
      change% "before = a
        a := asked(xs[i])"
        "a := asked(xs[i])
        before = a"] },
  { text := shared ++ picks
    trials := [
      { subject := .definition key% "picks", naturals := [1]
        arguments := [.nat 1, field 2, field 3] },
      { subject := .definition key% "picks", naturals := [2]
        arguments := [.nat 2, field 2, field 3] },
      { subject := .definition key% "picks", naturals := [2]
        arguments := [.nat 1, field 2, field 3] },
      { subject := .definition key% "picks", naturals := [2]
        arguments := [.nat 3, field 2, field 3] }]
    changes := [
      change% "n == 1" "n == 2",
      change% "then x else if" "then y else if",
      change% "then y else rest" "then rest else y",
      change% "== 5" "== 4",
      change% "(at), n)" "(at), 1)",
      change% "then x + y else x * y" "then x * y else x + y",
      change% "pick<n>" "pick<1>",
      change% "pick<n>" "pick<n + 1>"] },
  { text := shared ++ scaled
    trials := [
      { subject := .definition key% "Scaled", naturals := [3]
        arguments := [.tuple [group 2, scaledBy 2 2, .bool true],
          .tuple [field 2, .sequence #[.nat 1, .nat 2]]] },
      { subject := .definition key% "Scaled", naturals := [3]
        arguments := [.tuple [group 2, scaledBy 3 2, .bool true],
          .tuple [field 2, .sequence #[.nat 1, .nat 2]]] },
      { subject := .definition key% "Scaled", naturals := [3]
        arguments := [.tuple [group 2, scaledBy 3 2, .bool false],
          .tuple [field 2, .sequence #[.nat 1, .nat 1]]] },
      { subject := .definition key% "Scaled", naturals := [3]
        arguments := [.tuple [group 2, scaledBy 3 2, .bool false],
          .tuple [field 2, .sequence #[.nat 1, .nat 2]]] },
      { subject := .decision key% "Several", naturals := [3]
        arguments := [.tuple [group 2, group 2, .bool true], nothing] },
      { subject := .decision key% "Several", naturals := [3]
        arguments := [.tuple [group 2, group 3, .bool true], nothing] }]
    changes := [
      change% "n == 3 and (if b" "n == 3 or (if b",
      change% "x: field @P, h: group @(P, V)" "x: field @(P, V), h: group @P",
      change% "b: bool @all" "b: bool @P",
      change% "k: [index<n + 1>; 2] @P, b" "k: [index<n + 2>; 2] @P, b",
      change% "h == x * g else k[0] == k[1]" "k[0] == k[1] else h == x * g",
      change% "k[0] == k[1]" "k[0] == k[0]",
      change% "g == h" "g == g",
      change% "n == 3 and" "n == 4 and"] },
  { text := shared ++ tripled
    -- The sum of the number 2 of the field three times is 10 with these functions.
    trials := [
      { subject := .definition key% "Tripled"
        arguments := [.tuple [group 2, scaledBy 10 2], field 2] },
      { subject := .decision key% "Single"
        arguments := [.tuple [group 2, group 2], nothing] },
      { subject := .decision key% "Single"
        arguments := [.tuple [group 2, group 3], nothing] }]
    changes := [
      change% "(g, h) = claim" "(h, g) = claim",
      change% "claim.0 == claim.1" "claim.0 == claim.0"] },
  { text := shared ++ summed
    trials := [
      { subject := .definition key% "Summed", naturals := [2]
        arguments := [.tuple [group 2, scaledBy 5 (weighted 29 31 3 2)], fields [3, 5]] },
      { subject := .decision key% "Weighted", naturals := [2]
        arguments := [.tuple [group 2, group 2], nothing] },
      { subject := .decision key% "Weighted", naturals := [2]
        arguments := [.tuple [group 2, group 3], nothing] }]
    changes := [
      change% "mut a = g" "mut a = h",
      change% "xs[i] * a" "xs[0] * a",
      change% "i in 0..n" "i in 0..1",
      change% "g == h" "h == h"] },
  { text := shared ++ shown
    trials := [
      { subject := .definition key% "Shown", arguments := [.bool true, .tuple []] },
      { subject := .decision key% "Bare", arguments := [.bool true, nothing] },
      { subject := .decision key% "Bare", arguments := [.bool false, nothing] }]
    changes := [
      change% "Shown of Bare: not b" "Shown of Bare: b",
      change% "guard @V b" "guard @V b or not b"] }]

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

/-- A line of what the text does not have does not hold. -/
example : ∃ file, parse shared = .ok file ∧
    ¬ (Names.ofFile (I := counting checked functions) records file).Says
      ⟨.definition key% "signs", Printed.signs.linked⟩ :=
  not_as_said checked functions (naturals := []) (arguments := []) (by kernel_rfl)

/-- A line does not hold where the code has another number of static naturals than the text says. -/
example : ∃ file, parse (shared ++ characters% "
def longer<n: nat>(xs: [field; n], x: field) -> ([field; n + 1], nat):
    return (sequence::append<n, 1, field>(xs, [x]), n)
") = .ok file ∧
    ¬ (Names.ofFile (I := counting checked functions) records file).Says
      ⟨.definition key% "longer", Printed.longer.linked⟩ :=
  not_as_said checked functions (naturals := [2, 5]) (arguments := []) (by kernel_rfl)

/-! ## A mistake of the reader -/

/-- The lines of the definitions that the reader makes of a text. -/
def read (text : List Nat) : List Line :=
  match elaborateWith units text records with
  | .ok made => made.definitions.map fun one => ⟨.definition one.name, one.linked⟩
  | .error _ => []

/-- **A reader that takes one of these forms for the other is found.** It gives the code of the
changed text for the text as it is, and the two differ: `and` for `or`, the branches of a choice or
two operands exchanged. -/
example : ∀ passage ∈ passages.filter fun passage => passage.trials.any
      (·.subject ∈ [.definition key% "choices", .definition key% "orders"]),
    ∀ change ∈ passage.changes, (passage.trials.any fun trial =>
      trial.finds checked functions records (read (passage.at change)) passage.text) = true := by
  each_member each_member kernel_rfl

end Forms

/-! ## A text with a file -/

namespace Linear

open QuodTests.Cli.Linear (linear.vocabulary check.linked Linear.linked)

def functions : FunctionMeanings (fun _ => Nat) linear.vocabulary.functions :=
  (.total fun _ values => weighted 1 2 values.1 values.2.1,
    .total fun _ values => weighted 3 5 values.1 values.2.1, ())

/-- The code of `linear.quod` is not that of the text with a product in its check the other way
round. -/
example : ¬ Says linear.vocabulary (Units.records ++ Schemes.records)
    (changed_characters% "../../../quod/QuodTests/Cli/Linear/linear.quod"
      "sent + c * claim.1" "sent + claim.1 * c") lines :=
  not_says (by kernel_rfl) functions (line := ⟨.definition key% "check", check.linked⟩)
    (naturals := []) (arguments := [.tuple [.primitive key% "field" 1, .primitive key% "field" 1],
      .primitive key% "field" 1, .primitive key% "field" 0, .primitive key% "field" 2])
    (.head _) (by kernel_rfl)

/-- Nor is it that of the text in which the prover multiplies in the last message the other way
round. -/
example : ¬ Says linear.vocabulary (Units.records ++ Schemes.records)
    (changed_characters% "../../../quod/QuodTests/Cli/Linear/linear.quod"
      "r + c * x" "r + x * c") lines :=
  not_says (by kernel_rfl) functions
    (line := ⟨.live key% "Linear" [key% "P"],
      Linear.linked.roleProgram? linear.vocabulary (.live [0])⟩)
    (naturals := [0, 1])
    (arguments := [.tuple [.primitive key% "field" 1, .primitive key% "field" 1],
      .primitive key% "field" 5])
    (.tail _ (.tail _ (.head _))) (by kernel_rfl)

end Linear

end DemonstrandumTests.Text
