module

import DemonstrandumTests.Support.TextLines
import DemonstrandumTests.Text.Passages
import DemonstrandumTests.Text.Protocols
import QuodTests.Support.KernelRfl

/-!
# What the lines of a protocol find

Each change of a protocol here is found by the line of one of its programs: another message, coin or
question, another order of them, another sender or reader, another check, other names in a loop, and
another protocol or other players in a call. The runs are at values that are numbers
(`DemonstrandumTests.Text.Passages`). The messages that a decision reads are chosen so that it
accepts them in one trial. Each check that stands in a protocol does not hold in one of its trials:
a change that leaves the check out, or writes one that always holds, is found there.
-/

namespace DemonstrandumTests.Text.Protocols

open Quod.Datum Quod.Frontend QuodTests.Frontend Demonstrandum Demonstrandum.Text
open Forms (records)

/-- The functions of the vocabulary, the sum and the product of the field, which tell their operands
apart. -/
def functions : FunctionMeanings (fun _ => Nat) Printed.protocols.vocabulary.functions :=
  (.total fun _ values => weighted 1 2 values.1 values.2.1,
    .total fun _ values => product values.1 values.2.1, ())
where
  /-- The function in the place of the product. -/
  product : Nat → Nat → Nat := weighted 3 5

theorem checked : Printed.protocols.vocabulary.check = .ok () := by kernel_rfl

def field (value : Nat) : Numbered := .primitive key% "field" value
def fields (values : List Nat) : Numbered := .sequence (values.map field).toArray

/-- Where a side has no value for the parties of a program. -/
def nothing : Numbered := .tuple []

/-- The passages, with those that they use. -/
def passages : List Passage := [
  { text := shared ++ moves
    trials := [
      { subject := .live key% "Moves" [key% "P"], naturals := [0, 1]
        arguments := [field 13, field 3] },
      { subject := .heard key% "Moves", arguments := [field 13] },
      -- The third message is `near` the two before it, and is the first port or the first message.
      { subject := .decision key% "Moves"
        arguments := [field 13, .tuple [field 1, field 2, field 13]] },
      { subject := .decision key% "Moves"
        arguments := [field 1, .tuple [field 1, field 2, field 13]] },
      -- Here one of the two checks does not hold: the port is neither message, or it is the third
      -- one and that is not `near`.
      { subject := .decision key% "Moves"
        arguments := [field 5, .tuple [field 1, field 2, field 13]] },
      { subject := .decision key% "Moves"
        arguments := [field 14, .tuple [field 1, field 2, field 14]] }]
    changes := [
      change% "send r * x to V" "send x * r to V",
      change% "a <- send r * x to V
    c <- draw field from V to P
"
        "c <- draw field from V to P
    a <- send r * x to V
",
      change% "r @P <- sample field" "r @P <- ask hash<field>(x)",
      change% "c <- draw field from V to P" "c <- draw field from P to V",
      change% "near(a, c, b)" "near(a, b, c)",
      change% "    guard @V near(a, c, b)
" "",
      change% "a == h or b == h" "a == h and b == h",
      change% "a == h or b == h" "a == h or h == h",
      change% "ask hash<field>(b)" "ask hash<field>(a)",
      change% "e @P <- ask" "e @V <- ask",
      change% "z = b * c" "z = c * b",
      change% "x: field @P)" "x: field @all)",
      change% "return (z, e)" "return (c, e)"] },
  { text := shared ++ passes
    trials := [
      { subject := .live key% "Passes" [key% "P", key% "Q"], naturals := [0, 1, 2]
        arguments := [nothing, field 2, field 3] },
      { subject := .live key% "Passes" [key% "P"], naturals := [0, 1, 2]
        arguments := [nothing, field 2] },
      { subject := .live key% "Passes" [key% "Q"], naturals := [0, 1, 2]
        arguments := [nothing, field 3] },
      { subject := .heard key% "Passes", arguments := [nothing] },
      { subject := .decision key% "Passes"
        arguments := [nothing, .tuple [field 7, .nat 1, field 7]] },
      { subject := .decision key% "Passes"
        arguments := [nothing, .tuple [field 7, .nat 1, field 8]] }]
    changes := [
      change% "s := s * h" "s := h * s",
      change% "send s privately to Q" "send r privately to Q",
      change% "t <- send s privately to Q" "t <- send s to all",
      change% "u = t * y" "u = y * t",
      change% "v <- send u from Q to all
    c <- draw index<3> from V to (P, Q)
"
        "c <- draw index<3> from V to (P, Q)
    v <- send u from Q to all
",
      change% "draw index<3>" "draw index<4>",
      change% "send h to (Q, V)" "send r to (Q, V)",
      change% "guard @V w == v" "guard @V w == w"] },
  { text := shared ++ words
    trials := [
      { subject := .live key% "Words" [key% "P"], naturals := [1, 0, 1]
        arguments := [field 13, .tuple [fields [2, 3], field 4]] },
      { subject := .heard key% "Words", naturals := [1], arguments := [field 13] },
      -- The answers to the two questions are 1 and 2.
      { subject := .decision key% "Words", naturals := [1]
        arguments := [field 13, .tuple [.handle key% "row" [1] [] 5,
          .handle key% "codeword" [2] [.primitive key% "field"] 6, .nat 1, .nat 0]] },
      { subject := .decision key% "Words", naturals := [1]
        arguments := [field 14, .tuple [.handle key% "row" [1] [] 5,
          .handle key% "codeword" [2] [.primitive key% "field"] 6, .nat 1, .nat 0]] }]
    changes := [
      change% "send word to V as oracle row<k>" "send word to V as oracle codeword<2 ^ k, field>",
      change% "send word to V as oracle row<k>" "send word to V",
      change% "send [x, x] from P" "send word from P",
      change% "draw index<2 ^ k> from" "draw index<k> from",
      change% "query<k>(w, at)" "query<k>(w, first)",
      change% "y <- ask row::query<k>(w, at)
        z <- ask codeword::query<2, field>(u, first)
"
        "z <- ask codeword::query<2, field>(u, first)
        y <- ask row::query<k>(w, at)
",
      change% "near(y, z, h)" "near(z, y, h)",
      change% "near(y, z, h)" "h == h"] },
  { text := shared ++ rounds
    trials := [
      { subject := .live key% "Rounds" [key% "P"], naturals := [2, 0, 1]
        arguments := [field 2, field 3] },
      { subject := .heard key% "Rounds", naturals := [2], arguments := [field 2] },
      { subject := .decision key% "Rounds", naturals := [2]
        arguments := [field 2, .tuple [.sequence #[
          .tuple [field 11, field 1], .tuple [field 124, field 2]]]] },
      { subject := .decision key% "Rounds", naturals := [2]
        arguments := [field 2, .tuple [.sequence #[
          .tuple [field 11, field 1], .tuple [field 125, field 2]]]] }]
    changes := [
      change% "mut s = claim" "mut s = claim * claim",
      change% "mut t @P = x" "mut t @P = claim",
      change% "i in 0..n" "i in 0..1",
      change% "sums = m, points = c" "sums = c, points = m",
      change% "send s * t to V" "send t * s to V",
      change% "m <- send s * t to V
        c <- draw field from V to P
"
        "c <- draw field from V to P
        m <- send s * t to V
",
      change% "near(s, c, m)" "near(claim, c, m)",
      change% "        guard @V near(s, c, m)
" "",
      change% "guard @V near(s, c, m)
        s := m * c
"
        "s := m * c
        guard @V near(s, c, m)
",
      change% "s := m * c" "s := c * m",
      change% "t := t * c" "t := c * t",
      change% "return (s, t" "return (claim, t"] },
  { text := shared ++ nested
    trials := [
      { subject := .live key% "Nested" [key% "P"], naturals := [2, 3, 0, 1]
        arguments := [field 1, .sequence #[fields [2, 3, 4], fields [5, 6, 7]]] },
      { subject := .heard key% "Nested", naturals := [2, 3], arguments := [field 1] },
      { subject := .decision key% "Nested", naturals := [2, 1]
        arguments := [field 1, .tuple [.sequence #[
          .tuple [.sequence #[.tuple [field 1, field 2]], field 3],
          .tuple [.sequence #[.tuple [field 4, field 5]], field 6]]]] }]
    changes := [
      change% "ys @P = xs[i]" "ys @P = xs[0]",
      change% "send ys[j]" "send ys[0]",
      change% "j in 0..m" "j in 0..n",
      change% "a := b * c + a" "a := a * c + b",
      change% "        d <- draw" "            d <- draw",
      change% "a := a * d" "a := d * a"] },
  { text := shared ++ counted
    trials := [
      { subject := .live key% "Counted" [key% "P"], naturals := [1, 0, 1]
        arguments := [nothing, fields [2, 3]] },
      { subject := .heard key% "Counted", naturals := [1], arguments := [nothing] },
      { subject := .decision key% "Counted", naturals := [0]
        arguments := [nothing, .tuple [field 1,
          .sequence #[.tuple [.sequence #[.tuple [field 2, field 3]]]],
          .sequence #[.tuple [field 4], .tuple [field 5], .tuple [field 6]]]] }]
    changes := [
      change% "xs[0] * xs[n]" "xs[n] * xs[0]",
      change% "i in 0..n + 1:" "i in 0..n:",
      change% "j in 0..i + 1" "j in 0..n + 1",
      change% "send xs[i] * c" "send xs[0] * c",
      change% "i in 0..2 * n + 3" "i in 0..n + 3",
      change% "a := a * m" "a := m * a",
      change% "a := a * d" "a := d * a"] },
  { text := shared ++ moves ++ rounds ++ calls
    trials := [
      { subject := .live key% "Calls" [key% "A"], naturals := [1, 0, 1]
        arguments := [field 2, field 3] },
      { subject := .heard key% "Calls", naturals := [1], arguments := [field 2] },
      { subject := .decision key% "Calls", naturals := [1]
        arguments := [field 2, .tuple [
          .tuple [.sequence #[.tuple [field 11, field 1], .tuple [field 124, field 2]]],
          .tuple [field 382, field 1, field 1151]]] }]
    changes := [
      change% "Rounds<n + 1>(claim, x)" "Rounds<n + 1>(claim, claim)",
      change% "Moves(last, y)" "Moves(claim, y)",
      change% "Moves(last, y)" "Moves(last, x)",
      change% "(last, y, sums, points) <- Rounds<n + 1>(claim, x) roles (P = A, V = B)
    (z, kept) <- Moves(last, y) roles (P = A, V = B)
"
        "(last, y) <- Moves(claim, x) roles (P = A, V = B)
    (z, kept, sums, points) <- Rounds<n + 1>(last, y) roles (P = A, V = B)
",
      change% "sums[0] + points[n]" "points[0] + sums[n]",
      change% "sums[0] + points[n]" "sums[n] + points[n]",
      change% "roles (P = A, V = B)" "roles (P = A, V = A)"] },
  { text := shared ++ moves ++ repeats
    trials := [
      { subject := .live key% "Repeats" [key% "P"], naturals := [2, 0, 1]
        arguments := [field 13, field 3] },
      { subject := .heard key% "Repeats", naturals := [2], arguments := [field 13] },
      { subject := .decision key% "Repeats", naturals := [2]
        arguments := [field 13, .tuple [.sequence #[
          .tuple [.tuple [field 1, field 2, field 13]],
          .tuple [.tuple [field 3, field 8, field 49]]]]] }]
    changes := [
      change% "<- Moves(s, t)" "<- Moves(claim, t)",
      change% "<- Moves(s, t)" "<- Moves(s, x)",
      change% "s := z" "s := s",
      change% "t := kept" "t := t"] },
  { text := shared ++ passes ++ both
    trials := [
      { subject := .live key% "Both" [key% "P"], naturals := [0, 1]
        arguments := [nothing, .tuple [field 2, field 3]] },
      { subject := .heard key% "Both", arguments := [nothing] },
      { subject := .decision key% "Both"
        arguments := [nothing, .tuple [.tuple [field 7, .nat 1, field 7]]] }]
    changes := [
      change% "Passes(x, y)" "Passes(y, x)",
      change% "return u" "return x"] },
  { text := shared ++ passes ++ both ++ swaps
    trials := [
      { subject := .live key% "Swaps" [key% "R", key% "S"], naturals := [0, 1, 2]
        arguments := [nothing, field 2, field 3] },
      { subject := .live key% "Swaps" [key% "R"], naturals := [0, 1, 2]
        arguments := [nothing, field 2] },
      { subject := .live key% "Swaps" [key% "S"], naturals := [0, 1, 2]
        arguments := [nothing, field 3] },
      { subject := .heard key% "Swaps", arguments := [nothing] },
      { subject := .decision key% "Swaps"
        arguments := [nothing, .tuple [.tuple [field 7, .nat 1, field 7],
          .tuple [.tuple [field 8, .nat 2, field 8]], field 5, field 9]] }]
    changes := [
      change% "Passes(b, a) roles (P = S, Q = R, V = W)"
        "Passes(a, b) roles (P = R, Q = S, V = W)",
      change% "Both(b, b * b)" "Both(b * b, b)",
      change% "send y to (R, W)" "send u to (S, W)",
      change% "send u * v to all" "send y * v to all"] },
  { text := shared ++ keys
    trials := [
      { subject := .live key% "Keys" [key% "S"], naturals := [0]
        arguments := [nothing, nothing] },
      { subject := .heard key% "Keys", arguments := [nothing] },
      { subject := .decision key% "Keys", arguments := [nothing, .tuple [field 7]] }]
    changes := [
      change% "k <- sample field" "k <- ask mark<2>()",
      change% "send k * k to all" "send k to all",
      change% "return (key, k)" "return (key, key)"] },
  { text := shared ++ answers
    trials := [
      { subject := .live key% "Answers" [key% "P"], naturals := [0, 1]
        arguments := [nothing, field 5] },
      { subject := .live key% "Answers" [key% "V"], naturals := [0, 1]
        arguments := [nothing, field 4] },
      { subject := .decision key% "Answers"
        arguments := [nothing, .tuple [field 7, field 8, field 8]] },
      { subject := .decision key% "Answers"
        arguments := [nothing, .tuple [field 7, field 8, field 9]] }]
    changes := [
      change% "send x to V" "send x * x to V",
      change% "send key * a from V" "send a * key from V",
      change% "send b * x from P" "send a * x from P",
      change% "guard @V b == c" "guard @V b == a",
      change% "guard @V b == c" "guard @V b == b",
      change% "last @V = key * c" "last @V = c * key"] },
  { text := shared ++ alone
    trials := [
      { subject := .live key% "Alone" [], naturals := [0, 1], arguments := [field 2] },
      { subject := .live key% "Alone" [key% "V", key% "W"], naturals := [0, 1]
        arguments := [field 2, nothing, nothing] },
      { subject := .live key% "Alone" [key% "V"], naturals := [0, 1]
        arguments := [field 2, nothing] },
      { subject := .heard key% "Alone", arguments := [field 2] },
      { subject := .decision key% "Alone", arguments := [field 2, .tuple [field 7, field 8]] }]
    changes := [
      change% "c <- draw field from V" "c <- draw field from W",
      change% "c * d" "d * c"] },
  { text := shared ++ level
    trials := [
      { subject := .decision key% "Level", naturals := [1]
        arguments := [nothing, .tuple [.nat 5]] },
      { subject := .decision key% "Level", naturals := [2]
        arguments := [nothing, .tuple [.nat 5]] }]
    changes := [
      change% "n == 1" "n == 2",
      change% "n == 1" "a == 1",
      change% "n == 1" "n == n"] },
  { text := shared ++ later
    trials := [
      { subject := .decision key% "Later", naturals := [2]
        arguments := [field 13, .tuple [.sequence #[.tuple [field 7], .tuple [field 13]]]] },
      { subject := .decision key% "Later", naturals := [2]
        arguments := [field 13, .tuple [.sequence #[.tuple [field 13], .tuple [field 7]]]] }]
    changes := [
      change% "i == 0" "i == 1",
      change% "i == 0" "i == n",
      change% "a == h or i == 0" "a == h and i == 0",
      change% "a == h or i == 0" "h == h"] },
  { text := shared ++ folds
    trials := [
      { subject := .decision key% "Folds", naturals := [2]
        arguments := [.tuple [field 1, fields [1, 2]], .tuple [.sequence #[
          .tuple [field 29, field 1], .tuple [field 49, field 2]]]] },
      { subject := .decision key% "Folds", naturals := [2]
        arguments := [.tuple [field 1, fields [1, 3]], .tuple [.sequence #[
          .tuple [field 29, field 1], .tuple [field 49, field 2]]]] },
      { subject := .decision key% "Folds", naturals := [2]
        arguments := [.tuple [field 1, fields [1, 2]], .tuple [.sequence #[
          .tuple [field 29, field 1], .tuple [field 50, field 2]]]] }]
    changes := [
      change% "mut s = h" "mut s = c",
      change% "j in 0..n" "j in 0..i",
      change% "s := s * c" "s := c * s",
      change% "return s == a" "return a == a",
      change% "coins = c" "coins = a",
      change% "coins == hs" "hs == hs"] },
  { text := shared ++ levels
    trials := [
      { subject := .live key% "Levels" [key% "P"], naturals := [3, 0, 1]
        arguments := [nothing, .nat 5] },
      { subject := .decision key% "Above", naturals := [2, 1]
        arguments := [nothing, .tuple [.nat 5]] },
      { subject := .decision key% "Above", naturals := [2, 2]
        arguments := [nothing, .tuple [.nat 5]] },
      { subject := .decision key% "Levels", naturals := [0]
        arguments := [nothing, .tuple [.tuple [.nat 5]]] },
      { subject := .decision key% "Levels", naturals := [1]
        arguments := [nothing, .tuple [.tuple [.nat 5]]] }]
    changes := [
      change% "Above<n + 1, n>" "Above<n, n + 1>",
      change% "Above<n + 1, n>" "Above<1, n>",
      change% "Above<n + 1, n>(x)" "Above<n + 1, n>(n)",
      change% "n == nat::add(m, 1)" "m == nat::add(n, 1)",
      change% "n == nat::add(m, 1)" "n == n"] },
  { text := shared ++ tells
    trials := [
      { subject := .live key% "Tells" [key% "P"], naturals := [0, 1]
        arguments := [nothing, field 5] },
      { subject := .heard key% "Tells", arguments := [nothing] },
      { subject := .decision key% "Tells"
        arguments := [nothing, .tuple [field 7, field 8]] }]
    changes := [
      change% "one: field @all, other: field @P" "one: field @P, other: field @all",
      change% "return (a, b)" "return (b, a)"] },
  { text := shared ++ keys ++ lends
    trials := [
      { subject := .live key% "Lends" [key% "R"], naturals := [0, 1, 2]
        arguments := [nothing, nothing] },
      { subject := .live key% "Lends" [key% "S"], naturals := [0, 1, 2]
        arguments := [nothing, nothing] },
      { subject := .heard key% "Lends", arguments := [nothing] },
      { subject := .decision key% "Lends", arguments := [nothing, .tuple [.tuple [field 7]]] }]
    changes := [
      change% "roles (S = R)" "roles (S = S)",
      change% " roles (S = R)" ""] },
  { text := shared ++ grows
    trials := [
      { subject := .live key% "Grows" [key% "P"], naturals := [2, 0, 1]
        arguments := [field 2, fields [3, 5]] },
      { subject := .heard key% "Grows", naturals := [2], arguments := [field 2] },
      { subject := .decision key% "Grows", naturals := [2]
        arguments := [field 2, .tuple [.sequence #[.tuple [field 7], .tuple [field 8]]]] }]
    changes := [
      change% "ws[i]" "ws[0]",
      change% "xs[0]" "xs[i]",
      change% "(xs, [m * x])" "(xs, [x * m])",
      change% "append<i + 1, 1, field>(xs, [m * x])" "append<1, i + 1, field>([m * x], xs)"] },
  { text := shared ++ stairs
    trials := [
      { subject := .live key% "Stairs" [key% "P"], naturals := [2, 0, 1]
        arguments := [nothing, .tuple [field 2, fields [3, 5]]] },
      { subject := .heard key% "Stairs", naturals := [2], arguments := [nothing] },
      { subject := .decision key% "Stairs", naturals := [2]
        arguments := [nothing, .tuple [.sequence #[
          .tuple [fields [1], fields [1, 2]],
          .tuple [fields [3, 4], fields [5, 6, 7]]], fields [8, 9, 10]]] }]
    changes := [
      change% " carry (xs: [field; i + 1])" "",
      change% "carry (xs: [field; i + 1])" "carry (xs: [field; i + 2])",
      change% "lines = line" "lines = longer",
      change% "append<i + 1, 1, field>(xs, [ws[i]])" "append<1, i + 1, field>([ws[i]], xs)"] },
  { text := shared ++ turns
    trials := [
      { subject := .live key% "Turns" [key% "P"], naturals := [0, 1]
        arguments := [field 5, nothing] },
      { subject := .heard key% "Turns", arguments := [field 5] },
      { subject := .decision key% "Turns"
        arguments := [field 5, .tuple [field 7, fields [8, 9]]] }]
    changes := [
      change% "z := [x * a, a]" "z := [a, x * a]",
      change% "z := [x * a, a]
    b <- send z from P to V
"
        "b <- send z from P to V
    z := [x * a, a]
"] },
  { text := shared ++ shares
    trials := [
      { subject := .live key% "Shares" [key% "P", key% "Q"], naturals := [7, 5, 6]
        arguments := [nothing, field 2, field 3] },
      { subject := .live key% "Shares" [key% "P"], naturals := [7, 5, 6]
        arguments := [nothing, field 2] },
      { subject := .live key% "Shares" [key% "Q"], naturals := [7, 5, 6]
        arguments := [nothing, field 3] },
      { subject := .heard key% "Shares", arguments := [nothing] },
      { subject := .decision key% "Shares"
        arguments := [nothing, .tuple [field 7, field 8, field 9, field 10]] }]
    changes := [
      change% "send t * x to all" "send x * t to all",
      change% "send t * y to all" "send y * t to all",
      change% "send s to all" "send y to all",
      change% "send a * b from Q" "send a * b from P"] },
  { text := shared ++ pairs
    trials := [
      { subject := .live key% "Pairs" [key% "P"], naturals := [0, 1]
        arguments := [nothing, field 5] },
      { subject := .heard key% "Pairs", arguments := [nothing] },
      { subject := .decision key% "Pairs"
        arguments := [nothing, .tuple [field 7, field 8]] }]
    changes := [
      change% "return (a, b)" "return (b, a)"] }]

/-- The code of each program and the text do the same in its trials. -/
theorem isHeld : ∀ passage ∈ passages,
    passage.isHeld checked functions records lines = true := by
  each_member kernel_rfl

/-- Each decision accepts in a trial, so what it returns is seen in one. -/
theorem decisions_accept : ∀ line ∈ lines.filter (·.subject matches .decision _),
    isTried checked functions records lines passages line = true := by
  each_member kernel_rfl

/-- In a trial that ends at a check the decision has no value. -/
example :
    let trial : Trial :=
      { subject := .decision key% "Level", naturals := [2]
        arguments := [nothing, .tuple [.nat 5]] }
    let text := shared ++ level
    trial.isHeld checked functions records lines text = true ∧
      trial.hasValue checked functions records lines text = false := by
  constructor <;> kernel_rfl

/-- A trial with too few naturals holds of no text. -/
example : Trial.isHeld checked functions records lines
    { subject := .live key% "Alone" [], arguments := [field 2] } characters = false := by kernel_rfl

/-- **No change counts as found where the changed text says nothing**: here a call gives sequences
of another length than the results have that are made of them. -/
example :
    let trial : Trial :=
      { subject := .live key% "Calls" [key% "A"], naturals := [1, 0, 1]
        arguments := [field 13, field 3] }
    let text := shared ++ moves ++ rounds ++ calls
    let (old, new) := change% "Rounds<n + 1>" "Rounds<n>"
    trial.isHeld checked functions records lines text = true ∧
      trial.finds checked functions records lines (changed old new text) = false := by
  constructor <;> kernel_rfl

/-- **Each change is found**: with it the line of one of the programs does not hold. -/
theorem changes_are_found : ∀ passage ∈ passages, ∀ change ∈ passage.changes,
    passage.IsFound checked functions records lines change := by
  each_member each_member exact Passage.isFound checked functions records lines (by kernel_rfl)

end DemonstrandumTests.Text.Protocols
