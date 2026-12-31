module

public import Demonstrandum.Text.Meaning
public import DemonstrandumTests.Text.Forms
public import QuodTests.Support.PrintedText
meta import DemonstrandumTests.Support.TextLines
meta import DemonstrandumTests.Text.Forms

/-!
# Sequences that the rounds of a loop make

A loop collects what its rounds say, and passes sequences on. The types are read off the text there:
of what is collected the item at each round, and of what is passed on the type before each round.
The code has them written. Here the lengths are static naturals, numbers of the round, and known
numbers of items whose own length is not known. What is collected is read at an item, passed on by
another loop, and said again as a whole. The items are of the field, bytes, sequences, pairs, and
messages that are committed to.
-/

namespace DemonstrandumTests.Text.Sequences

open Quod.Datum Quod.Frontend QuodTests.Frontend Demonstrandum.Text
open Forms (units records)

@[expose] public section

/-- What the protocols use. -/
def shared : List Nat := characters% "module sequences

use arithmetic 1
use asking 1

kind layer<k: nat> = sequence::item<2 ^ k, field>
"

/-- All that was said in the rounds is said again, and an item of it is a result. -/
def recalls : List Nat := characters% "
protocol Recalls<n: nat> roles(P, public V)(
        ws: [[field; i + 1] for i in 0..n + 2] @P) -> item: field @all:
    for i in 0..n + 2 collect (lines = line):
        line <- send ws[i] to V
    again <- send lines from P to V
    return lines[1][1]
"

/-- The number of rounds is known where the protocol is called, and it is not in the protocol. -/
def twice : List Nat := characters% "
protocol Twice roles(P, public V)(
        ws: [[field; i + 1] for i in 0..2] @P) -> square: field @all:
    item <- Recalls<0>(ws)
    square <- send item * item from P to V
    return square
"

/-- The fold of a table of two rows at a value. -/
def folded : List Nat := characters% "
def folded<m: nat>(rows: [[field; m]; 2], r: field) -> [field; m]:
    low = rows[0]
    high = rows[1]
    for j in 0..m collect (items = item):
        item = low[j] + high[j] * r
    return items
"

/-- A table that is folded at a coin in each round, as it is for a sum over it. A message is the sum
of a row of the table and of a value that everyone has. -/
def tables : List Nat := characters% "
def summed<m: nat>(start: field, xs: [field; m]) -> field:
    mut sum = start
    for j in 0..m:
        sum := sum + xs[j]
    return sum

protocol Tables<n: nat> roles(P, public V)(
        start: field @all, table: [field; 2 ^ n] @P) -> last: field @all:
    mut xs @P = table
    for i in 0..n carry (xs: [field; 2 ^ (n - i)]):
        rows @P = sequence::chunks<2, 2 ^ (n - i - 1), field>(xs)
        a <- send summed<2 ^ (n - i - 1)>(start, rows[1]) to V
        r <- draw field from V to P
        P:
            xs := folded<2 ^ (n - i - 1)>(rows, r)
    left <- send xs to V
    return left[0]
"

/-- A table that is folded in each round, and each of the tables is committed to. In a round the
decision asks for an entry of the table before it, and after the rounds for one of each table that
a round made. -/
def folds : List Nat := characters% "
protocol Folds<k: nat> roles(P, public V)(
        start: field @all, word: [field; 2 ^ k] @P) -> last: field @all:
    mut xs @P = word
    first <- send word to V as oracle layer<k>
    mut held = first
    for i in 0..k carry (
            xs: [field; 2 ^ (k - i)], held: Oracle<layer<k - i>>) collect (words = w):
        r <- draw field from V to P
        at <- draw index<2 ^ (k - i)> from V to P
        guard @V:
            y <- ask layer::query<k - i>(held, at)
            return y == r
        P:
            rows = sequence::chunks<2, 2 ^ (k - i - 1), field>(xs)
            xs := folded<2 ^ (k - i - 1)>(rows, r)
        w <- send xs to V as oracle layer<k - i - 1>
        held := w
    for j in 0..k:
        place <- draw index<2 ^ (k - j - 1)> from V to P
        guard @V:
            z <- ask layer::query<k - j - 1>(words[j], place)
            return z == start
    left <- send xs to V
    return left[0]
"

/-- Byte strings are passed on, alone and in a pair, and are collected. A round says the string at
its place. Where that is what was said last, it says what was said before it. -/
def words : List Nat := characters% "
protocol Words<n: nat> roles(P, public V)(xs: [bytes; n] @P, w: bytes @all) -> z: bytes @all:
    mut held = w
    mut both = (w, w)
    for i in 0..n collect (words = x):
        x <- send if held == xs[i] then both.1 else xs[i] from P to V
        held := x
        both := (held, both.0)
    y <- send words from P to V
    guard @V y == words
    z <- send held from P to V
    return z
"

/-- Each round draws a position, at which the next one reads a sequence. After the rounds it is read
at the first of them. -/
def places : List Nat := characters% "
protocol Places<n: nat> roles(P, public V)(
        xs: [field; 3] @P, first: index<3> @all) -> last: index<3> @all:
    mut at = first
    for i in 0..n + 1 collect (places = c):
        x <- send sequence::item<3, field>(xs, at) to V
        c <- draw index<3> from V to P
        at := c
    y <- send sequence::item<3, field>(xs, places[0]) to V
    return at
"

/-- Two rounds say a row each, of a length that is not known. A definition turns the rows about, so
often as is said, and they are said again, as are the coins. -/
def rows : List Nat := characters% "
def turned<n: nat, m: nat>(rows: [[field; n]; 2]) -> [[field; n]; 2]:
    mut kept = rows
    for i in 0..m:
        kept := [kept[1], kept[0]]
    return kept

protocol Rows<n: nat> roles(P, public V)(rows: [[field; n]; 2] @P) -> (
        said: [[field; n]; 2] @all, coins: [index<3>; 2] @all):
    for i in 0..2 collect (said = row, coins = c):
        row <- send rows[i] to V
        c <- draw index<3> from V to P
    again <- send turned<n, 3>(said) from P to V
    drawn <- send coins from P to V
    guard @V again == [said[1], said[0]]
    return (again, drawn)
"

/-- In each round two messages are said together again, and the next round has them. All of these
are said once more, and what else the rounds say is a part of a pair in a list. -/
def grid : List Nat := characters% "
protocol Grid<n: nat> roles(P, public V)(xs: [[field; 2]; n] @P, y: field @P) -> last: (
        field, [field; n]) @all:
    mut held @P = [y, y]
    for i in 0..n collect (rows = row, ends = b):
        x @P = xs[i]
        for j in 0..2 collect (cells = cell):
            cell <- send x[j] * held[j] to V
        row <- send cells from P to V
        b <- send held[1] to V
        P:
            held := row
    again <- send rows from P to V
    y0 <- send y to V
    both = [(y0, ends), (y0 * y0, ends)]
    return both[1]
"

/-- Rounds that pass on two pairs, each with a sequence in it. -/
def steps : List Nat := characters% "
protocol Steps<n: nat> roles(P, public V)(
        xs: [(field, [field; n]); 2] @P) -> last: [field; n] @all:
    mut held @P = xs
    for i in 0..n:
        r <- draw field from V to P
        P:
            (x, rest) = held[0]
            held := [held[1], (x * r, rest)]
    said <- send held to V
    (x, last) = said[1]
    y <- send x from P to V
    return last
"

/-- A loop in a loop collects two rows of a length that is not known. The outer loop tests them
against two others and collects one of them, or passes on what a role keeps for itself. -/
def pairs : List Nat := characters% "
def nested<n: nat>(cube: [[[field; n]; 2]; n], pair: [[field; n]; 2]) -> [[field; n]; n]:
    for i in 0..n collect (kept = low):
        rows = cube[i]
        for j in 0..2 collect (both = row):
            row = rows[j]
        low = if both == pair then both[0] else rows[1]
    return kept

protocol Pairs<n: nat> roles(P, public V)(
        cube: [[[field; n]; 2]; n] @P, start: [[field; n]; 2] @P):
    mut last @P = start
    for i in 0..n:
        for j in 0..2 collect (both = row):
            row <- send last[j] to V
        guard @V both[0] == both[1]
        again <- send [both[1], both[0]] from P to V
        guard @V again == both
        P:
            last := cube[i]
"

/-- Rows one after the other, as many as each is long, which is a power of two. There is no item
before the first round, where the type says a length that the kernel does not compute: zero times
that power. -/
def squares : List Nat := characters% "
def joined<m: nat, k: nat>(rows: [[field; m]; k], x: field) -> [field; m * k]:
    for i in 0..0 collect (none = y):
        y = x
    mut xs = none
    for j in 0..k carry (xs: [field; m * j]):
        xs := sequence::append<m * j, m, field>(xs, rows[j])
    return xs

def square<w: nat>(rows: [[field; 2 ^ w]; 2 ^ w], x: field) -> [field; 2 ^ w * 2 ^ w]:
    return joined<2 ^ w, 2 ^ w>(rows, x)
"

/-- The text. -/
def characters : List Nat :=
  shared ++ recalls ++ twice ++ folded ++ tables ++ folds ++ words ++ places ++ rows ++ grid ++
    steps ++ pairs ++ squares

end

printed_text (elaborateWith units characters records)

/-- The code of the text, by what it is of. -/
@[expose] public def lines : List Line := [
  ⟨.live key% "Recalls" [key% "P"],
    Printed.Recalls.linked.roleProgram? Printed.sequences.vocabulary (.live [0])⟩,
  ⟨.live key% "Recalls" [key% "P", key% "V"],
    Printed.Recalls.linked.roleProgram? Printed.sequences.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Recalls", Printed.Recalls.linked.hearer? Printed.sequences.vocabulary⟩,
  ⟨.decision key% "Recalls",
    Printed.Recalls.linked.roleProgram? Printed.sequences.vocabulary .decide⟩,
  ⟨.live key% "Twice" [key% "P"],
    Printed.Twice.linked.roleProgram? Printed.sequences.vocabulary (.live [0])⟩,
  ⟨.live key% "Twice" [key% "P", key% "V"],
    Printed.Twice.linked.roleProgram? Printed.sequences.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Twice", Printed.Twice.linked.hearer? Printed.sequences.vocabulary⟩,
  ⟨.decision key% "Twice",
    Printed.Twice.linked.roleProgram? Printed.sequences.vocabulary .decide⟩,
  ⟨.definition key% "folded", Printed.folded.linked⟩,
  ⟨.definition key% "summed", Printed.summed.linked⟩,
  ⟨.live key% "Tables" [key% "P"],
    Printed.Tables.linked.roleProgram? Printed.sequences.vocabulary (.live [0])⟩,
  ⟨.live key% "Tables" [key% "P", key% "V"],
    Printed.Tables.linked.roleProgram? Printed.sequences.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Tables", Printed.Tables.linked.hearer? Printed.sequences.vocabulary⟩,
  ⟨.decision key% "Tables",
    Printed.Tables.linked.roleProgram? Printed.sequences.vocabulary .decide⟩,
  ⟨.live key% "Folds" [key% "P"],
    Printed.Folds.linked.roleProgram? Printed.sequences.vocabulary (.live [0])⟩,
  ⟨.live key% "Folds" [key% "P", key% "V"],
    Printed.Folds.linked.roleProgram? Printed.sequences.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Folds", Printed.Folds.linked.hearer? Printed.sequences.vocabulary⟩,
  ⟨.decision key% "Folds",
    Printed.Folds.linked.roleProgram? Printed.sequences.vocabulary .decide⟩,
  ⟨.live key% "Words" [key% "P"],
    Printed.Words.linked.roleProgram? Printed.sequences.vocabulary (.live [0])⟩,
  ⟨.live key% "Words" [key% "P", key% "V"],
    Printed.Words.linked.roleProgram? Printed.sequences.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Words", Printed.Words.linked.hearer? Printed.sequences.vocabulary⟩,
  ⟨.decision key% "Words",
    Printed.Words.linked.roleProgram? Printed.sequences.vocabulary .decide⟩,
  ⟨.live key% "Places" [key% "P"],
    Printed.Places.linked.roleProgram? Printed.sequences.vocabulary (.live [0])⟩,
  ⟨.live key% "Places" [key% "P", key% "V"],
    Printed.Places.linked.roleProgram? Printed.sequences.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Places", Printed.Places.linked.hearer? Printed.sequences.vocabulary⟩,
  ⟨.decision key% "Places",
    Printed.Places.linked.roleProgram? Printed.sequences.vocabulary .decide⟩,
  ⟨.definition key% "turned", Printed.turned.linked⟩,
  ⟨.live key% "Rows" [key% "P"],
    Printed.Rows.linked.roleProgram? Printed.sequences.vocabulary (.live [0])⟩,
  ⟨.live key% "Rows" [key% "P", key% "V"],
    Printed.Rows.linked.roleProgram? Printed.sequences.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Rows", Printed.Rows.linked.hearer? Printed.sequences.vocabulary⟩,
  ⟨.decision key% "Rows",
    Printed.Rows.linked.roleProgram? Printed.sequences.vocabulary .decide⟩,
  ⟨.live key% "Grid" [key% "P"],
    Printed.Grid.linked.roleProgram? Printed.sequences.vocabulary (.live [0])⟩,
  ⟨.live key% "Grid" [key% "P", key% "V"],
    Printed.Grid.linked.roleProgram? Printed.sequences.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Grid", Printed.Grid.linked.hearer? Printed.sequences.vocabulary⟩,
  ⟨.decision key% "Grid",
    Printed.Grid.linked.roleProgram? Printed.sequences.vocabulary .decide⟩,
  ⟨.live key% "Steps" [key% "P"],
    Printed.Steps.linked.roleProgram? Printed.sequences.vocabulary (.live [0])⟩,
  ⟨.live key% "Steps" [key% "P", key% "V"],
    Printed.Steps.linked.roleProgram? Printed.sequences.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Steps", Printed.Steps.linked.hearer? Printed.sequences.vocabulary⟩,
  ⟨.decision key% "Steps",
    Printed.Steps.linked.roleProgram? Printed.sequences.vocabulary .decide⟩,
  ⟨.definition key% "nested", Printed.nested.linked⟩,
  ⟨.live key% "Pairs" [key% "P"],
    Printed.Pairs.linked.roleProgram? Printed.sequences.vocabulary (.live [0])⟩,
  ⟨.live key% "Pairs" [key% "P", key% "V"],
    Printed.Pairs.linked.roleProgram? Printed.sequences.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Pairs", Printed.Pairs.linked.hearer? Printed.sequences.vocabulary⟩,
  ⟨.decision key% "Pairs",
    Printed.Pairs.linked.roleProgram? Printed.sequences.vocabulary .decide⟩,
  ⟨.definition key% "joined", Printed.joined.linked⟩,
  ⟨.definition key% "square", Printed.square.linked⟩]

end DemonstrandumTests.Text.Sequences
