module

public import Demonstrandum.Text.Meaning
public import DemonstrandumTests.Text.Forms
public import QuodTests.Support.PrintedText
meta import DemonstrandumTests.Support.TextLines
meta import DemonstrandumTests.Text.Forms

/-!
# Rounds that call a protocol with rounds of its own

A sum-check over a table, and a loop that calls it at another size in each round and passes on what
the call gives. The sizes of a round have both the rounds before it and those after it in them. The
polynomial of a message has a known degree, and the definition that makes it has any. The protocols
stand here for their form, and nothing is said of what they show.
-/

namespace DemonstrandumTests.Text.Layers

open Quod.Datum Quod.Frontend QuodTests.Frontend Demonstrandum.Text
open Forms (units records)

@[expose] public section

/-- What the passages use. -/
def shared : List Nat := characters% "module layers

use arithmetic 1
"

/-- The sum of the powers of some polynomials of degree one, by its coefficients. The loop over the
polynomials begins with what another loop collects, and a power begins with one value. -/
def powers : List Nat := characters% "
def repeated<n: nat>(x: field) -> [field; n]:
    for i in 0..n collect (xs = y):
        y = x
    return xs

def times<k: nat>(zero: field, p: [field; k + 1], factor: [field; 2]) -> [field; k + 2]:
    kept = sequence::append<k + 1, 1, field>(p, [zero])
    moved = sequence::append<1, k + 1, field>([zero], p)
    for i in 0..k + 2 collect (product = c):
        c = kept[i] * factor[0] + moved[i] * factor[1]
    return product

def powers<d: nat, m: nat>(
        zero: field, one: field, pairs: [[field; 2]; m]) -> [field; d + 1]:
    mut sum = repeated<d + 1>(zero)
    for j in 0..m:
        mut p = [one]
        for k in 0..d carry (p: [field; k + 1]):
            p := times<k>(zero, p, pairs[j])
        for i in 0..d + 1 collect (next = c):
            c = sum[i] + p[i]
        sum := next
    return sum
"

/-- A sum-check for the squares of the values that a polynomial has where each variable is zero or
one. The table has its coefficients. -/
def squares : List Nat := characters% "
def bound<m: nat>(pairs: [[field; 2]; m], r: field) -> [field; m]:
    for j in 0..m collect (xs = x):
        x = pairs[j][0] + pairs[j][1] * r
    return xs

protocol Squares<n: nat> roles(P, public V)(
        zero: field @all, one: field @all, table: [field; 2 ^ n] @P, claim: field @all) -> (
        last: field @all):
    mut held = claim
    mut xs @P = table
    for i in 0..n carry (xs: [field; 2 ^ (n - i)]):
        pairs @P = sequence::chunks<2 ^ (n - i - 1), 2, field>(xs)
        p <- send powers<2, 2 ^ (n - i - 1)>(zero, one, pairs) to V
        guard @V held == p[0] + p[0] + p[1] + p[2]
        r <- draw field from V to P
        held := p[0] + (p[1] + p[2] * r) * r
        P:
            xs := bound<2 ^ (n - i - 1)>(pairs, r)
    return held
"

/-- The levels of a tree of products, from the root on. Each calls the sum-check at its own size, on
the claim that the one before it gives. -/
def layers : List Nat := characters% "
type Level<m: nat, k: nat> = [field; 2 ^ (m + k)]

def multiplied<m: nat>(halves: [[field; m]; 2]) -> [field; m]:
    low = halves[0]
    high = halves[1]
    for j in 0..m collect (products = x):
        x = low[j] * high[j]
    return products

def level<m: nat, k: nat>(leaves: Level<m, k>) -> [field; 2 ^ m]:
    mut xs = leaves
    for i in 0..k carry (xs: Level<m, k - i>):
        xs := multiplied<2 ^ (m + k - i - 1)>(
            sequence::chunks<2, 2 ^ (m + k - i - 1), field>(xs))
    return xs

def kept<m: nat, k: nat>(xs: Level<m, k>) -> Level<m, k>: xs

protocol Tree<n: nat> roles(P, public V)(
        zero: field @all, one: field @all, leaves: [field; 2 ^ n] @P, claim: field @all) -> (
        last: field @all):
    mut held = claim
    mut xs @P = leaves
    for i in 0..n carry (xs: Level<i, n - i>):
        table @P = level<i + 1, n - i - 1>(xs)
        next <- Squares<i + 1>(zero, one, table, held)
        held := next
        P:
            xs := kept<i, n - i>(xs)
    return held
"

/-- The text. -/
def characters : List Nat := shared ++ powers ++ squares ++ layers

end

printed_text (elaborateWith units characters records)

/-- The code of the text, by what it is of. -/
@[expose] public def lines : List Line := [
  ⟨.definition key% "repeated", Printed.repeated.linked⟩,
  ⟨.definition key% "times", Printed.times.linked⟩,
  ⟨.definition key% "powers", Printed.powers.linked⟩,
  ⟨.definition key% "bound", Printed.bound.linked⟩,
  ⟨.live key% "Squares" [key% "P"],
    Printed.Squares.linked.roleProgram? Printed.layers.vocabulary (.live [0])⟩,
  ⟨.live key% "Squares" [key% "P", key% "V"],
    Printed.Squares.linked.roleProgram? Printed.layers.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Squares", Printed.Squares.linked.hearer? Printed.layers.vocabulary⟩,
  ⟨.decision key% "Squares",
    Printed.Squares.linked.roleProgram? Printed.layers.vocabulary .decide⟩,
  ⟨.definition key% "multiplied", Printed.multiplied.linked⟩,
  ⟨.definition key% "level", Printed.level.linked⟩,
  ⟨.definition key% "kept", Printed.kept.linked⟩,
  ⟨.live key% "Tree" [key% "P"],
    Printed.Tree.linked.roleProgram? Printed.layers.vocabulary (.live [0])⟩,
  ⟨.live key% "Tree" [key% "P", key% "V"],
    Printed.Tree.linked.roleProgram? Printed.layers.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Tree", Printed.Tree.linked.hearer? Printed.layers.vocabulary⟩,
  ⟨.decision key% "Tree",
    Printed.Tree.linked.roleProgram? Printed.layers.vocabulary .decide⟩]

end DemonstrandumTests.Text.Layers
