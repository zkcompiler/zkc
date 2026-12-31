module

public import Demonstrandum.Text.Meaning
public import DemonstrandumTests.Text.Forms
public import QuodTests.Support.PrintedText
meta import DemonstrandumTests.Support.TextLines
meta import DemonstrandumTests.Text.Forms

/-!
# A text with each form of a protocol

Protocols in which each statement stands, each way of holding a value and each kind of result. As in
the text with each form of a definition (`Forms`) a passage can be changed and read alone, after the
passages that it uses. At the end the statements that the tree of a text can have are compared with
those that stand here.
-/

namespace DemonstrandumTests.Text.Protocols

open Quod.Datum Quod.Frontend QuodTests.Frontend Demonstrandum.Text
open Forms (units records)

@[expose] public section

/-- What the protocols use. -/
def shared : List Nat := characters% "module protocols

use arithmetic 1
use asking 1

kind row<k: nat> = sequence::item<2 ^ k, field>

def near(x: field, y: field, z: field) -> bool: x * y == z
"

/-- Messages, a coin and two checks, of which the first applies a definition. -/
def moves : List Nat := characters% "
protocol Moves roles(P, public V)(h: field @all, x: field @P) -> (z: field @all, kept: field @P):
    r @P <- sample field
    a <- send r * x to V
    c <- draw field from V to P
    b <- send r + c * x from P to V
    guard @V near(a, c, b)
    guard @V a == h or b == h
    e @P <- ask hash<field>(b)
    z = b * c
    return (z, e)
"

/-- Two roles beside the verifier, a private message between them, and blocks of steps. -/
def passes : List Nat := characters% "
protocol Passes roles(P, Q, public V)(x: field @P, y: field @Q) -> (
        kept: field @Q, said: field @all):
    P:
        r <- sample field
        h <- ask hash<field>(r)
        mut s = r * x
        s := s * h
    t <- send s privately to Q
    Q:
        u = t * y
    v <- send u from Q to all
    c <- draw index<3> from V to (P, Q)
    w <- send h to (Q, V)
    guard @V w == v
    return (u, v)
"

/-- Messages that are committed to, which the check asks at an index. -/
def words : List Nat := characters% "
protocol Words<k: nat> roles(P, public V)(
        h: field @all, word: [field; 2 ^ k] @P, x: field @P):
    w <- send word to V as oracle row<k>
    u <- send [x, x] from P to V as oracle codeword<2, field>
    at <- draw index<2 ^ k> from V to P
    first <- draw index<2> from V to P
    guard @V:
        y <- ask row::query<k>(w, at)
        z <- ask codeword::query<2, field>(u, first)
        return near(y, z, h)
"

/-- Rounds with a value of everyone and one of a role that go from each round to the next. A result
of the role stands among those of everyone. -/
def rounds : List Nat := characters% "
protocol Rounds<n: nat> roles(P, public V)(claim: field @all, x: field @P) -> (
        last: field @all, kept: field @P, sums: [field; n] @all, points: [field; n] @all):
    mut s = claim
    mut t @P = x
    for i in 0..n collect (sums = m, points = c):
        m <- send s * t to V
        c <- draw field from V to P
        guard @V near(s, c, m)
        s := m * c
        P:
            t := t * c
    return (s, t, sums, points)
"

/-- Rounds in a round, where the items of a sequence are read. -/
def nested : List Nat := characters% "
protocol Nested<n: nat, m: nat> roles(P, public V)(
        xs: [[field; m]; n] @P, y: field @all) -> last: field @all:
    mut a = y
    for i in 0..n:
        ys @P = xs[i]
        for j in 0..m:
            b <- send ys[j] to V
            c <- draw field from V to P
            a := b * c + a
        d <- draw field from V to P
        a := a * d
    return a
"

/-- Numbers of rounds that are written with an operation, in a round also with its number. -/
def counted : List Nat := characters% "
protocol Counted<n: nat> roles(P, public V)(xs: [field; n + 1] @P) -> (
        last: field @all, points: [field; 2 * n + 3] @all):
    s @P = xs[0] * xs[n]
    b <- send s to V
    mut a = b
    for i in 0..n + 1:
        for j in 0..i + 1:
            c <- draw field from V to P
            m <- send xs[i] * c to V
            a := a * m
    for i in 0..2 * n + 3 collect (points = d):
        d <- draw field from V to P
        a := a * d
    return (a, points)
"

/-- Two calls one after the other, the first with a number that is written with an operation and
several results of everyone. -/
def calls : List Nat := characters% "
protocol Calls<n: nat> roles(A, public B)(claim: field @all, x: field @A) -> (
        z: field @all, kept: field @A):
    (last, y, sums, points) <- Rounds<n + 1>(claim, x) roles (P = A, V = B)
    (z, kept) <- Moves(last, y) roles (P = A, V = B)
    return (z * sums[0] + points[n], kept)
"

/-- A call in each round. -/
def repeats : List Nat := characters% "
protocol Repeats<n: nat> roles(P, public V)(claim: field @all, x: field @P) -> (
        z: field @all, kept: field @P):
    mut s = claim
    mut t @P = x
    for i in 0..n:
        (z, kept) <- Moves(s, t)
        s := z
        P:
            t := kept
    return (s, t)
"

/-- One role plays two, so the private message between them is no operation. -/
def both : List Nat := characters% "
protocol Both roles(P, public V)(x: field @P, y: field @P) -> u: field @P:
    (u, _) <- Passes(x, y) roles (Q = P)
    return u
"

/-- Two roles that have other places in the protocols that they call. The first of them has no part
in the second call, and each says what a call gave it. -/
def swaps : List Nat := characters% "
protocol Swaps roles(R, S, public W)(a: field @R, b: field @S) -> (
        last: field @all, kept: field @S):
    (u, v) <- Passes(b, a) roles (P = S, Q = R, V = W)
    y <- Both(b, b * b) roles (P = S, V = W)
    w <- send y to (R, W)
    m <- send u * v to all
    return (w * m, y)
"

/-- A protocol without a verifier: one role makes a value for everyone and keeps another. -/
def keys : List Nat := characters% "
protocol Keys roles(S)() -> (key: field @all, kept: field @S):
    S:
        k <- sample field
    key <- send k * k to all
    return (key, k)
"

/-- The verifier has a value of its own, says one, and keeps one. -/
def answers : List Nat := characters% "
protocol Answers roles(P, public V)(x: field @P, key: field @V) -> last: field @V:
    a <- send x to V
    b <- send key * a from V to P
    c <- send b * x from P to V
    guard @V b == c
    last @V = key * c
    return last
"

/-- Two public verifiers and no other role. Each draws a coin. -/
def alone : List Nat := characters% "
protocol Alone roles(public V, public W)(x: field @all) -> y: field @all:
    c <- draw field from V to all
    d <- draw field from W to all
    return x + c * d
"

/-- A check of a static natural, which reads no message. -/
def level : List Nat := characters% "
protocol Level<n: nat> roles(P, public V)(x: nat @P):
    a <- send x to V
    guard @V n == 1
"

/-- A check of the number of a round. -/
def later : List Nat := characters% "
protocol Later<n: nat> roles(P, public V)(h: field @all, x: field @P):
    for i in 0..n:
        a <- send x to V
        guard @V a == h or i == 0
"

/-- A loop in the check of a round, and a check of what all rounds give. The type of that is read
off a whole round. -/
def folds : List Nat := characters% "
protocol Folds<n: nat> roles(P, public V)(h: field @all, hs: [field; n] @all, x: field @P):
    for i in 0..n collect (coins = c):
        a <- send x to V
        c <- draw field from V to P
        guard @V:
            mut s = h
            for j in 0..n:
                s := s * c
            return s == a
    guard @V coins == hs
"

/-- A call with two static naturals, which stand in no type and in no number of rounds. -/
def levels : List Nat := characters% "
protocol Above<n: nat, m: nat> roles(P, public V)(x: nat @P):
    a <- send x to V
    guard @V n == nat::add(m, 1)

protocol Levels<n: nat> roles(P, public V)(x: nat @P):
    () <- Above<n + 1, n>(x)
"

/-- Two messages, of which one is a result of everyone and the other a result of a role. -/
def tells : List Nat := characters% "
protocol Tells roles(P, public V)(x: field @P) -> (one: field @all, other: field @P):
    a <- send x to V
    b <- send x * x to V
    return (a, b)
"

/-- One of two roles plays the role of a protocol that neither gives a value to. -/
def lends : List Nat := characters% "
protocol Lends roles(R, S, public W)() -> key: field @all:
    (key, _) <- Keys() roles (S = R)
    return key
"

/-- Rounds with a value whose type is another before each of them. Each reads an item of it. -/
def grows : List Nat := characters% "
protocol Grows<n: nat> roles(P, public V)(
        x: field @all, ws: [field; n] @P) -> xs: [field; n + 1] @all:
    mut xs = [x]
    for i in 0..n carry (xs: [field; i + 1]):
        m <- send xs[0] * ws[i] to V
        xs := sequence::append<i + 1, 1, field>(xs, [m * x])
    return xs
"

/-- Rounds whose messages have another type in each round. One of the messages is the item that the
round gives. -/
def stairs : List Nat := characters% "
protocol Stairs<n: nat> roles(P, public V)(
        x: field @P, ws: [field; n] @P) -> lines: [[field; i + 1] for i in 0..n] @all:
    mut xs @P = [x]
    for i in 0..n carry (xs: [field; i + 1]) collect (lines = line):
        line <- send xs to V
        P:
            xs := sequence::append<i + 1, 1, field>(xs, [ws[i]])
        longer <- send xs to V
    last <- send xs to V
    return lines
"

/-- A name that is given a value of another type. -/
def turns : List Nat := characters% "
protocol Turns roles(P, public V)(x: field @all):
    mut z = x
    a <- send z from P to V
    z := [x * a, a]
    b <- send z from P to V
"

/-- Two roles hold what one of them said to the other in private. Each says something of it with a
value of its own, and the text does not say who sends it. The last message is of what everyone
holds, and from the second role. -/
def shares : List Nat := characters% "
protocol Shares roles(P, Q, public V)(x: field @P, y: field @Q):
    t <- send x * x privately to Q
    s @Q = t * y
    a <- send t * x to all
    b <- send t * y to all
    c <- send s to all
    d <- send a * b from Q to all
"

/-- One result that has two parts. -/
def pairs : List Nat := characters% "
protocol Pairs roles(P, public V)(x: field @P) -> both: (field, field) @all:
    a <- send x to V
    b <- send x * x to V
    return (a, b)
"

/-- The text. -/
def characters : List Nat :=
  shared ++ moves ++ passes ++ words ++ rounds ++ nested ++ counted ++ calls ++ repeats ++ both ++
    swaps ++ keys ++ answers ++ alone ++ level ++ later ++ folds ++ levels ++ tells ++ lends ++
    grows ++ stairs ++ turns ++ shares ++ pairs

end

printed_text (elaborateWith units characters records)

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
  ⟨.live key% "Alone" [key% "V"],
    Printed.Alone.linked.roleProgram? Printed.protocols.vocabulary (.live [0])⟩,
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
    Printed.Folds.linked.roleProgram? Printed.protocols.vocabulary .decide⟩,
  ⟨.live key% "Above" [key% "P"],
    Printed.Above.linked.roleProgram? Printed.protocols.vocabulary (.live [0])⟩,
  ⟨.live key% "Above" [key% "P", key% "V"],
    Printed.Above.linked.roleProgram? Printed.protocols.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Above", Printed.Above.linked.hearer? Printed.protocols.vocabulary⟩,
  ⟨.decision key% "Above",
    Printed.Above.linked.roleProgram? Printed.protocols.vocabulary .decide⟩,
  ⟨.live key% "Levels" [key% "P"],
    Printed.Levels.linked.roleProgram? Printed.protocols.vocabulary (.live [0])⟩,
  ⟨.live key% "Levels" [key% "P", key% "V"],
    Printed.Levels.linked.roleProgram? Printed.protocols.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Levels", Printed.Levels.linked.hearer? Printed.protocols.vocabulary⟩,
  ⟨.decision key% "Levels",
    Printed.Levels.linked.roleProgram? Printed.protocols.vocabulary .decide⟩,
  ⟨.live key% "Tells" [key% "P"],
    Printed.Tells.linked.roleProgram? Printed.protocols.vocabulary (.live [0])⟩,
  ⟨.live key% "Tells" [key% "P", key% "V"],
    Printed.Tells.linked.roleProgram? Printed.protocols.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Tells", Printed.Tells.linked.hearer? Printed.protocols.vocabulary⟩,
  ⟨.decision key% "Tells",
    Printed.Tells.linked.roleProgram? Printed.protocols.vocabulary .decide⟩,
  ⟨.live key% "Lends" [key% "R", key% "S"],
    Printed.Lends.linked.roleProgram? Printed.protocols.vocabulary (.live [0, 1])⟩,
  ⟨.live key% "Lends" [key% "R", key% "S", key% "W"],
    Printed.Lends.linked.roleProgram? Printed.protocols.vocabulary (.live [0, 1, 2])⟩,
  ⟨.live key% "Lends" [key% "R"],
    Printed.Lends.linked.roleProgram? Printed.protocols.vocabulary (.live [0])⟩,
  ⟨.live key% "Lends" [key% "S"],
    Printed.Lends.linked.roleProgram? Printed.protocols.vocabulary (.live [1])⟩,
  ⟨.heard key% "Lends", Printed.Lends.linked.hearer? Printed.protocols.vocabulary⟩,
  ⟨.decision key% "Lends",
    Printed.Lends.linked.roleProgram? Printed.protocols.vocabulary .decide⟩,
  ⟨.live key% "Grows" [key% "P"],
    Printed.Grows.linked.roleProgram? Printed.protocols.vocabulary (.live [0])⟩,
  ⟨.live key% "Grows" [key% "P", key% "V"],
    Printed.Grows.linked.roleProgram? Printed.protocols.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Grows", Printed.Grows.linked.hearer? Printed.protocols.vocabulary⟩,
  ⟨.decision key% "Grows",
    Printed.Grows.linked.roleProgram? Printed.protocols.vocabulary .decide⟩,
  ⟨.live key% "Stairs" [key% "P"],
    Printed.Stairs.linked.roleProgram? Printed.protocols.vocabulary (.live [0])⟩,
  ⟨.live key% "Stairs" [key% "P", key% "V"],
    Printed.Stairs.linked.roleProgram? Printed.protocols.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Stairs", Printed.Stairs.linked.hearer? Printed.protocols.vocabulary⟩,
  ⟨.decision key% "Stairs",
    Printed.Stairs.linked.roleProgram? Printed.protocols.vocabulary .decide⟩,
  ⟨.live key% "Turns" [key% "P"],
    Printed.Turns.linked.roleProgram? Printed.protocols.vocabulary (.live [0])⟩,
  ⟨.live key% "Turns" [key% "P", key% "V"],
    Printed.Turns.linked.roleProgram? Printed.protocols.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Turns", Printed.Turns.linked.hearer? Printed.protocols.vocabulary⟩,
  ⟨.decision key% "Turns",
    Printed.Turns.linked.roleProgram? Printed.protocols.vocabulary .decide⟩,
  ⟨.live key% "Shares" [key% "P", key% "Q"],
    Printed.Shares.linked.roleProgram? Printed.protocols.vocabulary (.live [0, 1])⟩,
  ⟨.live key% "Shares" [key% "P", key% "Q", key% "V"],
    Printed.Shares.linked.roleProgram? Printed.protocols.vocabulary (.live [0, 1, 2])⟩,
  ⟨.live key% "Shares" [key% "P"],
    Printed.Shares.linked.roleProgram? Printed.protocols.vocabulary (.live [0])⟩,
  ⟨.live key% "Shares" [key% "Q"],
    Printed.Shares.linked.roleProgram? Printed.protocols.vocabulary (.live [1])⟩,
  ⟨.heard key% "Shares", Printed.Shares.linked.hearer? Printed.protocols.vocabulary⟩,
  ⟨.decision key% "Shares",
    Printed.Shares.linked.roleProgram? Printed.protocols.vocabulary .decide⟩,
  ⟨.live key% "Pairs" [key% "P"],
    Printed.Pairs.linked.roleProgram? Printed.protocols.vocabulary (.live [0])⟩,
  ⟨.live key% "Pairs" [key% "P", key% "V"],
    Printed.Pairs.linked.roleProgram? Printed.protocols.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Pairs", Printed.Pairs.linked.hearer? Printed.protocols.vocabulary⟩,
  ⟨.decision key% "Pairs",
    Printed.Pairs.linked.roleProgram? Printed.protocols.vocabulary .decide⟩]

/-! ## The statements that a protocol can have

Each of them stands in a protocol here, and so does each way of holding a value, each kind of result
and each kind of pattern. So a new one comes with a passage. -/

run_meta do
  let .ok file := parse characters | throwError "the text is refused"
  let present := (Lean.toExpr (file.items.filter (· matches .protocol _))).getUsedConstants
  let forms ← [``Stmt, ``Roles, ``Results, ``Pattern, ``Quod.Frontend.Part].flatMapM fun type =>
    return (← Lean.getConstInfoInduct type).ctors
  let missing := forms.filter (!present.contains ·)
  unless missing.isEmpty do throwError "these forms stand in no protocol of the text: {missing}"

end DemonstrandumTests.Text.Protocols
