module

public import DemonstrandumTests.Text.Forms
public import QuodTests.Support.PrintedText
meta import DemonstrandumTests.Text.Forms
meta import QuodTests.Support.TextLines

/-!
# A text with each form of a protocol

Protocols in which each statement stands, each way of holding a value and each kind of result. As in
the text with each form of a definition (`Forms`) a passage can be changed and read alone, after the
passages that it uses. At the end the statements that the tree of a text can have are compared with
those that stand here.
-/

namespace DemonstrandumTests.Text.Protocols

open Quod.Datum Quod.Frontend QuodTests.Frontend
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
protocol Words<k: nat> roles(P, public V)(word: [field; 2 ^ k] @P, x: field @P):
    w <- send word to V as oracle row<k>
    u <- send [x, x] from P to V as oracle codeword<2, field>
    at <- draw index<2 ^ k> from V to P
    first <- draw index<2> from V to P
    guard @V:
        y <- ask row::query<k>(w, at)
        z <- ask codeword::query<2, field>(u, first)
        return y == z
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

/-- The text. -/
def characters : List Nat :=
  shared ++ moves ++ passes ++ words ++ rounds ++ nested ++ counted ++ calls ++ repeats ++ both ++
    swaps ++ keys ++ answers ++ alone ++ level ++ later ++ folds

end

printed_text (elaborateWith units characters records)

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
