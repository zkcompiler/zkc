module

public import QuodTests.Support.SourceText

/-!
# Texts of definitions and protocols

The texts whose declarations are written by hand in the tests of descriptions. Each is a module at
the vocabulary of that test.
-/

@[expose] public section

namespace QuodTests.Frontend.Texts

/-- The check of the three moves. -/
abbrev schnorr : List Nat := characters% "module schnorr

def check(h: group, a: group, c: field, z: field) -> bool:
    return group::exp(group::generator(), z) == group::mul(a, group::exp(h, c))
"

/-- A step that halves a table. -/
abbrev halving : List Nat := characters% "module halving

type Table<k: nat> = [field; 2 ^ k]

def halve<done: nat, after: nat>(t: Table<after + 1>) -> Table<after>: table::fold<after>(t)
"

/-- The definitions of the sumcheck, with loops in loops. -/
abbrev sumcheck : List Nat := characters% "module sumcheck

type Row<q: nat> = [field; q + 1]
type Message<q: nat> = [field; q + 2]
type Table<k: nat, q: nat> = [Row<q>; 2 ^ k]

def check_round<n: nat, q: nat>(claim: field, g: Message<q>) -> bool:
    return field::add(g[0], g[1]) == claim

def message<n: nat, q: nat>(table: Table<n + 1, q>) -> Message<q>:
    both = sequence::pairs<n, Row<q>>(table)
    for k in 0..q + 2 collect (said = total):
        x = field::ofNat(k)
        mut total = field::ofNat(0)
        one = field::ofNat(1)
        for i in 0..2 ^ n:
            low = both[i].0
            high = both[i].1
            mut product = one
            for j in 0..q + 1:
                product := field::mul(product,
                    field::add(low[j], field::mul(x, field::sub(high[j], low[j]))))
            total := field::add(total, product)
    return said

def fold<n: nat, q: nat>(table: Table<n + 1, q>, r: field) -> Table<n, q>:
    both = sequence::pairs<n, Row<q>>(table)
    for i in 0..2 ^ n collect (rows = row):
        low = both[i].0
        high = both[i].1
        for j in 0..q + 1 collect (row = item):
            item = field::add(low[j], field::mul(r, field::sub(high[j], low[j])))
    return rows

def challenges<n: nat, q: nat>(rounds: [(Message<q>, field); n]) -> [field; n]:
    for i in 0..n collect (coins = drawn):
        drawn = rounds[i].1
    return coins

def evaluate<n: nat, q: nat>(claim: (Table<n, q>, [field; n], field)) -> bool:
    mut t = claim.0
    point = claim.1
    reduced = claim.2
    for i in 0..n carry (t: Table<n - i, q>):
        t := fold<n - i - 1, q>(t, point[i])
    last = t[0]
    mut product = field::ofNat(1)
    for j in 0..q + 1:
        product := field::mul(product, last[j])
    return product == reduced
"

/-- The definitions of the test by folding, with choices and questions. -/
abbrev folding : List Nat := characters% "module folding

def fold(word: [bool; 4], r: bool) -> [bool; 2]:
    a = word[0]
    b = word[1]
    c = word[2]
    d = word[3]
    first = if r then c else false
    second = if r then d else false
    not_a = not a
    e = if first then not_a else a
    not_b = not b
    f = if second then not_b else b
    return [e, f]

def check(before: Oracle<codeword<4, bool>>, r: bool, after: Oracle<codeword<2, bool>>,
        at: index<2>) -> bool asks (codeword::query):
    low = position::lower(at)
    high = position::upper(at)
    a <- ask codeword::query<4, bool>(before, low)
    c <- ask codeword::query<4, bool>(before, high)
    e <- ask codeword::query<2, bool>(after, at)
    moved = if r then c else false
    not_a = not a
    folded = if moved then not_a else a
    not_e = not e
    return if folded then e else not_e
"

/-- The protocol of three moves and its check. -/
abbrev threeMoves : List Nat := characters% "module schnorr

def check(h: group, a: group, c: field, z: field) -> bool:
    return group::exp(group::generator(), z) == group::mul(a, group::exp(h, c))

pub protocol schnorr roles(P, public V)(h: group @all, x: field @P):
    r @P <- sample field
    a <- send group::exp(group::generator(), r) to V
    c <- draw field from V to P
    z <- send field::add(r, field::mul(c, x)) to V
    guard @V check(h, a, c, z)
"

/-- The three moves called by a protocol with a role that is given nothing and says nothing. -/
abbrev watched : List Nat := threeMoves ++ characters% "
protocol watched roles(P, public V, W)(h: group @all, x: field @P):
    () <- schnorr(h, x)
"

/-- Rounds that carry a public claim and a table of the prover that halves. -/
abbrev rounds : List Nat := characters% "module rounds

type Table<k: nat> = [field; 2 ^ k]

def accept(claim: field, said: field) -> bool = given

def halve<done: nat, after: nat>(t: Table<after + 1>) -> Table<after> = given

protocol rounds<n: nat> roles(P, public V)(claim: field @all, table: Table<n> @P) -> (
        last: field @all, rest: Table<0> @P):
    mut s = claim
    mut t @P = table
    for i in 0..n carry (t: Table<n - i>):
        m <- send round::message<n - i>(t) to V
        c <- draw field from V to P
        guard @V accept(s, m)
        s := field::mul(m, c)
        P:
            t := halve<i, n - i - 1>(t)
    return (s, t)
"

/-- The rounds of the sumcheck, which collect the coins. -/
abbrev sumcheckRounds : List Nat := characters% "module sumcheck

type Row<q: nat> = [field; q + 1]
type Message<q: nat> = [field; q + 2]
type Table<k: nat, q: nat> = [Row<q>; 2 ^ k]

def check_round<n: nat, q: nat>(claim: field, g: Message<q>) -> bool = given
def message<n: nat, q: nat>(table: Table<n + 1, q>) -> Message<q> = given
def fold<n: nat, q: nat>(table: Table<n + 1, q>, r: field) -> Table<n, q> = given

protocol sumcheck<n: nat, q: nat> roles(P, public V)(claim: field @all, table: Table<n, q> @P) -> (
        reduced: (field, [field; n]) @all, rest: Table<0, q> @P):
    mut s = claim
    mut t @P = table
    for i in 0..n carry (t: Table<n - i, q>) collect (point = c):
        g <- send message<n - i - 1, q>(t) to V
        c <- draw field from V to P
        guard @V check_round<n, q>(s, g)
        s := poly::eval<n, q>(g, c)
        P:
            t := fold<n - i - 1, q>(t, c)
    return ((s, point), t)
"

/-- A last check that reads an oracle message, and one that everyone computes. -/
abbrev terminal : List Nat := characters% "module terminal

type Row<q: nat> = [field; q + 1]
type Table<k: nat, q: nat> = [Row<q>; 2 ^ k]

def spot(w: Oracle<codeword<2, field>>, at: index<2>, value: field) -> bool:
    read <- ask codeword::query<2, field>(w, at)
    return read == value

def evaluate<n: nat, q: nat>(claim: (Table<n, q>, [field; n], field)) -> bool = given

protocol terminal<n: nat, q: nat> roles(P, public V)(
        claim: ((), [field; n], field) @all, x: field @P) -> value: field @all:
    w <- send [x, x] to V as oracle codeword<2, field>
    at <- draw index<2> from V to P
    reduced = claim.2
    guard @V spot(w, at, reduced)
    return reduced

protocol direct<n: nat, q: nat> roles(P, public V)(
        claim: (Table<n, q>, [field; n], field) @all, w: () @P, u: () @V) -> (
        rest: () @P, done: () @V):
    guard @V evaluate<n, q>(claim)
    return (w, u)
"

/-- The test by folding: two oracle messages, a plain one and two coins. -/
abbrev foldingTest : List Nat := folding ++ characters% "
protocol folding roles(P, public V)(word: [bool; 4] @P):
    before <- send word to V as oracle codeword<4, bool>
    r <- draw bool from V to P
    folded @P = fold(word, r)
    after <- send folded to V as oracle codeword<2, bool>
    last <- send folded[0] to V
    at <- draw index<2> from V to P
    guard @V check(before, r, after, at)
"

/-- Messages in private: a dealer to two roles, two roles to a third, and a dealer to the prover. -/
abbrev dealing : List Nat := characters% "module dealing

protocol delivery roles(D, A, B)(u: () @all, w: () @D) -> (
        done: () @all, rest: () @D, first: bool @A, second: bool @B):
    D:
        zero = false
        one = true
    a <- send zero from D privately to A
    b <- send one from D privately to B
    return (u, w, a, b)

protocol gathering roles(X, Y, Z)(u: () @all, w: () @X, v: () @Z) -> (
        done: () @all, left: () @X, got: bool @Y, right: () @Z):
    zero @X = false
    one @Z = true
    a <- send zero privately to Y
    b <- send one privately to Y
    return (u, w, a, v)

protocol dealt roles(D, P, public V)():
    bit @D = true
    s <- send bit privately to P
    m <- send s from P to all
    c <- draw bool from V to (D, P)
"

/-- Calls: two roles swap, one plays both, and a protocol of one role is called. -/
abbrev calling : List Nat := characters% "module calling

protocol child<n: nat> roles(P, public V)(xs: [bool; n] @all, x: bool @P, y: bool @V) -> (
        same: [bool; n] @all, a: bool @P, b: bool @V):
    m <- send x to V
    return (xs, x, y)

protocol pair roles(P, public V)(xs: [bool; 2] @all, x: bool @P, y: bool @V) -> (
        same: [bool; 2] @all, a: bool @P, b: bool @V):
    m <- send x to V
    return (xs, x, y)

protocol triple roles(P, public V)(xs: [bool; 3] @all, x: bool @P, y: bool @V) -> (
        same: [bool; 3] @all, a: bool @P, b: bool @V):
    m <- send x to V
    return (xs, x, y)

protocol parent roles(A, B)(u: () @all, x: bool @A, y: bool @B) -> (
        done: () @all, a: bool @A, b: bool @B):
    bit = true
    two = [bit, bit]
    three = [bit, bit, bit]
    (_, _, _) <- pair(two, x, y) roles (P = A, V = B)
    (_, b, _) <- triple(three, y, x) roles (P = B, V = A)
    (_, _, a) <- pair(two, x, x) roles (P = A, V = A)
    return (u, a, b)

protocol send_bit roles(S)(c: bool @all, x: bool @S) -> (same: bool @all, kept: bool @S):
    m <- send x to all
    return (c, x)

protocol read_after_call roles(S)(c: bool @all, x: bool @S) -> (same: bool @all, kept: bool @S):
    copy = (c,)
    (_, kept) <- send_bit(c, x)
    got = copy.0
    return (got, kept)
"

end QuodTests.Frontend.Texts

end
