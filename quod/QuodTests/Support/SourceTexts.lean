module

public import QuodTests.Support.SourceText

/-!
# Texts of definitions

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

end QuodTests.Frontend.Texts

end
