/-!
# Programs for the typing of bodies

Programs over the library of `NameCases`, in the block format. `accept` expects no source
refusal, `wait` also expects a waiting root, and `refuse <rule> <line>[:<column>]` gives
the first refusal. The suite checks the instances and reasons of waiting and typed-only roots.
A line `// sole package <qualified instance>` gives the only root with an admitted package.
A line `// uses <name>` says that some emitted package applies the operation or the
row of that name; `// not uses <name>` that none does; `// applies <name> <n>` that the packages
name the operation `n` times, once for each application of an operation of the core;
`// obligations <n>` that the laws typed leave `n` obligations; `// says <text>` and `// waits <text>` check a refusal or wait message.
-/

namespace Zkc.Tests.Frontend

def typingCases : String := "
=== identity | accept | a parameter is a value of its type (FN4)
module t
def id(x: nat) -> nat: x
def unit(x: nat): ()

=== literal-field | accept | a number checks against a field below its characteristic (TY6)
module t
type F = primitive(\"bls12-381.fr\")
def three(x: F) -> F: x + 3
// uses field.add

=== literal-characteristic | refuse TY6 3 | a number at least the characteristic is no element (TY6)
module t
type F = primitive(\"koala-bear\")
def bad(x: F) -> F: x + 2130706433

=== literal-group | refuse TY6 3 | the only literal of a group is `0` (TY6)
module t
type G = primitive(\"bls12-381.g1\")
def bad(g: G) -> G: g + 1

=== literal-group-zero | accept | `0` of a group is its identity (TY6)
module t
type G = primitive(\"bls12-381.g1\")
def zero() -> G: 0
// uses group.zero

=== literal-nonzero | accept | a number not a multiple of the characteristic is a unit (TY6)
module t
type F = primitive(\"koala-bear\")
def half(x: F) -> F: x / 2
def inverse(x: nonzero<F>) -> nonzero<F>: 1 / x
// uses field.inverse
// uses field.from_nonzero

=== literal-nonzero-zero | refuse TY6 3 | `0` is not a unit (TY6)
module t
type F = primitive(\"koala-bear\")
def bad(x: F) -> F: x / 0

=== literal-index | accept | a number below the bound is an index (TY6)
module t
def three() -> index<4>: 3

=== literal-bool | refuse TY6 2 | a number does not check against `bool` (TY6)
module t
def bad() -> bool: 1

=== units | accept | the units are closed under `*`, `/`, `^` and `-` (TY6)
module t
type F = primitive(\"koala-bear\")
def unit(x: nonzero<F>) -> nonzero<F>: -(1 / x) * x^3 / 2^5

=== static-literal | accept | a static natural is the number it evaluates to (TY2, TY6)
module t
type F = primitive(\"koala-bear\")
def scale<k: nat>(x: F) -> F where (k <= 20): x / 2^k
// instantiate: scale<3>

=== power-as-operand | accept | a power that no machine holds stays the operation that it writes where no static number is asked of it (TY2)
module t
def greater() -> bool: 2 ^ 1099511627776 > 3
// uses nat.pow

=== index-sized | refuse TY7 2 | an index of a sized collection needs its range below the size (TY7)
module t
def at(xs: [byte; 8], i: nat) -> byte: xs[i]

=== index-range | accept | an `index<s>` indexes a collection of `s` elements (TY7, TY8)
module t
def at(xs: [byte; 8], i: index<8>) -> byte: xs[i]
// uses fin.to_nat

=== index-guard | accept | a guard gives the range (TY4, TY9)
module t
def get(xs: [byte; 8], i: nat) -> byte:
    guard i < 8
    return xs[i]

=== index-unsized | refuse TY7 2 | a collection of run-time length needs the order fact (TY7)
module t
def first(xs: [byte]) -> byte: xs[0]

=== index-unsized-guard | accept | the order fact of a guard (TY4)
module t
def first(xs: [byte], i: nat) -> byte:
    guard i < length(xs)
    return xs[i]
// uses seq.length
// uses seq.at

=== index-subtraction | accept | `b - u` is below `b` when `1 <= u` (TY4)
module t
def last(xs: [byte], u: index<3>) -> byte:
    guard 1 <= u else refused
    guard u <= length(xs) else refused
    return xs[length(xs) - u]

=== index-sum | accept | `a + u` is at least `a` (TY4)
module t
def window(xs: [byte], start: nat, count: nat) -> [byte]:
    guard start + count <= length(xs)
    return xs[start..start + count]
// uses seq.slice

=== fact-scope | refuse TY7 5 | a fact made in an arm does not leave it (TY4)
module t
def f(xs: [byte], c: bool) -> byte:
    if c:
        guard 0 < length(xs)
    return xs[0]

=== fact-other-name | refuse TY7 4 | a fact is about its term (TY4)
module t
def f(xs: [byte], ys: [byte]) -> byte:
    guard 0 < length(xs)
    return ys[0]

=== narrowing-if | accept | the arms of an `if` have the facts of its condition and of its negation (TY9)
module t
def head(xs: [byte]) -> byte: if 0 < length(xs) then xs[0] else 0
def last(xs: [byte]) -> byte: if length(xs) < 1 then 0 else xs[length(xs) - 1]

=== narrowing-and | accept | the right operand of `and` has the facts of the left one (TY9)
module t
def starts(xs: [byte]) -> bool: 0 < length(xs) and xs[0] == 0
def empty_or(xs: [byte]) -> bool: length(xs) == 0 or xs[0] == 0

=== narrowing-and-order | refuse TY7 2 | the left operand has no fact of the right one (TY9)
module t
def starts(xs: [byte]) -> bool: xs[0] == 0 and 0 < length(xs)

=== and-condition | accept | a condition whose right operand needs a fact of the left one is a local `if`, and the choice on it is made one operand at a time: the arm of a condition that does not hold stands once per operand (TY9)
module t
def f(xs: [byte], n: nat) -> nat:
    mut out: nat = 0
    if 0 < length(xs) and xs[0] == 1:
        out := xs[0]
    else:
        out := n % 3
    return out
def g(xs: [byte], n: nat) -> nat: if 0 < length(xs) and xs[0] == 1 then xs[0] else n % 5
def h(xs: [byte]) -> byte:
    guard 0 < length(xs) and xs[0] == 1
    return xs[0]
def k(xs: [byte], n: nat) -> nat: if length(xs) == 0 or xs[0] == 1 then n / 7 else xs[0]
// applies nat.rem 4
// applies nat.div 2

=== and-condition-right | accept | an arm that needs a fact of the right operand of a condition computed as one local `if` is chosen one operand at a time (TY9)
module t
def f(i: nat, j: nat, ys: [byte; 4]) -> byte: if 1 <= i and (i - 1 < 3 and j < 4) then ys[j] else 0
def g(i: nat, j: nat, ys: [byte; 4]) -> byte: if i == 0 or (4 <= i - 1 or 4 <= j) then 0 else ys[j]
def h(i: nat, j: nat, ys: [byte; 4]) -> byte:
    mut out: byte = 0
    if 1 <= i and (i - 1 < 3 and j < 4):
        out := ys[j]
    return out
def k(i: nat, j: nat, ys: [byte; 4]) -> byte: if not (i == 0 or (4 <= i - 1 or 4 <= j)) then ys[j] else 0

=== and-regroup | accept | the right operand of `and` that needs a fact of the right operand of a left `and` computed as a local `if` (TY9)
module t
def f(i: nat, j: nat, ys: [byte; 4]) -> bool: (1 <= i and (i - 1 < 3 and j < 4)) and ys[j] == 0
def g(i: nat, j: nat, ys: [byte; 4]) -> bool: (i == 0 or (4 <= i - 1 or 4 <= j)) or ys[j] == 0
def h(i: nat, j: nat, ys: [byte; 4]) -> bool: not (i == 0 or (4 <= i - 1 or 4 <= j)) and ys[j] == 0

=== filter-choice | accept | a comprehension whose element needs a fact of the right operand of its condition, computed as one local `if`, takes the condition one operand at a time (TY9, TY11)
module t
def f(i: nat, js: [nat; 3], ys: [byte; 4]) -> [byte]: [ys[j] for j in js if 1 <= i and (i - 1 < 3 and j < 4)]
def g(i: nat, js: [nat; 3], ys: [byte; 4]) -> [byte]: [ys[j] for j in js if not (i == 0 or (4 <= i - 1 or 4 <= j))]

=== guard-not-or | accept | a guard on the negation of `or` is a guard on the negation of each operand (TY9)
module t
def f(i: nat, ys: [byte; 4]) -> byte:
    guard not (i == 0 or 4 <= i - 1) else refused
    return ys[i - 1]

=== loop-empty | accept | a loop of no iteration is a loop of the count 0, whose body has no fact (TY10)
module t
def f(xs: [byte; 0]) -> bool: ∀ i ∈ 0..0, xs[i] == 0
// uses loop

=== and-row | accept | `and` of operands that need no fact of each other is the boolean row
module t
def both(a: nat, b: nat) -> bool: a < 3 and b < 4
// uses bool.and

=== less-equal | accept | `a <= b` is `not (b < a)`
module t
def le(a: nat, b: nat) -> bool: a <= b
// uses bool.not
// uses nat.less

=== static-if | accept | an `if` on a static condition is the arm taken (TY9)
module t
pub def first<n: nat>(xs: [byte; n]) -> byte: if 0 < n then xs[0] else 0

=== static-if-taken | refuse TY7 2 | the arm taken is typed (TY9)
module t
pub def first<n: nat>(xs: [byte; n]) -> byte: if 0 <= n then xs[0] else 0

=== subtraction | refuse TY8 2 | a subtraction needs its order known (TY8)
module t
def minus(a: nat, b: nat) -> nat: a - b

=== subtraction-guard | accept | the order of a guard (TY8)
module t
def minus(a: nat, b: nat) -> nat:
    guard b <= a
    return a - b
// uses nat.sub

=== division | refuse TY8 2 | a division needs `1 <= b` (TY8)
module t
def quotient(a: nat, b: nat) -> nat: a / b

=== division-range | accept | the range of the divisor (TY8)
module t
def quotient(a: nat, b: index<4>) -> nat:
    guard 1 <= b
    return a / b + a % b

=== range-index | refuse TY8 2 | a natural where an index is expected needs its range (TY8)
module t
def next(i: index<8>) -> index<8>: i + 1

=== range-index-fits | accept | a range below the bound converts (TY5, TY8)
module t
def next(i: index<7>) -> index<8>: i + 1
// uses nat.below

=== widening | accept | `[T; s]` widens to `[T]`, `index<s>` to a larger one (TY5)
module t
def forget(xs: [byte; 4]) -> [byte]: xs
def larger(i: index<3>) -> index<8>: i
// uses seq.unsized
// uses fin.widen

=== sized-by-fact | accept | a collection of run-time length with the size fact converts (TY5)
module t
def eight(xs: [byte]) -> [byte; 8]:
    guard length(xs) == 8
    return xs
// uses seq.sized

=== sized-without-fact | refuse TY5 2 | without the fact it does not (TY5)
module t
def eight(xs: [byte]) -> [byte; 8]: xs

=== nonzero-by-fact | accept | a field element with the nonzero fact converts (TY5, TY9)
module t
type F = primitive(\"koala-bear\")
def inverse(x: F) -> F:
    guard x != 0
    return 1 / x
// uses field.is_nonzero
// uses field.nonzero

=== nonzero-without-fact | refuse TY5 3 | without the fact it does not (TY5)
module t
type F = primitive(\"koala-bear\")
def inverse(x: F) -> F: 1 / x

=== join-if | accept | the arms of an `if` meet at their join (TY5)
module t
def pick(c: bool, a: index<3>, b: index<5>) -> index<5>: if c then a else b

=== tuple-index | refuse TY7 2 | a tuple is indexed by a static natural (TY7)
module t
def pick(pair: (byte, byte), i: index<2>) -> byte: pair[i]

=== tuple-position | accept | a position of a tuple (TY7)
module t
def second(pair: (byte, nat)) -> nat: pair.1 + pair[0]

=== loop-range | refuse CT6 4 | a range needs `a <= b` (TY10, CT6)
module t
def f() -> nat:
    mut acc: nat = 0
    for i in 5..2:
        acc := acc + i
    return acc

=== loop-uniform | accept | a uniform loop over a static range carries its `mut` names (TY10)
module t
def total(xs: [byte; 4]) -> nat:
    mut acc: nat = 0
    for i in 0..4:
        acc := acc + xs[i]
    return acc

=== loop-runtime | accept | a loop with a run-time count (TY10)
module t
def total(xs: [byte], n: nat) -> nat:
    mut acc: nat = 0
    for i in 0..length(xs):
        acc := acc + xs[i]
    return acc

=== loop-collection | accept | a loop over a collection of run-time length (TY10)
module t
def total(xs: [byte]) -> nat:
    mut acc: nat = 0
    for x in xs:
        acc := acc + x
    return acc

=== loop-state | refuse TY10 4 | a loop with a run-time count carries state of one type (TY10)
module t
def shrink(xs: [byte; 8], n: index<4>) -> byte:
    mut rest = xs
    for i in 0..n:
        rest := rest[0..4]
    return rest[0]

=== loop-stepped-tuple | accept | a loop whose iterations type differently is its iterations in sequence (TY10)
module t
def firsts(t: ([byte; 2], [byte; 4])) -> nat:
    mut acc: nat = 0
    for j in 0..2:
        x = t[j]
        acc := acc + x[0]
    return acc

=== loop-static-index | accept | an index in a static position types each iteration (TY10)
module t
def sum(t: (nat, nat, nat)) -> nat:
    mut acc: nat = 0
    for j in 0..3:
        acc := acc + t[j]
    return acc

=== comprehension | accept | a comprehension collects (TY11)
module t
def doubled(xs: [byte; 4]) -> [nat; 4]: [x * 2 for x in xs]
def indices<n: nat>(xs: [byte; n]) -> [(index<n>, byte); n]: [(i, xs[i]) for i in 0..n]
def evens(xs: [byte]) -> [byte]: [x for x in xs if x % 2 == 0]
// instantiate: indices<3>

=== binder-natural | accept | `∑` over naturals carries its sum; its range is index by index (TY8, TY11)
module t
def weight(flags: [bool; 8]) -> index<9>: ∑ f ∈ flags, if f then 1 else 0
def value(units: [byte; 2]) -> index<65536>: ∑ i ∈ 0..2, units[i] * 256^i

=== binder-range | refuse TY8 2 | the range of a sum (TY8)
module t
def value(units: [byte; 9]) -> index<2^64>: ∑ i ∈ 0..9, units[i] * 256^i

=== binder-bool | accept | `∀` and `∃` (TY11)
module t
def all_small(xs: [byte]) -> bool: ∀ x ∈ xs, x < 16
def any_zero(xs: [byte; 4]) -> bool: any([x == 0 for x in xs])

=== binder-field | accept | `∑` on a field applies the row to the collected elements (TY11)
module t
type F = primitive(\"koala-bear\")
def total(xs: [F; 4]) -> F: ∑ x ∈ xs, x
def squares(xs: [F; 4]) -> F: sum([x * x for x in xs])
// uses seq.sum

=== binder-declared | refuse NL6 7 | `∑` on a declared type needs `add` and `zero` (NL6)
module t
type F = primitive(\"bls12-381.fr\")
struct Pair:
    pub left: F
    pub right: F
def add(a: Pair, b: Pair) -> Pair: Pair{left = a.left + b.left, right = a.right + b.right}
def total(xs: [Pair; 4]) -> Pair: ∑ x ∈ xs, x

=== binder-declared-zero | accept | with `zero` the form folds the home functions (NL6, TY11)
module t
struct Count:
    pub value: nat
def add(a: Count, b: Count) -> Count: Count{value = a.value + b.value}
def zero() -> Count: Count{value = 0}
def total(xs: [Count; 4]) -> Count: ∑ x ∈ xs, x

=== equality-structural | accept | `==` on tuples, records and variants is structural (TY12)
module t
use zkc::option::{Option}
struct Pair:
    pub left: nat
    pub right: bool
def same(a: Pair, b: Pair) -> bool: a == b
def same_pair(a: (nat, bool), b: (nat, bool)) -> bool: a != b
def same_option(a: Option<nat>, b: Option<nat>) -> bool: a == b
def same_bytes(a: [byte], b: [byte]) -> bool: a == b

=== equality-sizes | refuse TY12 2 | collections of different static sizes (TY12)
module t
def same(a: [byte; 2], b: [byte; 3]) -> bool: a == b

=== order-field | refuse TY12 3 | field elements are not ordered (TY12)
module t
type F = primitive(\"koala-bear\")
def less(a: F, b: F) -> bool: a < b

=== field-zero | accept | the comparison with `0` is the domain row (TY9)
module t
type F = primitive(\"koala-bear\")
def is_zero(a: F) -> bool: a == 0
// uses field.is_nonzero
// not uses field.equal

=== record | accept | a record is built, read and updated (TY13)
module t
struct Pair<T>:
    pub left: T
    pub right: T
def make(a: nat) -> Pair<nat>: Pair{left = a, right = a}
def swap(p: Pair<nat>) -> Pair<nat>: {p with left = p.right, right = p.left}
def left(p: Pair<nat>) -> nat:
    Pair{left, right} = p
    return left + p.right

=== record-missing | refuse TY13 6 | a construction gives every field (TY13)
module t
struct Pair:
    pub left: nat
    pub right: nat
def make(a: nat) -> Pair:
    return Pair{left = a}

=== match | accept | `match` binds the payload of each alternative (TY13)
module t
use zkc::option::{Option}
def or_zero(x: Option<nat>) -> nat:
    mut out: nat = 0
    match x:
        case Some(y):
            out := y
        case None:
            ()
    return out
def head(xs: [byte]) -> Option<byte>: if 0 < length(xs) then Some(xs[0]) else None

=== match-cover | refuse TY13 7 | `match` is exhaustive (TY13)
module t
enum Side:
    Left
    Right
def f(s: Side) -> nat:
    mut out: nat = 0
    match s:
        case Left:
            out := 1
    return out

=== event | refuse FN1 3 | an event stands only in a protocol body (FN1)
module t
def f(x: nat) -> nat:
    y <- send x to V
    return y

=== kernel-stop | refuse FN5 2 | a kernel stands on a `def` whose body cannot stop (FN5)
module t
#[kernel(\"test.first\")]
def first(xs: [byte]) -> byte:
    guard 0 < length(xs)
    return xs[0]

=== kernel-total | accept | a kernel on a body that cannot stop (FN5)
module t
#[kernel(\"test.double\")]
def double(x: nat) -> nat: x * 2

=== at-stop | refuse FN3 2 | a function named `at` cannot stop (FN3)
module t
def at(x: nat) -> nat:
    guard x < 4
    return x

=== stops-through-call | refuse FN5 5 | a function that calls a function that can stop can stop (FN2)
module t
def checked(x: nat) -> nat:
    guard x < 4
    return x
#[kernel(\"test.outer\")]
def outer(x: nat) -> nat: checked(x)

=== recursion | refuse NL1 3 | a definition reaches itself through bodies (NL1)
module t
def f(x: nat) -> nat: g(x)
def g(x: nat) -> nat: f(x)

=== arguments | accept | positional and named arguments (FN6)
module t
def sub(a: nat, b: nat) -> nat:
    guard b <= a
    return a - b
def call(x: nat) -> nat: sub(b = 1, a = x + 1)

=== arguments-missing | refuse FN6 3 | every parameter is given (FN6)
module t
def two(a: nat, b: nat) -> nat: a + b
def call(x: nat) -> nat: two(x)

=== inference | accept | static arguments are inferred from the arguments (SP6)
module t
def first<T, n: nat>(xs: [T; n]) -> T where (1 <= n): xs[0]
def use_it(xs: [byte; 3]) -> byte: first(xs)

=== inference-fails | refuse SP6 4 | an unknown that nothing gives (SP6)
module t
def zeros<n: nat>() -> [byte; n]: [0; n]
def g() -> nat:
    xs = zeros()
    return length(xs)

=== dot-call | accept | `e.m(a)` is the function of the home module of the type (NL5)
module t
struct Counter:
    pub value: nat
def bump(c: Counter, by: nat) -> Counter: Counter{value = c.value + by}
def twice(c: Counter) -> Counter: c.bump(1).bump(2)

=== dot-call-missing | refuse NL5 4 | the home module has the function (NL5)
module t
struct Counter:
    pub value: nat
def twice(c: Counter) -> Counter: c.bump(1)

=== operator-home | accept | an operator on a declared type is the function of the home module (NL6)
module t
struct Mod:
    pub value: index<7>
def add(a: Mod, b: Mod) -> Mod: Mod{value = (a.value + b.value) % 7}
def twice(a: Mod) -> Mod: a + a

=== operator-scalar | refuse NL6 3 | the scalar stands on the right of the point (§3.5)
module t
type G = primitive(\"bls12-381.g1\")
def bad(g: G, r: G::Scalar) -> G: r * g

=== operator-power-group | refuse NL6 3 | a group has no `^` (§3.5)
module t
type G = primitive(\"bls12-381.g1\")
def bad(g: G, r: G::Scalar) -> G: g ^ r

=== sort-member | accept | a function member of a sort applies its row (§7.4)
module t
type F = primitive(\"koala-bear\")
def lift(n: nat) -> F: F::from_nat(n)
// uses field.from_nat

=== partial | refuse SP9 5 | a member that can stop is declared `partial` (SP9)
module t
interface I:
    def small(x: nat) -> nat
module M: I:
    def small(x):
        guard x < 4
        return x
def g(x: nat) -> nat: M::small(x)

=== member-without-interface | refuse SP8 3 | a module that implements no interface has no member definition (SP8, GR4)
module t
module M:
    def b():
        return ()
// says `M` defines `b` as a member, and implements no interface

=== deployed-rational-result | refuse TY1 2 | `rational` is a type of specifications (TY1)
module t
def bound(e: nat) -> rational: e / 3

=== spec-call | refuse SX2 3 | deployed code does not call a specification function (SX2)
module t
spec def half(x: nat) -> nat: x / 2
def f(x: nat) -> nat: half(x)

=== relation-formula | accept | a relation's formula is a `bool` that cannot stop, applied with its split (SX3)
module t
relation Below(x: nat; y: nat): y < x
relation Twice(x: nat; y: nat, z: nat): Below(x; y) and Below(x; z)
spec def check(x: nat) -> bool: Twice(x; 1, 2)

=== relation-split | refuse SX3 3 | an application gives each side as many arguments as the relation has (SX3)
module t
relation Below(x: nat; y: nat): y < x
spec def check(x: nat) -> bool: Below(x, 1)

=== relation-stops | refuse FN3 5 | the formula of a relation cannot stop (FN3)
module t
def checked(x: nat) -> nat:
    guard x < 4
    return x
relation Small(x: nat): checked(x) == 0

=== rational | accept | `rational` in a specification: naturals converted, `/` exact, integer exponents (TY8)
module t
spec def bound(e: nat, k: nat) -> rational: (1 - e / 2^k)^3 + 2^-64
spec def small(e: nat) -> bool: bound(e, 4) <= 1 / 2

=== mixed-roots | accept | a deployed function alongside a specification without a checked form
module t
def run(x: nat) -> nat: x
spec def half(x: nat) -> rational: x / 2
// sole package t::run

=== rational-denominator | refuse TY5 2 | a Boolean denominator has the wrong operand type
module t
spec def half(x: nat) -> rational: x / true

=== guarded-rational-index | wait | the guard bounds the index in the specification
module t
spec def half(xs: [nat], i: nat) -> rational:
    guard i < length(xs)
    return xs[i] / 2

=== unguarded-rational-index | wait | the specification waits before its body facts are decided
module t
// Once facts are decided for a rational body, the unguarded access must be refused under TY7.
spec def half(xs: [nat], i: nat) -> rational: xs[i] / 2

=== static-rational-index | wait | an index beyond a fixed length inside a rational quotient
module t
// Once facts are decided for a rational body, the index 5 of three elements must be refused under TY7.
spec def half(xs: [nat; 3]) -> rational: xs[5] / 2

=== formal-signature-facts | wait | a formal type in the signature leaves the facts of a natural body undecided
module t
spec type Poly = external(\"poly\")
// Once facts are decided for a body behind such a signature, the index 5 of three elements must be refused under TY7.
spec def r(p: Poly, xs: [nat; 3]) -> nat: xs[5]

=== rational-remainder | refuse TY8 2 | `%` is not an operator of `rational` (TY8)
module t
spec def bound(e: nat) -> rational: e % 3

=== rational-deployed | refuse TY1 2 | `rational` is a type of specifications (TY1)
module t
def bound(e: nat) -> rational: e

=== law-interface | accept | a law of an interface is typed at each implementing module, and leaves an obligation (SP10)
module t
interface Doubler:
    def double(x: nat) -> nat
    law even(x: nat): double(x) % 2 == 0
module Twice: Doubler:
    def double(x): x + x
module Shifted: Doubler:
    def double(x): 2 * x + 2
// obligations 2

=== law-own | accept | a law with static parameters of its own is typed at their default values, where its `where` holds (SP10, SP7)
module t
interface Halver:
    def half<n: nat>(xs: [byte; 2 * n]) -> [byte; n]
    law keeps<n: nat>(xs: [byte; 2 * n]) where (1 <= n): half<n = n>(xs)[0] == xs[0]
module Front: Halver:
    def half(xs): xs[0..n]
// obligations 3

=== law-module | accept | a law of a module is typed and leaves an obligation of the module (SP10)
module t
def double(x: nat) -> nat: x + x
law even(x: nat): double(x) % 2 == 0
// obligations 1

=== law-stops | refuse SP10 5 | a law is an expression that cannot stop (SP10, FN3)
module t
def checked(x: nat) -> nat:
    guard x < 4
    return x
law small(x: nat): checked(x) < 4

=== member-own-static | accept | a member function with static parameters of its own: written, or inferred (SP8, SP6)
module t
interface Halver:
    def half<n: nat>(xs: [byte; 2 * n]) -> [byte; n]
module Front: Halver:
    def half(xs): xs[0..n]
def f(xs: [byte; 4]) -> [byte; 2]: Front::half(xs)
def g(xs: [byte; 6]) -> bool:
    h = Front::half<n = 3>(xs)
    return h[0] == xs[0]

=== member-call-body-where | accept | inferred and written arguments satisfy the conditions of a member with a body
module t
interface Bounded<cap: nat>:
    nat Limit
    def f<n: nat>(xs: [nat; n]) -> nat where (n <= cap, n <= Self::Limit)
module Body: Bounded<4>:
    nat Limit = 3
    def f(xs): n
def inferred(xs: [nat; 3]) -> nat: Body::f(xs)
def written(xs: [nat; 2]) -> nat: Body::f<2>(xs)

=== member-call-row-accept | accept | a primitive member is emitted when its own bound and where hold
module t
use zkc::algebra::{Group}
type G = primitive(\"bls12-381.g1\")
interface Equality:
    def equal<T: Group>(a: T, b: T) -> bool where (2 <= T::Order)
module Row: Equality = primitive(\"group.equal\")
def use_it(a: G, b: G) -> bool: Row::equal<G>(a, b)
// uses group.equal

=== member-call-receiver-where | refuse SP4 4 | the same inferred argument is accepted by one receiver and exceeds the other receiver's limit
module t
interface Bounded<cap: nat>:
    nat Limit
    def f<n: nat>(xs: [nat; n]) -> nat where (n <= cap, n <= Self::Limit)
module Wide: Bounded<4>:
    nat Limit = 3
    def f(xs): n
module Narrow: Bounded<4>:
    nat Limit = 2
    def f(xs): n
def select<H: Bounded<4>>(xs: [nat; 3]) -> nat: H::f(xs)
def wide(xs: [nat; 3]) -> nat: select<Wide>(xs)
def narrow(xs: [nat; 3]) -> nat: select<Narrow>(xs)
// sole package t::wide
// says 3 <= 2

=== member-call-row-where | refuse SP4 3 | a primitive member must satisfy its own where using the applied interface arguments
module t
interface Bounded<cap: nat>:
    def f<n: nat>(xs: [nat; n]) -> nat where (n <= cap)
module Wide: Bounded<4> = primitive(\"project.wide\")
module Narrow: Bounded<2> = primitive(\"project.narrow\")
def use_it(xs: [nat; 3]) -> nat:
    first = Wide::f<3>(xs)
    return first + Narrow::f<3>(xs)
// says 3 <= 2

=== member-call-proof-bound | accept | a deployed call defers an interface bound that contains a proof-only argument
module t
interface Sized<n: nat>
interface I:
    def copy<spec e: nat>(x: bool) -> bool where (Self: Sized<e>)
module M: I + Sized<1>:
    def copy(x): x
def evaluate(x: bool) -> bool: M::copy(x)

=== member-call-bound | refuse SP3 4 | a concrete member enforces its own sort bound
module t
use zkc::algebra::{PrimeField}
interface Bounded:
    def f<T: PrimeField>(x: T) -> T
module Body: Bounded:
    def f(x): x
def use_it(x: nat) -> nat: Body::f(x)
// says is not of sort

=== nested-payload | accept | a pattern inside a payload: a tuple, and the alternative of a variant with one alternative (TY13)
module t
enum Wrapped:
    Wrap(nat, bool)
enum Shape:
    Point
    Pair((nat, Wrapped))
def f(s: Shape) -> nat:
    mut out: nat = 0
    match s:
        case Pair((a, Wrap(b, _))):
            out := a + b
        case Point:
            ()
    return out

=== nested-refutable | refuse TY13 6 | a pattern inside a payload covers every value of its type (TY13)
module t
use zkc::option::{Option}
def f(o: Option<Option<nat>>) -> nat:
    mut out: nat = 0
    match o:
        case Some(Some(x)):
            out := x
        case None:
            ()
    return out

=== opaque-members | accept | an operator, a form and `==` on a type member of a module parameter are members of the interface (NL6, SP12)
module t
interface Carrier:
    type T
    def zero() -> T
    def add(a: T, b: T) -> T
    def equal(a: T, b: T) -> bool
module Weird: Carrier:
    type T = nat
    def zero(): 1
    def add(a, b): a * b + 1
    def equal(a, b): a + 1 == b
pub def twice<X: Carrier>(x: X::T) -> X::T: x + x
pub def total<X: Carrier, n: nat>(xs: [X::T; n]) -> X::T: ∑ x ∈ xs, x
pub def same<X: Carrier>(x: X::T, y: X::T) -> bool: x == y
pub def pair<X: Carrier>(p: (X::T, nat), q: (X::T, nat)) -> bool: p == q

=== opaque-equal | refuse SP12 6 | `==` on a type member whose interface declares no `equal` (SP12)
module t
interface Carrier:
    type T
module Naturals: Carrier:
    type T = nat
pub def same<X: Carrier>(x: X::T, y: X::T) -> bool: x == y

=== opaque-operator | refuse NL6 8 | an operator whose member the interface does not declare (NL6)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
module Naturals: Carrier:
    type T = nat
    def add(a, b): a + b
pub def square<X: Carrier>(x: X::T) -> X::T: x * x

=== opaque-literal | refuse TY6 8 | a number does not check against a type member (TY6)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
module Naturals: Carrier:
    type T = nat
    def add(a, b): a + b
pub def next<X: Carrier>(x: X::T) -> X::T: x + 1

=== opaque-carrier | refuse SP12 8 | a value of the definition is not a value of the type member (SP12)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
module Naturals: Carrier:
    type T = nat
    def add(a, b): a + b
pub def shift<X: Carrier>(x: X::T, n: nat) -> X::T: X::add(x, n)

=== opaque-helper | refuse SP12 6 | a helper that the definition instantiates with the fresh type is typed at it (SP12)
module t
interface Carrier:
    type T
module Naturals: Carrier:
    type T = nat
def same<A>(a: A, b: A) -> bool: a == b
pub def both<X: Carrier>(x: X::T) -> bool: same(x, x)

=== opaque-equated | accept | a `where` that equates the member makes it that type (SP12)
module t
interface Carrier:
    type T
module Naturals: Carrier:
    type T = nat
pub def is_zero<X: Carrier>(x: X::T) -> bool where (X::T == nat): x == 0

=== opaque-equated-itself | refuse SP12 6 | an equation of a type member with itself asks for no carrier (SP12)
module t
interface Carrier:
    type T
module Naturals: Carrier:
    type T = nat
pub def same<X: Carrier>(x: X::T) -> bool where (X::T == X::T): x == x

=== opaque-equated-members | refuse SP12 6 | an equation between two type members opens neither: they stay distinct fresh types (SP12)
module t
interface Carrier:
    type T
module Naturals: Carrier:
    type T = nat
pub def cross<X: Carrier, Y: Carrier>(x: X::T) -> Y::T where (X::T == Y::T): x

=== opaque-equated-members-kept | accept | an equation between two type members is a requirement on the instance (SP12, SP4)
module t
interface Carrier:
    type T
module Naturals: Carrier:
    type T = nat
module Flags: Carrier:
    type T = bool
pub def pass<X: Carrier, Y: Carrier>(x: X::T) -> X::T where (X::T == Y::T): x
def twice(x: nat) -> nat: pass<Naturals, Naturals>(x)

=== opaque-equated-inside | refuse SP12 8 | a type in which a fresh type occurs opens nothing (SP12)
module t
interface Carrier:
    type T
module Naturals: Carrier:
    type T = nat
module Pairs: Carrier:
    type T = (nat, nat)
pub def same<X: Carrier, Y: Carrier>(x: X::T) -> bool where (X::T == (Y::T, nat)): x == x
def checked(x: (nat, nat)) -> bool: same<Pairs, Naturals>(x)

=== opaque-equated-alias | refuse SP12 8 | a name that stands for a fresh type is one in an equation (SP12)
module t
interface Carrier:
    type T
module Naturals: Carrier:
    type T = nat
module Over<Y: Carrier>:
    type A = Y::T
    pub def same<X: Carrier>(x: X::T) -> bool where (X::T == A): x == x
def checked(x: nat) -> bool: Over<Naturals>::same<Naturals>(x)

=== opaque-equated-chain | accept | a member that one equation opens is no fresh type in another (SP12)
module t
interface Carrier:
    type T
module Naturals: Carrier:
    type T = nat
pub def is_zero<X: Carrier, Y: Carrier>(y: Y::T) -> bool where (Y::T == X::T, X::T == nat): y == 0

=== opaque-equated-specification | accept | an equation may read a specification-only parameter of the instance (SP12, SP11)
module t
interface Carrier:
    type T
module Lists: Carrier:
    type T = [nat; 2]
spec def zeros<X: Carrier, spec e: nat>(x: X::T) -> bool where (e <= 3, X::T == [nat; 2]): x == [0; 2]
spec def checked() -> bool: zeros<Lists, spec e = 2>([0, 0])

=== opaque-equated-argument | accept | the opaque typing of an instance made in a generic caller reads its arguments at the instance, so the callee's equation opens there; at the caller's fresh type the body types by the type alone (SP12)
module t
interface Carrier:
    type T
module Naturals: Carrier:
    type T = nat
def convert<X: Carrier, A>(x: X::T) -> A where (X::T == A): x
pub def same<Y: Carrier>(y: Y::T) -> Y::T: convert<Y, Y::T>(y)

=== opaque-helper-over-a-type | refuse SP12 8 | a helper generic over a type has no operator of the interface at a caller's fresh type: the opaque typing of that instance is the one at `nat`, where `+` is the addition of `nat` (SP12)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
module Weird: Carrier:
    type T = nat
    def add(a, b): a * b + 1
def dbl<A>(a: A) -> A: a + a
pub def f<X: Carrier>(x: X::T) -> X::T: dbl(x)
def use_it(x: nat) -> nat: f<Weird>(x)

=== opaque-helper-of-the-section | refuse SP12 9 | the same for a helper of the section of its caller, which shares the module parameter (SP12)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
module Weird: Carrier:
    type T = nat
    def add(a, b): a * b + 1
section<X: Carrier>:
    def dbl<A>(a: A) -> A: a + a
    pub def f(x: X::T) -> X::T: dbl(x)
def use_it(x: nat) -> nat: f<Weird>(x)

=== opaque-helper-with-the-member | accept | a helper that writes the type as the member of its module parameter has the operator of the interface (SP12)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
module Weird: Carrier:
    type T = nat
    def add(a, b): a * b + 1
section<X: Carrier>:
    def dbl(a: X::T) -> X::T: a + a
    pub def f(x: X::T) -> X::T: dbl(x)
def use_it(x: nat) -> nat: f<Weird>(x)

=== opaque-equated-application | accept | an equation on an application of a type member opens that application (SP12)
module t
interface Shaped:
    type T<a: nat>
module Plain: Shaped:
    type T<a: nat> = [nat; a]
pub def is_zero<X: Shaped>(x: X::T<1>) -> bool where (X::T<1> == [nat; 1]): x == [0]

=== opaque-equated-other-application | refuse SP12 6 | an equation on one application of a type member leaves the others fresh (SP12)
module t
interface Shaped:
    type T<a: nat>
module Plain: Shaped:
    type T<a: nat> = [nat; a]
pub def same<X: Shaped>(x: X::T<2>) -> bool where (X::T<1> == [nat; 1]): x == x

=== opaque-named-arguments | accept | a named list in another order is the same application of a type member (SP12, SP5)
module t
interface Shaped:
    type T<a: nat, b: nat>
module Plain: Shaped:
    type T<a: nat, b: nat> = [nat; a + b]
pub def swapped<X: Shaped>(x: X::T<a = 1, b = 2>) -> X::T<b = 2, a = 1>: x

=== opaque-named-inference | accept | inference matches the arguments of a fresh type by parameter (SP12, SP5, SP6)
module t
interface Shaped:
    type T<a: nat, b: nat>
module Plain: Shaped:
    type T<a: nat, b: nat> = ([nat; a], [bool; b])
def first<X: Shaped, a: nat, b: nat>(x: X::T<b = b, a = a>) -> [nat; a]: [0; a]
pub def swapped<X: Shaped>(x: X::T<a = 1, b = 2>) -> [nat; 1]: first<X>(x)

=== opaque-module-member | accept | a type member of a module member is used through the interface of the module member (SP12, NL6)
module t
interface Carrier:
    type T
    def unit() -> T
    def equal(a: T, b: T) -> bool
    def add(a: T, b: T) -> T
interface Holder:
    module Sub: Carrier
    type U
    def lift(x: Sub::T) -> U
module Naturals: Carrier:
    type T = nat
    def unit(): 0
    def equal(a, b): a == b
    def add(a, b): a + b
module Held: Holder:
    module Sub = Naturals
    type U = nat
    def lift(x): x
def twice<C: Carrier>(x: C::T) -> C::T: C::add(x, x)
pub def is_unit<X: Holder>(x: X::Sub::T) -> bool: x + x == X::Sub::unit()
pub def lifted<X: Holder>(x: X::Sub::T) -> X::U: X::lift(twice<X::Sub>(x))
def checked(x: nat) -> bool: is_unit<Held>(x)
// uses nat.add

=== opaque-module-member-literal | refuse TY6 8 | a type member of a module member has no literals (SP12, TY6)
module t
interface Carrier:
    type T
interface Holder:
    module Sub: Carrier
module Naturals: Carrier:
    type T = nat
pub def is_zero<X: Holder>(x: X::Sub::T) -> bool: x == 0
module Held: Holder:
    module Sub = Naturals

=== opaque-module-member-equal | refuse SP12 8 | `==` on a type member of a module member whose interface declares no `equal` (SP12)
module t
interface Carrier:
    type T
interface Holder:
    module Sub: Carrier
module Naturals: Carrier:
    type T = nat
pub def same<X: Holder>(x: X::Sub::T) -> bool: x == x
module Held: Holder:
    module Sub = Naturals

=== opaque-module-member-carrier | refuse SP12 9 | a type member of a module member is not the parameter's own type member (SP12)
module t
interface Carrier:
    type T
interface Holder:
    module Sub: Carrier
    type U
module Naturals: Carrier:
    type T = nat
pub def crossed<X: Holder>(x: X::Sub::T) -> X::U: x
module Held: Holder:
    module Sub = Naturals
    type U = nat

=== opaque-module-member-equated | accept | a `where` opens a type member of a module member as it opens the parameter's (SP12)
module t
interface Carrier:
    type T
interface Holder:
    module Sub: Carrier
module Naturals: Carrier:
    type T = nat
pub def is_zero<X: Holder>(x: X::Sub::T) -> bool where (X::Sub::T == nat): x == 0
module Held: Holder:
    module Sub = Naturals

=== opaque-module-member-inside | refuse SP12 9 | an equation with a type member of a module member opens nothing (SP12)
module t
interface Carrier:
    type T
interface Holder:
    module Sub: Carrier
    type U
module Naturals: Carrier:
    type T = nat
pub def same<X: Holder>(x: X::U) -> bool where (X::U == X::Sub::T): x == x
module Held: Holder:
    module Sub = Naturals
    type U = nat

=== opaque-module-members-distinct | refuse SP12 9 | two module members that are one module at the instance have distinct fresh types (SP12)
module t
interface Carrier:
    type T
interface Pair:
    module Left: Carrier
    module Right: Carrier
module Naturals: Carrier:
    type T = nat
pub def crossed<X: Pair>(x: X::Left::T) -> X::Right::T: x
module Both: Pair:
    module Left = Naturals
    module Right = Naturals

=== opaque-module-member-deep | refuse TY6 10 | a type member is fresh at every depth of module members (SP12)
module t
interface Carrier:
    type T
interface Inner:
    module Leaf: Carrier
interface Outer:
    module Deep: Inner
module Naturals: Carrier:
    type T = nat
pub def is_zero<X: Outer>(x: X::Deep::Leaf::T) -> bool: x == 0
module Middle: Inner:
    module Leaf = Naturals
module Whole: Outer:
    module Deep = Middle

=== opaque-module-member-inference | accept | inference reads the arguments of a type member of a module member (SP12, SP6)
module t
interface Shaped:
    type S<a: nat, b: nat>
interface Holder:
    module Shape: Shaped
module Plain: Shaped:
    type S<a: nat, b: nat> = ([nat; a], [bool; b])
module Held: Holder:
    module Shape = Plain
def first<X: Holder, a: nat, b: nat>(x: X::Shape::S<b = b, a = a>) -> [nat; a]: [0; a]
pub def one<X: Holder>(x: X::Shape::S<a = 1, b = 2>) -> [nat; 1]: first<X>(x)

=== opaque-module-member-definition | refuse NL6 15 | a member definition is typed opaquely over a module member of its module's parameter (SP12, NL6)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
interface Holder:
    module Sub: Carrier
module Naturals: Carrier:
    type T = nat
    def add(a, b): a + b
module Held: Holder:
    module Sub = Naturals
interface Doubler<X: Holder>:
    def double(x: X::Sub::T) -> X::Sub::T
module Squared<X: Holder>: Doubler<X>:
    def double(x): x * x
def apply(x: nat) -> nat: Squared<Held>::double(x)

=== opaque-module-member-own-parameter | refuse SP12 11 | a member with a module parameter of its own keeps the fresh types of the two parameters apart (SP12)
module t
interface Carrier:
    type T
interface Holder:
    module Sub: Carrier
module Naturals: Carrier:
    type T = nat
module Held: Holder:
    module Sub = Naturals
module Over<X: Holder>:
    pub def mixed<Y: Holder>(x: X::Sub::T, y: Y::Sub::T) -> Y::Sub::T: x
def apply(x: nat) -> nat: Over<Held>::mixed<Held>(x, x)

=== opaque-module-member-forwarded | accept | a module member that a module takes from its parameter is opaque through both (SP12)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
interface Holder:
    module Sub: Carrier
    def twice(x: Sub::T) -> Sub::T
module Naturals: Carrier:
    type T = nat
    def add(a, b): a + b
def double<X: Holder>(x: X::Sub::T) -> X::Sub::T: x + x
module Held: Holder:
    module Sub = Naturals
    def twice(x): double<Held>(x)
module Again<Y: Holder>: Holder:
    module Sub = Y::Sub
    def twice(x): double<Again>(x)
pub def through<Z: Holder>(x: Z::Sub::T) -> Z::Sub::T: double<Again<Z>>(x)
def apply(x: nat) -> nat: Again<Held>::twice(through<Held>(x))

=== opaque-module-member-forwarded-literal | refuse TY6 10 | a definition applied to a module over the parameter is typed opaquely there (SP12, TY6)
module t
interface Carrier:
    type T
interface Holder:
    module Sub: Carrier
module Naturals: Carrier:
    type T = nat
module Held: Holder:
    module Sub = Naturals
def is_zero<X: Holder>(x: X::Sub::T) -> bool: x == 0
module Again<Y: Holder>: Holder:
    module Sub = Y::Sub
pub def crossed<Z: Holder>(x: Z::Sub::T) -> bool: is_zero<Again<Z>>(x)

=== opaque-module-member-receiver | refuse TY6 9 | a module's own member applies a generic definition to the module (SP12, TY6)
module t
interface Carrier:
    type T
interface Holder:
    module Sub: Carrier
    def small(x: Sub::T) -> bool
module Naturals: Carrier:
    type T = nat
def is_zero<X: Holder>(x: X::Sub::T) -> bool: x == 0
module Held: Holder:
    module Sub = Naturals
    def small(x): is_zero<Held>(x)

=== opaque-module-member-relation | refuse TY6 10 | a relation over a type member of a module member is typed opaquely (SP12, TY6)
module t
interface Carrier:
    type T
    def equal(a: T, b: T) -> bool
interface Holder:
    module Sub: Carrier
module Naturals: Carrier:
    type T = nat
    def equal(a, b): a == b
pub relation Zero<X: Holder>(x: X::Sub::T; y: X::Sub::T): x == 0
module Held: Holder:
    module Sub = Naturals

=== opaque-module-member-protocol | refuse NL6 15 | a protocol body over a type member of a module member is typed opaquely (SP12, NL6)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
    def equal(a: T, b: T) -> bool
interface Holder:
    module Sub: Carrier
module Naturals: Carrier:
    type T = nat
    def add(a, b): a + b
    def equal(a, b): a == b
module Held: Holder:
    module Sub = Naturals
pub protocol Product<X: Holder> roles(P, V)(x: X::Sub::T @(P, V)):
    total <- send x * x to V

=== opaque-module-member-contract | accept | the body and the contract of a protocol read a type member of a module member through its interface (SP12)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
    def equal(a: T, b: T) -> bool
interface Holder:
    module Sub: Carrier
module Naturals: Carrier:
    type T = nat
    def add(a, b): a + b
    def equal(a, b): a == b
module Held: Holder:
    module Sub = Naturals
pub relation Total<X: Holder>(total: X::Sub::T, x: X::Sub::T; y: X::Sub::T): total == x + y
pub protocol Sum<X: Holder> roles(P, V)(total: X::Sub::T @(P, V), x: X::Sub::T @(P, V), y: X::Sub::T @P):
    sent <- send y to V
    guard @V total == x + sent
spec for Sum:
    proves Total<X>(total, x; y)
pub protocol Use roles(P, V)(t: nat @(P, V), x: nat @(P, V), y: nat @P):
    Sum<Held>(t, x, y)

=== opaque-module-member-path-left | accept | an operator on a type member of a module member is the member of that module at the instance (SP12, NL6)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
interface Inner:
    module Leaf: Carrier
interface Outer:
    module Left: Carrier
    module Right: Carrier
    module Deep: Inner
module Sums: Carrier:
    type T = nat
    def add(a, b): a + b
module Products: Carrier:
    type T = nat
    def add(a, b): a * b
module Powers: Carrier:
    type T = nat
    def add(a, b): a ^ b
module Middle: Inner:
    module Leaf = Powers
module Held: Outer:
    module Left = Sums
    module Right = Products
    module Deep = Middle
pub def twice<X: Outer>(x: X::Left::T) -> X::Left::T: x + x
// uses nat.add
// not uses nat.mul
// not uses nat.pow

=== opaque-module-member-path-right | accept | an operator on a type member of another module member is that module's member (SP12, NL6)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
interface Inner:
    module Leaf: Carrier
interface Outer:
    module Left: Carrier
    module Right: Carrier
    module Deep: Inner
module Sums: Carrier:
    type T = nat
    def add(a, b): a + b
module Products: Carrier:
    type T = nat
    def add(a, b): a * b
module Powers: Carrier:
    type T = nat
    def add(a, b): a ^ b
module Middle: Inner:
    module Leaf = Powers
module Held: Outer:
    module Left = Sums
    module Right = Products
    module Deep = Middle
pub def twice<X: Outer>(x: X::Right::T) -> X::Right::T: x + x
// uses nat.mul
// not uses nat.add
// not uses nat.pow

=== opaque-module-member-path-deep | accept | an operator on a type member two module members down is the member of the module there (SP12, NL6)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
interface Inner:
    module Leaf: Carrier
interface Outer:
    module Left: Carrier
    module Right: Carrier
    module Deep: Inner
module Sums: Carrier:
    type T = nat
    def add(a, b): a + b
module Products: Carrier:
    type T = nat
    def add(a, b): a * b
module Powers: Carrier:
    type T = nat
    def add(a, b): a ^ b
module Middle: Inner:
    module Leaf = Powers
module Held: Outer:
    module Left = Sums
    module Right = Products
    module Deep = Middle
pub def twice<X: Outer>(x: X::Deep::Leaf::T) -> X::Deep::Leaf::T: x + x
// uses nat.pow
// not uses nat.add
// not uses nat.mul

=== opaque-module-member-path-protocol | accept | a protocol body applies the member of the module at the path (SP12, NL6)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
interface Inner:
    module Leaf: Carrier
interface Outer:
    module Left: Carrier
    module Right: Carrier
    module Deep: Inner
module Sums: Carrier:
    type T = nat
    def add(a, b): a + b
module Products: Carrier:
    type T = nat
    def add(a, b): a * b
module Powers: Carrier:
    type T = nat
    def add(a, b): a ^ b
module Middle: Inner:
    module Leaf = Powers
module Held: Outer:
    module Left = Sums
    module Right = Products
    module Deep = Middle
pub protocol Send<X: Outer> roles(P, V)(x: X::Right::T @(P, V)):
    total <- send x + x to V
pub protocol Use roles(P, V)(x: nat @(P, V)):
    Send<Held>(x)
// uses nat.mul
// not uses nat.add
// not uses nat.pow

=== opaque-sort | accept | a type member with a sort as its bound has the operations of the sort (SP12)
module t
type G = primitive(\"bls12-381.g1\")
interface Holder:
    type T: Group
module Points: Holder:
    type T = G
pub def doubled<X: Holder>(x: X::T) -> bool: x + x == x

=== opaque-applications | accept | two applications of one fresh type member are matched argument by argument (SP12, SP6)
module t
interface Round:
    type State<v: nat>
    def message<v: nat>(s: State<v + 1>) -> nat
    def bind<v: nat>(s: State<v + 1>, r: nat) -> State<v>
module Pairs: Round:
    type State<v: nat> = [nat; 2^v]
    def message(s): s[0]
    def bind(s, r): s[0..2^v]
pub def two<R: Round>(s: R::State<2>) -> nat: R::message(R::bind(s, 1))

=== opaque-member-definition | refuse NL6 11 | a member definition generic over a module parameter of its module is typed opaquely (SP12)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
module Naturals: Carrier:
    type T = nat
    def add(a, b): a + b
interface Doubler<C: Carrier>:
    def double(x: C::T) -> C::T
module Squared<C: Carrier>: Doubler<C>:
    def double(x): x * x
def apply(x: nat) -> nat: Squared<Naturals>::double(x)

=== sort-head-member-own-name | refuse TY6 10 | a module member with the name of its interface is typed opaquely through that interface (NL3, SP12)
module t
interface Units:
    type Unit
interface Suite:
    module Units: Units
module Bytes: Units:
    type Unit = nat
module S1: Suite:
    module Units = Bytes
pub def leak<S: Suite>(u: S::Units::Unit) -> bool: u == 0
// says `0` does not check against `S::Units::Unit`

=== sort-head-member-own-name-formed | refuse SP8 11 | the definition of a module member with the name of its interface implements that interface (NL3, SP8)
module t
interface Units:
    type Unit
interface Other:
    type Thing
interface Suite:
    module Units: Units
module NotUnits: Other:
    type Thing = nat
module S1: Suite:
    module Units = NotUnits
def one() -> nat: 1
// says `S1::Units` is `NotUnits`, which does not implement `Units`

=== sort-head-member-own-name-used | accept | a module member with the name of its interface is defined and used (NL3)
module t
interface Units:
    type Unit
interface Suite:
    module Units: Units
module Bytes: Units:
    type Unit = nat
module S1: Suite:
    module Units = Bytes
pub def keep<S: Suite>(u: S::Units::Unit) -> S::Units::Unit: u
def one() -> nat: keep<S1>(1)

=== sort-head-parameter-own-name | accept | a static parameter with the name of its interface is a module that implements it (NL3, SP3)
module t
interface Units:
    type Unit
module Bytes: Units:
    type Unit = nat
pub def keep<Units: Units>(u: Units::Unit) -> Units::Unit: u
def one() -> nat: keep<Bytes>(1)

=== sort-head-interface-own-member | accept | a module implements an interface that declares a member of the interface's name (NL3)
module t
interface Commitment:
    type Commitment
    def zero() -> Commitment
module Plain: Commitment:
    type Commitment = nat
    def zero(): 0
pub def start<C: Commitment>() -> C::Commitment: C::zero()
def one() -> nat: start<Plain>()

=== sort-head-member-definition | accept | a definition of a member does not hide an interface in a bound written beside it (NL3)
module t
interface Units:
    type Unit
interface Suite:
    module Units: Units
    type Wrapped<U: Units>
module Bytes: Units:
    type Unit = nat
module S1: Suite:
    module Units = Bytes
    type Wrapped<U: Units> = U::Unit
def one(x: S1::Wrapped<Bytes>) -> nat: x

=== sort-head-other-declaration | accept | a type of a nested module does not hide an interface in a bound (NL3)
module t
interface T:
    type X
module Impl: T:
    type X = nat
module M:
    type T = bool
    pub def keep<A: T>(x: A::X) -> A::X: x
def one() -> nat: M::keep<Impl>(1)

=== sort-head-through-module | accept | a sort is reached through a module (NL3)
module t
module M:
    pub interface I:
        type X
module Impl: M::I:
    type X = nat
pub def keep<A: M::I>(x: A::X) -> A::X: x
def one() -> nat: keep<Impl>(1)

=== where-bound-parameter | accept | a bound that a `where` writes on a module parameter gives its members and operators (SP12)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
interface Extra where (Self: Carrier):
    type U
    def mul(a: Self::T, b: Self::T) -> Self::T
module Naturals: Carrier + Extra:
    type T = nat
    type U = nat
    def add(a, b): a + b
    def mul(a, b): a * b
pub def called<C: Carrier>(x: C::T) -> C::T where (C: Extra): C::mul(x, x)
pub def starred<C: Carrier>(x: C::T) -> C::T where (C: Extra): x * x + x
def use_it(x: nat) -> nat: called<Naturals>(x) + starred<Naturals>(x)

=== where-bound-parameter-literal | refuse TY6 13 | a type member of an interface that a `where` gives is a fresh type (SP12, TY6)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
interface Extra where (Self: Carrier):
    type U
    def mul(a: Self::T, b: Self::T) -> Self::T
module Naturals: Carrier + Extra:
    type T = nat
    type U = nat
    def add(a, b): a + b
    def mul(a, b): a * b
pub def top<C: Carrier>(u: C::U) -> bool where (C: Extra): u == 0
def use_it(x: nat) -> bool: top<Naturals>(x)

=== where-bound-module-member | accept | a bound that a `where` writes on a module member gives its members and operators (SP12)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
interface Extra where (Self: Carrier):
    type U
    def mul(a: Self::T, b: Self::T) -> Self::T
module Naturals: Carrier + Extra:
    type T = nat
    type U = nat
    def add(a, b): a + b
    def mul(a, b): a * b
interface Holder:
    module Sub: Carrier
module Held: Holder:
    module Sub = Naturals
pub def starred<X: Holder>(x: X::Sub::T) -> X::Sub::T where (X::Sub: Extra): x * x
pub def called<X: Holder>(x: X::Sub::T) -> X::Sub::T where (X::Sub: Extra): X::Sub::mul(x, x)
def use_it(x: nat) -> nat: starred<Held>(x) + called<Held>(x)

=== where-bound-module-member-literal | refuse TY6 17 | a type member that a `where` gives a module member is a fresh type (SP12, TY6)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
interface Extra where (Self: Carrier):
    type U
    def mul(a: Self::T, b: Self::T) -> Self::T
module Naturals: Carrier + Extra:
    type T = nat
    type U = nat
    def add(a, b): a + b
    def mul(a, b): a * b
interface Holder:
    module Sub: Carrier
module Held: Holder:
    module Sub = Naturals
pub def nested<X: Holder>(u: X::Sub::U) -> bool where (X::Sub: Extra): u == 0
def use_it(x: nat) -> bool: nested<Held>(x)

=== where-bound-type-sort | accept | a sort that a `where` writes on a type member gives its operators (SP12)
module t
use zkc::fields::{Fr}
interface Carrier:
    type T
module Scalars: Carrier:
    type T = Fr
pub def f<C: Carrier>(x: C::T) -> C::T where (C::T: Field): x * x
def use_it(x: Fr) -> Fr: f<Scalars>(x)

=== where-bound-type-sort-absent | refuse NL6 7 | without the `where`, the type member has no operator (SP12, NL6)
module t
use zkc::fields::{Fr}
interface Carrier:
    type T
module Scalars: Carrier:
    type T = Fr
pub def f<C: Carrier>(x: C::T) -> C::T: x * x
def use_it(x: Fr) -> Fr: f<Scalars>(x)

=== where-bound-interface-type | accept | the `where` of an interface gives a type member its sort (SP12)
module t
use zkc::fields::{Fr}
interface Carrier where (T: Field):
    type T
module Scalars: Carrier:
    type T = Fr
pub def f<C: Carrier>(x: C::T) -> C::T: x * x
def use_it(x: Fr) -> Fr: f<Scalars>(x)

=== where-bound-interface-module | accept | the `where` of an interface gives a module member an interface (SP12)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
interface Extra where (Self: Carrier):
    type U
    def mul(a: Self::T, b: Self::T) -> Self::T
module Naturals: Carrier + Extra:
    type T = nat
    type U = nat
    def add(a, b): a + b
    def mul(a, b): a * b
interface Holder where (Sub: Extra):
    module Sub: Carrier
module Held: Holder:
    module Sub = Naturals
pub def starred<X: Holder>(x: X::Sub::T) -> X::Sub::T: x * x
def use_it(x: nat) -> nat: starred<Held>(x)

=== where-bound-section | accept | the `where` of a section is in scope of its definitions (SP12)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
interface Extra where (Self: Carrier):
    type U
    def mul(a: Self::T, b: Self::T) -> Self::T
module Naturals: Carrier + Extra:
    type T = nat
    type U = nat
    def add(a, b): a + b
    def mul(a, b): a * b
section<C: Carrier> where (C: Extra):
    pub def called(x: C::T) -> C::T: C::mul(x, x)
    pub def starred(x: C::T) -> C::T: x * x
def use_it(x: nat) -> nat: called<Naturals>(x) + starred<Naturals>(x)

=== where-bound-relation | accept | a relation reads a bound of its `where` in the opaque typing (SP12)
module t
interface Carrier:
    type T
    def equal(a: T, b: T) -> bool
interface Extra where (Self: Carrier):
    def mul(a: Self::T, b: Self::T) -> Self::T
module Naturals: Carrier + Extra:
    type T = nat
    def equal(a, b): a == b
    def mul(a, b): a * b
pub relation Square<C: Carrier>(x: C::T; y: C::T) where (C: Extra): y == x * x

=== where-bound-protocol | accept | a protocol body reads a bound of its `where` in the opaque typing (SP12)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
interface Extra where (Self: Carrier):
    type U
    def mul(a: Self::T, b: Self::T) -> Self::T
module Naturals: Carrier + Extra:
    type T = nat
    type U = nat
    def add(a, b): a + b
    def mul(a, b): a * b
pub protocol Product<C: Carrier> roles(P, V)(x: C::T @(P, V)) where (C: Extra):
    total <- send x * x to V

=== where-bound-member-definition | accept | a member definition reads a bound of its module's `where` in the opaque typing (SP12)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
interface Extra where (Self: Carrier):
    type U
    def mul(a: Self::T, b: Self::T) -> Self::T
module Naturals: Carrier + Extra:
    type T = nat
    type U = nat
    def add(a, b): a + b
    def mul(a, b): a * b
interface Doubler<C: Carrier>:
    def double(x: C::T) -> C::T
module Squared<C: Carrier>: Doubler<C> where (C: Extra):
    def double(x): x * x
def apply(x: nat) -> nat: Squared<Naturals>::double(x)

=== where-bound-application | accept | a bound on an application of a type member is read for that application (SP12)
module t
use zkc::fields::{Fr}
interface Carrier:
    type T<n: nat>
module Scalars: Carrier:
    type T<n: nat> = Fr
pub def f<C: Carrier>(x: C::T<1>) -> C::T<1> where (C::T<1>: Field): x * x
def use_it(x: Fr) -> Fr: f<Scalars>(x)

=== where-bound-application-other | refuse NL6 7 | a bound on one application of a type member gives another application nothing (SP12)
module t
use zkc::fields::{Fr}
interface Carrier:
    type T<n: nat>
module Scalars: Carrier:
    type T<n: nat> = Fr
pub def g<C: Carrier>(x: C::T<2>) -> C::T<2> where (C::T<1>: Field): x * x
def use_it(x: Fr) -> Fr: g<Scalars>(x)

=== where-bound-apart | refuse NL6 14 | two definitions with different bounds on one parameter do not share what a `where` gives (SP12)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
interface Extra where (Self: Carrier):
    type U
    def mul(a: Self::T, b: Self::T) -> Self::T
module Naturals: Carrier + Extra:
    type T = nat
    type U = nat
    def add(a, b): a + b
    def mul(a, b): a * b
pub def with_bound<C: Carrier>(x: C::T) -> C::T where (C: Extra): x * x
pub def without<C: Carrier>(x: C::T) -> C::T: x * x
def use_it(x: nat) -> nat: with_bound<Naturals>(x) + without<Naturals>(x)

=== where-bound-specification-item | accept | a specification item reads a bound that a specification conjunct writes (SP11, SP12)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
interface Sized<n: nat> where (Self: Carrier):
    spec def mul(a: Self::T, b: Self::T) -> Self::T
module Naturals: Carrier + Sized<1>:
    type T = nat
    def add(a, b): a + b
    spec def mul(a, b): a * b
pub spec def called<C: Carrier, spec e: nat>(x: C::T) -> C::T where (C: Sized<e>): C::mul(x, x)
pub spec def starred<C: Carrier, spec e: nat>(x: C::T) -> C::T where (C: Sized<e>): x * x
pub spec def use_it(x: nat) -> nat: called<Naturals, spec e = 1>(x) + starred<Naturals, spec e = 1>(x)

=== where-bound-specification-deployed | refuse SP12 11:74 | a deployed item reads no bound that a specification conjunct writes (SP11, SP12)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
interface Sized<n: nat> where (Self: Carrier):
    def mul(a: Self::T, b: Self::T) -> Self::T
module Naturals: Carrier + Sized<1>:
    type T = nat
    def add(a, b): a + b
    def mul(a, b): a * b
pub def f<C: Carrier, spec e: nat>(x: C::T) -> C::T where (C: Sized<e>): C::mul(x, x)
def use_it(x: nat) -> nat: f<Naturals, spec e = 1>(x)
// says declares `mul` for specification items only

=== where-bound-specification-operator | refuse NL6 11 | an operator in a deployed item is no member that a specification conjunct gives (SP11, SP12)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
interface Sized<n: nat> where (Self: Carrier):
    def mul(a: Self::T, b: Self::T) -> Self::T
module Naturals: Carrier + Sized<1>:
    type T = nat
    def add(a, b): a + b
    def mul(a, b): a * b
pub def g<C: Carrier, spec e: nat>(x: C::T) -> C::T where (C: Sized<e>): x * x
def use_it(x: nat) -> nat: g<Naturals, spec e = 1>(x)

=== where-bound-specification-unmet | refuse SP4 11 | a specification conjunct is checked at the values an application gives (SP4, SP11)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
interface Sized<n: nat> where (Self: Carrier):
    spec def mul(a: Self::T, b: Self::T) -> Self::T
module Naturals: Carrier + Sized<1>:
    type T = nat
    def add(a, b): a + b
    spec def mul(a, b): a * b
pub spec def called<C: Carrier, spec e: nat>(x: C::T) -> C::T where (C: Sized<e>): C::mul(x, x)
pub spec def use_it(x: nat) -> nat: called<Naturals, spec e = 2>(x)

=== opaque-dot-call-undeclared | refuse NL6 8:41 | a dot call on a fresh type whose interface declares no such member is refused where it stands (NL5, SP12)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
module Naturals: Carrier:
    type T = nat
    def add(a, b): a + b
pub def f<C: Carrier>(x: C::T) -> C::T: x.missing()
def use_it(x: nat) -> nat: f<Naturals>(x)
// says a dot call on its type member

=== opaque-equated-application-at-itself | accept | an equation on an application at the parameter itself opens that application (SP12)
module t
interface Mapped:
    type F<M: Mapped>
module Plain: Mapped:
    type F<M: Mapped> = nat
pub def f<X: Mapped>(x: X::F<X>) -> X::F<X> where (X::F<X> == nat): x
def use_it(x: nat) -> nat: f<Plain>(x)

=== opaque-equated-application-at-parameters | accept | two equations on applications at each other's parameter open both (SP12)
module t
interface Mapped:
    type F<M: Mapped>
module Plain: Mapped:
    type F<M: Mapped> = nat
pub def f<X: Mapped, Y: Mapped>(x: X::F<Y>) -> bool where (X::F<Y> == nat, Y::F<X> == nat): x == 0
def use_it(x: nat) -> bool: f<Plain, Plain>(x)

=== opaque-equated-application-at-fresh | accept | an equation on an application at a fresh type of another parameter opens that application (SP12)
module t
interface Carrier:
    type T
interface Shaped:
    type G<A>
module Naturals: Carrier:
    type T = nat
module Plain: Shaped:
    type G<A> = nat
pub def f<X: Shaped, Y: Carrier>(x: X::G<Y::T>) -> bool where (X::G<Y::T> == nat): x == 0
def use_it(x: nat) -> bool: f<Plain, Naturals>(x)

=== opaque-equated-application-own-fresh | accept | an equation on an application at a fresh type of the same parameter opens that application (SP12)
module t
interface Shaped:
    type U
    type S<A>
module Plain: Shaped:
    type U = bool
    type S<A> = nat
pub def f<X: Shaped>(x: X::S<X::U>) -> X::S<X::U> where (X::S<X::U> == nat): x
def use_it(x: nat) -> nat: f<Plain>(x)

=== opaque-interface-as-written | accept | an interface application of a stand-in has its static arguments as the bound writes them (SP12)
module t
interface Tag:
    def id() -> nat
interface HasElem:
    type Elem
interface Consumer<T>:
    def get() -> T
module MyM: Tag + HasElem + Consumer<bool>:
    def id(): 1
    type Elem = bool
    def get(): true
struct Wrap<M: Tag>:
    pub v: nat
def extract<T, N: Tag + Consumer<T>>(w: Wrap<N>) -> T: N::get()
def legit<M: Tag + HasElem + Consumer<M::Elem>>(w: Wrap<M>) -> M::Elem: extract<M::Elem, M>(w)
pub def caller(w: Wrap<MyM>) -> bool: legit(w)

=== opaque-interface-of-the-instance | refuse SP3 14 | a stand-in does not have an interface application at what the instance has for a static argument (SP12)
module t
interface Tag:
    def id() -> nat
interface HasElem:
    type Elem
interface Consumer<T>:
    def get() -> T
module MyM: Tag + HasElem + Consumer<bool>:
    def id(): 1
    type Elem = bool
    def get(): true
struct Wrap<M: Tag>:
    pub v: nat
def extract<T, N: Tag + Consumer<T>>(w: Wrap<N>) -> T: N::get()
def legit<M: Tag + HasElem + Consumer<M::Elem>>(w: Wrap<M>) -> bool: extract<bool, M>(w)
pub def caller(w: Wrap<MyM>) -> bool: legit(w)
// says is known through `Tag + HasElem + Consumer<M::Elem>` only in the opaque typing

=== opaque-member-at-what-is-written | refuse SP12 15 | a member of a stand-in has the type that the written static arguments give, and not that of the instance (SP12)
module t
interface Tag:
    def id() -> nat
interface HasElem:
    type Elem
interface Consumer<T>:
    def get() -> T
module MyM: Tag + HasElem + Consumer<bool>:
    def id(): 1
    type Elem = bool
    def get(): true
struct Wrap<M: Tag>:
    pub v: nat
def extract<T, N: Tag + Consumer<T>>(w: Wrap<N>) -> T: N::get()
def legit<M: Tag + HasElem + Consumer<M::Elem>>(w: Wrap<M>) -> bool: M::get()
pub def caller(w: Wrap<MyM>) -> bool: legit(w)
// says its values come from the members of `HasElem`

=== opaque-second-application | wait | a second application of an interface that has a member, at static arguments that the reading does not find to be those of the first, makes the definition wait (SP12, SP8)
module t
interface HasAB:
    type A
    type B
interface Consumer<T>:
    def get() -> T
module M: HasAB + Consumer<bool>:
    type A = bool
    type B = bool
    def get(): true
def pick<X: HasAB + Consumer<X::A>>(u: nat) -> X::B where (X: Consumer<X::B>): X::get()
def use_it(u: nat) -> bool: pick<M>(u)
// waits a second application of an interface that has a member

=== opaque-second-application-equation | accept | a second application of an interface that has a member, at a type, gives the type member that the first names (SP12, SP8)
module t
interface HasA:
    type A
interface Consumer<T>:
    def get() -> T
module M: HasA + Consumer<bool>:
    type A = bool
    def get(): true
def pick<X: HasA + Consumer<X::A>>(u: nat) -> bool where (X: Consumer<bool>): X::get()
def use_it(u: nat) -> bool: pick<M>(u)

=== opaque-interface-requires-interface | accept | a bound in scope on a module member gives it the interfaces that the `where` of the interface requires (SP12)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
interface Extra where (Self: Carrier):
    def mul(a: Self::T, b: Self::T) -> Self::T
module Naturals: Carrier + Extra:
    type T = nat
    def add(a, b): a + b
    def mul(a, b): a * b
interface Holder:
    module Extra: Carrier
module Held: Holder:
    module Extra = Naturals
pub def f<X: Holder>(x: X::Extra::T) -> X::Extra::T where (X::Extra: Extra): x * x
def use_it(x: nat) -> nat: f<Held>(x)

=== opaque-interfaces-through-each-other | accept | interfaces whose `where`s ask for each other at an application of a type member end: a second application gives an equation (SP12, SP8)
module t
interface HasF:
    type F<B>
interface I<A> where (Self: HasF, Self: J<F<A>>):
    type P
interface J<A> where (Self: HasF, Self: I<F<A>>):
    type Q
module N: HasF + I<nat> + J<nat>:
    type F<B> = nat
    type P = nat
    type Q = nat
def keep<X: I<nat>>(n: nat) -> nat: n
def run(n: nat) -> nat: keep<N>(n)

=== opaque-bounds-through-each-other | accept | two module parameters whose bounds name a type member of each other are typed (SP12)
module t
interface HasT:
    type T
interface HasU:
    type U
interface Consumer<A>:
    def take(a: A) -> nat
interface Producer<A>:
    def make() -> A
module Left: HasU + Consumer<bool>:
    type U = nat
    def take(a): 1
module Right: HasT + Producer<nat>:
    type T = bool
    def make(): 2
pub def f<X: Consumer<Y::T> + HasU, Y: Producer<X::U> + HasT>(t: Y::T) -> X::U:
    n: nat = X::take(t)
    return Y::make()
def use_it(t: bool) -> nat: f<Left, Right>(t)

=== opaque-member-own-where | refuse SP4 6 | what a member's own `where` requires is met in the opaque typing by what that typing knows (SP12)
module t
interface Extra:
    def unit() -> nat
interface Carrier:
    type T
    def twice(a: T) -> T where (Self: Extra)
module Naturals: Carrier + Extra:
    type T = nat
    def twice(a): a + a
    def unit(): 1
pub def f<X: Carrier>(x: X::T) -> X::T: X::twice(x)
def use_it(x: nat) -> nat: f<Naturals>(x)
// says is known through `Carrier` only in the opaque typing

=== opaque-required-equation-of-members | refuse SP4 8 | a definition that requires two type members to be one type is not applied where they are two fresh types (SP12)
module t
interface Carrier:
    type T
module Naturals: Carrier:
    type T = nat
module Also: Carrier:
    type T = nat
def same<X: Carrier, Y: Carrier>(x: X::T) -> nat where (X::T == Y::T): 1
pub def h<A: Carrier, B: Carrier>(a: A::T) -> nat where (A::T == B::T): same<A, B>(a)
def use_it(x: nat) -> nat: h<Naturals, Also>(x)
// says two type members of module parameters are distinct in the opaque typing

=== opaque-scope-conjunct-waits | wait | a conjunct in scope that the opaque typing cannot read makes the definition wait (SP12)
module t
use zkc::fields::{Fr}
interface Carrier:
    type T: Field
interface Sized<n: nat>:
    type U
module Scalars: Carrier + Sized<Fr::Order>:
    type T = Fr
    type U = nat
pub def f<C: Carrier>(u: C::U) -> bool where (C: Sized<C::T::Order>): u == 0
def use_it(x: nat) -> bool: f<Scalars>(x)
// waits a member of a sort of a type member of a module parameter

=== opaque-specification-bound-deployed | refuse SP12 9 | a deployed item does not have the member of an interface that only a specification conjunct names (SP12, SP11)
module t
interface Carrier:
    type T
interface Sized<n: nat>:
    type U
module Naturals: Carrier + Sized<1>:
    type T = nat
    type U = nat
pub def f<C: Carrier, spec e: nat>(u: C::U) -> bool where (C: Sized<e>): u == 0
def use_it(x: nat) -> bool: f<Naturals, spec e = 1>(x)
// says declares `U` for specification items only

=== opaque-specification-bound-of-a-section | refuse SP12 10 | the refusal names the specification conjunct of the item where the parameter is its section's (SP12, SP11)
module t
interface Carrier:
    type T
interface Sized<n: nat>:
    type U
module Naturals: Carrier + Sized<1>:
    type T = nat
    type U = nat
section<C: Carrier>:
    pub def f<spec e: nat>(u: C::U) -> bool where (C: Sized<e>): u == 0
def use_it(x: nat) -> bool: f<Naturals, spec e = 1>(x)
// says declares `U` for specification items only

=== opaque-clause-specification-conjunct | wait | clauses that need what a specification conjunct gives wait where the instance has no value for its parameter (SP12, SP11)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
module Lists: Carrier:
    type T = [nat; 1]
    def add(a, b): a
pub relation Zero(x: [nat; 1]; y: [nat; 1]): x == [0]
pub protocol Send<X: Carrier, spec e: nat> roles(P, V)(x: X::T @(P, V), y: X::T @P) where (X::T == [nat; e]):
    total <- send y to V
spec for Send:
    proves Zero(x; y)
pub protocol Use roles(P, V)(x: [nat; 1] @(P, V), y: [nat; 1] @P):
    Send<Lists, spec e = 1>(x, y)
// waits a specification-only parameter

=== opaque-clause-without-the-specification-conjunct | accept | a specification conjunct is no part of the admission of a deployed protocol: clauses that are typed without it are typed as the body reads (SP11, SP12)
module t
interface Carrier:
    type T
module Lists: Carrier:
    type T = [nat; 1]
relation Holds(x: nat): true
protocol Send<X: Carrier, spec e: nat> roles(P, V)(x: nat @(P, V)) where (X::T == [nat; e]):
    guard @V true
spec for Send:
    proves @V Holds(x)
protocol Use roles(P, V)(x: nat @(P, V)):
    Send<Lists, spec e = 1>(x)

=== opaque-clause-observes-beside-a-specification-comparison | refuse SP12 10 | a comparison that is no equation writes nothing about a module parameter, so the clauses are typed without its value, and a clause that observes the carrier is refused (SP11, SP12)
module t
interface Carrier:
    type T
module Lists: Carrier:
    type T = [nat; 1]
pub relation Zero(x: [nat; 1]): x == [0]
pub protocol Send<X: Carrier, spec e: nat> roles(P, V)(x: X::T @(P, V)) where (e <= 8):
    guard @V true
spec for Send:
    proves @V Zero(x)
pub protocol Use roles(P, V)(x: [nat; 1] @(P, V)):
    Send<Lists, spec e = 1>(x)
// says `X::T` is not `[nat; 1]`

=== opaque-clause-beside-a-specification-bound | wait | a contract with a clause that observes the carrier waits where a bound of the `where` names a specification-only parameter that the instance has no value for (SP11, SP12)
module t
interface Carrier:
    type T
interface Sized<n: nat>
module N: Carrier + Sized<1>:
    type T = nat
relation Zero(x: nat): x == 0
protocol Send<X: Carrier, spec e: nat> roles(P, V)(x: X::T @(P, V)) where (X: Sized<e>):
    guard @V true
spec for Send:
    proves @V Zero(x)
protocol Use roles(P, V)(x: nat @(P, V)):
    Send<N, spec e = 1>(x)
// waits a specification-only parameter

=== opaque-clause-beside-a-specification-bound-in-place | wait | the same where the bound is written in place (SP11, SP12)
module t
interface Carrier:
    type T
interface Sized<n: nat>
module N: Carrier + Sized<1>:
    type T = nat
relation Zero(x: nat): x == 0
protocol Send<X: Carrier + Sized<e>, spec e: nat> roles(P, V)(x: X::T @(P, V)):
    guard @V true
spec for Send:
    proves @V Zero(x)
protocol Use roles(P, V)(x: nat @(P, V)):
    Send<N, spec e = 1>(x)
// waits a specification-only parameter

=== opaque-specification-comparison-operand-after | refuse SP12 11 | each operand of a comparison is read by itself: a member that the opaque typing does not have is refused where it is written after a specification-only parameter without a value. The member is one that a conjunct of the interface gives which the opaque typing does not read yet; when it is read, this case is admitted (SP11, SP12)
module t
type Fr = primitive(\"bls12-381.fr\")
interface Sized<k: nat>:
    nat n
interface Carrier where (Self: Sized<T::Order>):
    type T: Field
module Lists: Carrier + Sized<Fr::Order>:
    type T = Fr
    nat n = 8
pub relation Holds(x: nat): true
pub protocol Send<X: Carrier, spec e: nat> roles(P, V)(x: nat @(P, V)) where (e <= X::n):
    guard @V true
spec for Send:
    proves @V Holds(x)
pub protocol Use roles(P, V)(x: nat @(P, V)):
    Send<Lists, spec e = 1>(x)
// says `X` has no member `n` in the opaque typing

=== opaque-specification-comparison-operand-before | refuse SP12 11 | the same where the member is written first, and with the same member that is not read yet (SP11, SP12)
module t
type Fr = primitive(\"bls12-381.fr\")
interface Sized<k: nat>:
    nat n
interface Carrier where (Self: Sized<T::Order>):
    type T: Field
module Lists: Carrier + Sized<Fr::Order>:
    type T = Fr
    nat n = 8
pub relation Holds(x: nat): true
pub protocol Send<X: Carrier, spec e: nat> roles(P, V)(x: nat @(P, V)) where (X::n >= e):
    guard @V true
spec for Send:
    proves @V Holds(x)
pub protocol Use roles(P, V)(x: nat @(P, V)):
    Send<Lists, spec e = 1>(x)
// says `X` has no member `n` in the opaque typing

=== opaque-clause-observes-beside-a-specification-equation-of-naturals | refuse SP12 10 | an equation of naturals writes nothing about a module parameter either, so the clauses are typed without its value (SP11, SP12)
module t
interface Carrier:
    type T
module Lists: Carrier:
    type T = [nat; 1]
pub relation Zero(x: [nat; 1]): x == [0]
pub protocol Send<X: Carrier, spec e: nat> roles(P, V)(x: X::T @(P, V)) where (e == 1):
    guard @V true
spec for Send:
    proves @V Zero(x)
pub protocol Use roles(P, V)(x: [nat; 1] @(P, V)):
    Send<Lists, spec e = 1>(x)
// says `X::T` is not `[nat; 1]`

=== opaque-interface-comparison-on-a-parameter | accept | a comparison of the `where` of an interface that names `Self` is a condition on the module, and no requirement on whoever applies the interface (SP4, SP12)
module t
interface Sized<n: nat> where (N <= n):
    nat N
    def get() -> nat
module M: Sized<4>:
    nat N = 2
    def get(): 1
pub def f<X: Sized<4>>(u: nat) -> nat: X::get()
def use_it(u: nat) -> nat: f<M>(u)

=== opaque-clause-beside-one-that-needs-the-conjunct | wait | a contract with a clause that needs what a specification conjunct gives waits as a whole, also where another clause needs nothing (SP11, SP12)
module t
interface Carrier:
    type T
module Lists: Carrier:
    type T = [nat; 1]
pub relation Zero(x: [nat; 1]): x == [0]
pub relation Holds(n: nat): n == 1
pub protocol Send<X: Carrier, spec e: nat> roles(P, V)(x: X::T @(P, V)) where (X::T == [nat; e]):
    guard @V true
spec for Send:
    proves @V Holds(1)
    proves @V Zero(x)
pub protocol Use roles(P, V)(x: [nat; 1] @(P, V)):
    Send<Lists, spec e = 1>(x)
// waits a specification-only parameter

=== opaque-specification-bound-in-place | refuse SP12 6 | a bound in place that names a specification-only parameter is read as the same bound of a `where` is: by no deployed item (SP11, SP12)
module t
interface Sized<n: nat>:
    def size() -> nat
module Lists: Sized<1>:
    def size(): 1
pub def first<X: Sized<e>, spec e: nat>(u: nat) -> nat: X::size()
def use_it(u: nat) -> nat: first<Lists, spec e = 1>(u)
// says declares `size` for specification items only

=== opaque-specification-equation-item | accept | a specification item reads the equation that a specification conjunct writes (SP12, SP11)
module t
interface Carrier:
    type T
module Lists: Carrier:
    type T = [nat; 2]
spec def zeros<X: Carrier, spec e: nat>(x: X::T) -> bool where (X::T == [nat; e]): x == [0, 0]
pub spec def use_it(x: [nat; 2]) -> bool: zeros<Lists, spec e = 2>(x)

=== opaque-law-of-module-at-parameter | accept | a module made at a module parameter is no instance of the program: its laws are those of the instance it stands for, typed once there (SP10, SP12)
module t
interface Carrier:
    type T
module N: Carrier:
    type T = nat
interface Marker:
    law reflexive(n: nat): n == n
module Wrapped<X: Carrier>: Marker:
    nat Tag = 0
def keep<Y: Marker>(n: nat) -> nat: n
def outer<X: Carrier>(n: nat) -> nat: keep<Wrapped<X>>(n)
pub def run(n: nat) -> nat: outer<N>(n)

=== opaque-contract-without-deciding-clause | accept | a contract without a clause that is typed reads no specification conjunct: the deployed body is typed (SP11, SP12)
module t
interface Carrier:
    type T
module Lists: Carrier:
    type T = [nat; 1]
pub protocol Send<X: Carrier, spec e: nat> roles(P, V)(x: X::T @P) where (X::T == [nat; e]):
    sent <- send x to V
spec for Send:
    requires true
pub protocol Use roles(P, V)(x: [nat; 1] @P):
    Send<Lists, spec e = 1>(x)

=== opaque-opening-through-interface-where | accept | an equation that the `where` of an interface gives with a bound in place is kept by the reading: the application is read at the opened type (SP12)
module t
interface Carrier:
    type T
interface Consumer<A>:
    def get() -> A
interface Fixed where (Self: Consumer<nat>):
    nat Tag
module N: Carrier + Consumer<nat> + Fixed:
    type T = nat
    def get(): 0
    nat Tag = 0
def keep<X: Carrier + Consumer<X::T> + Fixed>(x: X::T) -> nat: x + X::get()
pub def run(x: nat) -> nat: keep<N>(x)

=== opaque-applications-without-member | accept | an interface without a member has as many applications as the text writes (SP8, SP12)
module t
interface Mark<n: nat>
module Marks: Mark<0> + Mark<1> + Mark<2> + Mark<3> + Mark<4> + Mark<5> + Mark<6> + Mark<7> + Mark<8> + Mark<9>:
    nat Tag = 0
def needs<Y: Mark<9>>(n: nat) -> nat: n
def keep<X: Mark<0> + Mark<1> + Mark<2> + Mark<3> + Mark<4> + Mark<5> + Mark<6> + Mark<7> + Mark<8> + Mark<9>>(n: nat) -> nat: needs<X>(n)
pub def run(n: nat) -> nat: keep<Marks>(n)

=== opaque-equation-chain | accept | a chain of equations opens every member of it, whatever its length and order (SP12)
module t
interface Carrier:
    type T<n: nat>
module N: Carrier:
    type T<n: nat> = nat
def keep<X: Carrier>(x: X::T<16>) -> nat where (
    X::T<0> == nat,
    X::T<1> == X::T<0>,
    X::T<2> == X::T<1>,
    X::T<3> == X::T<2>,
    X::T<4> == X::T<3>,
    X::T<5> == X::T<4>,
    X::T<6> == X::T<5>,
    X::T<7> == X::T<6>,
    X::T<8> == X::T<7>,
    X::T<9> == X::T<8>,
    X::T<10> == X::T<9>,
    X::T<11> == X::T<10>,
    X::T<12> == X::T<11>,
    X::T<13> == X::T<12>,
    X::T<14> == X::T<13>,
    X::T<15> == X::T<14>,
    X::T<16> == X::T<15>
): x + 1
pub def run(x: nat) -> nat: keep<N>(x)

=== opaque-interface-hierarchy | accept | the `where`s of interfaces are followed to any depth, with the equations that they write (SP12)
module t
interface I0:
    type T0
interface I1 where (Self: I0, T1 == T0):
    type T1
interface I2 where (Self: I1, T2 == T1):
    type T2
interface I3 where (Self: I2, T3 == T2):
    type T3
interface I4 where (Self: I3, T4 == T3):
    type T4
interface I5 where (Self: I4, T5 == T4):
    type T5
interface I6 where (Self: I5, T6 == T5):
    type T6
interface I7 where (Self: I6, T7 == T6):
    type T7
interface I8 where (Self: I7, T8 == T7):
    type T8
interface I9 where (Self: I8, T9 == T8):
    type T9
interface I10 where (Self: I9, T10 == T9):
    type T10
interface I11 where (Self: I10, T11 == T10):
    type T11
interface I12 where (Self: I11, T12 == T11):
    type T12
interface I13 where (Self: I12, T13 == T12):
    type T13
interface I14 where (Self: I13, T14 == T13):
    type T14
interface I15 where (Self: I14, T15 == T14):
    type T15
interface I16 where (Self: I15, T16 == T15):
    type T16
interface I17 where (Self: I16, T17 == T16):
    type T17
module M: I0 + I1 + I2 + I3 + I4 + I5 + I6 + I7 + I8 + I9 + I10 + I11 + I12 + I13 + I14 + I15 + I16 + I17:
    type T0 = nat
    type T1 = nat
    type T2 = nat
    type T3 = nat
    type T4 = nat
    type T5 = nat
    type T6 = nat
    type T7 = nat
    type T8 = nat
    type T9 = nat
    type T10 = nat
    type T11 = nat
    type T12 = nat
    type T13 = nat
    type T14 = nat
    type T15 = nat
    type T16 = nat
    type T17 = nat
def keep<X: I17>(x: X::T17) -> nat where (X::T0 == nat): x + 1
pub def run(x: nat) -> nat: keep<M>(x)

=== opaque-where-of-every-application | accept | the `where` of an interface is read at every application of it (SP12)
module t
interface Other<n: nat>
interface Tag<n: nat> where (Self: Other<n>)
interface Carrier:
    type T
module M: Carrier + Tag<1> + Tag<2> + Other<1> + Other<2>:
    type T = nat
def needs<Y: Other<2>>(x: nat) -> nat: x
pub def f<X: Carrier + Tag<1> + Tag<2>>(x: X::T) -> nat: needs<X>(1)
def use_it(x: nat) -> nat: f<M>(x)

=== opaque-member-bound-and-scope-where | accept | the bound in place of a module member and a `where` in scope on the member are one application: its arguments are equal (SP8, SP12)
module t
interface Carrier:
    type T
interface J<A>:
    def get() -> A
interface I<A>:
    module M: J<A>
module Nat: Carrier:
    type T = nat
module Inner: J<nat>:
    def get(): 5
module Outer: I<nat>:
    module M = Inner
pub def f<Y: Carrier, X: I<Y::T>>(u: nat) -> Y::T where (X::M: J<nat>): X::M::get()
def use_it(u: nat) -> nat: f<Nat, Outer>(u)

=== opaque-member-bound-and-interface-where | accept | the bound in place of a module member and the `where` of its interface are one application: the equation opens a type of another parameter (SP8, SP12)
module t
interface Carrier:
    type T
interface J<A>:
    def get() -> A
interface I<A> where (M: J<nat>):
    module M: J<A>
module Nat: Carrier:
    type T = nat
module Inner: J<nat>:
    def get(): 5
module Outer: I<nat>:
    module M = Inner
pub def f<Y: Carrier, X: I<Y::T>>(u: Y::T) -> nat: u + X::M::get()
def use_it(u: nat) -> nat: f<Nat, Outer>(u)

=== opaque-operator-names-its-interface | refuse SP12 11 | the refusal of an operator in a helper names the interface that declares the operator (SP12)
module t
interface Tag:
    def id() -> nat
interface Carrier:
    type T
    def add(a: T, b: T) -> T
module Weird: Tag + Carrier:
    def id(): 1
    type T = nat
    def add(a, b): a * b + 1
def dbl<A>(a: A) -> A: a + a
pub def f<X: Tag + Carrier>(x: X::T) -> X::T: dbl(x)
def use_it(x: nat) -> nat: f<Weird>(x)
// says is a member of `Carrier` only where

=== opaque-helper-equality-undeclared | refuse SP12 8 | `==` in a helper on a fresh type whose interface declares no `equal` is said as it is (SP12)
module t
interface Carrier:
    type T
    def add(a: T, b: T) -> T
module Weird: Carrier:
    type T = nat
    def add(a, b): a * b + 1
def h<Y: Carrier, A>(a: A) -> A where (Y::T == A): if a == a then a else a
pub def f<X: Carrier>(x: X::T) -> X::T: h<X, X::T>(x)
def use_it(x: nat) -> nat: f<Weird>(x)
// says `Carrier` declares no `equal` for its type member

=== opaque-comparison-reads-operands | refuse SP12 9 | a comparison of a `where` that is no equation has its operands read: a member that only a specification conjunct gives is refused in a deployed item (SP11, SP12)
module t
interface Carrier:
    type T
interface Sized<n: nat>:
    nat Count
module Naturals: Carrier + Sized<1>:
    type T = nat
    nat Count = 3
pub def f<C: Carrier, spec e: nat>(u: nat) -> nat where (C: Sized<e>, C::Count > 0): u
def use_it(x: nat) -> nat: f<Naturals, spec e = 1>(x)
// says declares `Count` for specification items only

=== opaque-interface-requires-of-its-parameter | refuse SP12 13 | what the `where` of an interface requires of its own parameter is met by what the definition writes, where the definition applies the interface (SP4, SP12)
module t
interface Carrier:
    type T
interface Extra:
    def unit() -> nat
interface Rows<Y: Carrier> where (Y: Extra):
    def get() -> nat
module N: Carrier + Extra:
    type T = nat
    def unit(): 1
module R: Rows<N>:
    def get(): 1
pub def f<X: Carrier, W: Rows<X>>(u: nat) -> nat: W::get()
def use_it(u: nat) -> nat: f<N, R>(u)
// says `Rows` requires `Y: Extra`

=== opaque-interface-requirement-written | accept | the requirement of an interface on its own parameter is met by a bound that the definition writes (SP4, SP12)
module t
interface Carrier:
    type T
interface Extra:
    def unit() -> nat
interface Rows<Y: Carrier> where (Y: Extra):
    def get() -> nat
module N: Carrier + Extra:
    type T = nat
    def unit(): 1
module R: Rows<N>:
    def get(): 1
pub def f<X: Carrier + Extra, W: Rows<X>>(u: nat) -> nat: W::get() + X::unit()
def use_it(u: nat) -> nat: f<N, R>(u)

=== opaque-interface-requires-a-sort | refuse SP12 11 | a sort that the `where` of an interface requires of its parameter is not had by a fresh type that no bound sorts (SP4, SP12)
module t
type Fr = primitive(\"bls12-381.fr\")
interface Carrier:
    type T
interface Rows<A> where (A: Field):
    def get() -> A
module FrC: Carrier:
    type T = Fr
module R: Rows<Fr>:
    def get(): 1
pub def f<X: Carrier, W: Rows<X::T>>(u: nat) -> X::T: W::get()
def use_it(u: nat) -> Fr: f<FrC, R>(u)
// says `Rows` requires `A: Field`

=== opaque-interface-requirement-in-scope | accept | the requirement of an interface on its own parameter is met by a bound that a `where` in scope writes, whichever of the two is written first (SP4, SP12)
module t
interface Carrier:
    type T
interface Extra:
    def unit() -> nat
interface Rows<Y: Carrier> where (Y: Extra):
    def get() -> nat
module N: Carrier + Extra:
    type T = nat
    def unit(): 1
module R: Rows<N>:
    def get(): 1
interface Any:
    def id() -> nat
module R2: Any + Rows<N>:
    def id(): 0
    def get(): 1
pub def f<X: Carrier, W: Any>(u: nat) -> nat where (W: Rows<X>, X: Extra): W::get() + X::unit()
def use_it(u: nat) -> nat: f<N, R2>(u)

=== opaque-interface-requirement-sort-in-scope | accept | a sort that an interface requires of its parameter is had by a fresh type that a `where` in scope sorts (SP4, SP12)
module t
type Fr = primitive(\"bls12-381.fr\")
interface Carrier:
    type T
interface Rows<A> where (A: Field):
    def get() -> A
module FrC: Carrier:
    type T = Fr
module R: Rows<Fr>:
    def get(): 1
pub def f<X: Carrier, W: Rows<X::T>>(u: nat) -> X::T where (X::T: Field): W::get()
def use_it(u: nat) -> Fr: f<FrC, R>(u)

=== opaque-interface-requirement-through-chain | accept | a sort that an interface requires of its parameter is had by a member that a chain of equations opens (SP4, SP12)
module t
type Fr = primitive(\"bls12-381.fr\")
interface Carrier:
    type T
interface Rows<A> where (A: Field):
    def get() -> A
module FrC: Carrier:
    type T = Fr
module R: Rows<Fr>:
    def get(): 1
module FrD: Carrier:
    type T = Fr
pub def f<X: Carrier, Z: Carrier, W: Rows<X::T>>(u: nat) -> Fr where (X::T == Z::T, Z::T == Fr): W::get()
def use_it(u: nat) -> Fr: f<FrC, FrD, R>(u)

=== opaque-interface-requirement-derived | refuse SP4 3 | an application that the `where` of an interface writes is that interface's text: its requirement is met where the instance is checked (SP4, SP12)
module t
type Fr = primitive(\"bls12-381.fr\")
interface Rows<A> where (A: Field):
    def get() -> nat
interface I<A> where (Self: Rows<A>):
    def id() -> nat
module M: I<nat> + Rows<nat>:
    def id(): 0
    def get(): 1
pub def f<X: I<nat>>(u: nat) -> nat: X::get()
def use_it(u: nat) -> nat: f<M>(u)
// says `M` requires `A: Field`

=== opaque-law-of-module-over-parameter-observes | refuse TY6 8 | a law of a module generic over a module parameter is typed opaquely where the module is made at the parameter: a law that observes the carrier is refused (SP10, SP12)
module t
interface Carrier:
    type T
module Naturals: Carrier:
    type T = nat
interface Checks<X: Carrier>:
    def id(x: X::T) -> X::T
    law zero(x: X::T): id(x) == 0
module Plain<X: Carrier>: Checks<X>:
    def id(x): x
def run(x: nat) -> nat: Plain<Naturals>::id(x)
// says a type member has no literals

=== opaque-interface-parameter-bound | refuse SP3 6 | the bound in place of a parameter of an interface is a requirement where the definition applies the interface, as the same bound in the `where` of the interface is (SP3, SP12)
module t
interface Carrier:
    type T
interface Extra:
    def unit() -> nat
interface Rows<Y: Carrier + Extra>:
    def get() -> nat
module N: Carrier + Extra:
    type T = nat
    def unit(): 1
module R: Rows<N>:
    def get(): 1
def f<X: Carrier, W: Rows<X>>(n: nat) -> nat: W::get()
def run(n: nat) -> nat: f<N, R>(n)
// says and not through `Extra`, which `Y` of `Rows` requires

=== opaque-interface-requirement-names-self | refuse SP12 15 | a conjunct on a parameter of an interface is a requirement also where it names `Self` in an argument (SP4, SP12)
module t
interface HasT:
    type T
interface K<A>:
    def k() -> nat
interface I<B: HasT> where (B: K<Self::T>):
    type T
    def get() -> nat
module Y0: HasT + K<nat>:
    type T = nat
    def k(): 3
module X0: I<Y0>:
    type T = nat
    def get(): 1
pub def f<Y: HasT, X: I<Y>>(u: nat) -> nat: X::get()
def use_it(u: nat) -> nat: f<Y0, X0>(u)
// says `I` requires `B: K<Self::T>`

=== opaque-interface-equation-over-members | accept | an equation of the `where` of an interface between structured types over members of `Self` is a condition on the module and no requirement on whoever applies the interface (SP4, SP12)
module t
interface Carrier:
    type T
    type U
interface Pairs where (Self: Carrier, [T; 2] == [U; 2]):
    nat Tag
module N: Carrier + Pairs:
    type T = nat
    type U = nat
    nat Tag = 0
def keep<X: Pairs>(n: nat) -> nat: n
def run(n: nat) -> nat: keep<N>(n)

=== opaque-interface-equation-over-members-of-self | accept | the same with the members written from `Self` (SP4, SP12)
module t
interface Carrier:
    type T
    type U
interface Pairs where (Self: Carrier, [Self::T; 2] == [Self::U; 2]):
    nat Tag
module N: Carrier + Pairs:
    type T = nat
    type U = nat
    nat Tag = 0
def keep<X: Pairs>(n: nat) -> nat: n
def run(n: nat) -> nat: keep<N>(n)

=== opaque-interface-equation-member-and-parameter | accept | an equation that names `Self` on one side and a parameter of the interface on the other is a condition on the module (SP4, SP12)
module t
interface Carrier:
    type T
interface Pairs<B: Carrier> where (Self: Carrier, [T; 2] == [B::T; 2]):
    nat Tag
module M: Carrier:
    type T = nat
module N: Carrier + Pairs<M>:
    type T = nat
    nat Tag = 0
def keep<Y: Carrier, X: Pairs<Y>>(n: nat) -> nat: n
def run(n: nat) -> nat: keep<M, N>(n)

=== opaque-interface-requirement-written | accept | a conjunct on a parameter of an interface that names `Self` in an argument is met where the definition writes it (SP4, SP12)
module t
interface HasT:
    type T
interface K<A>:
    def k() -> nat
interface I<B: HasT> where (B: K<Self::T>):
    type T
    def get() -> nat
module Y0: HasT + K<nat>:
    type T = nat
    def k(): 3
module X0: I<Y0>:
    type T = nat
    def get(): 1
pub def f<Y: HasT, X: I<Y>>(u: nat) -> nat where (Y: K<X::T>): X::get()
def use_it(u: nat) -> nat: f<Y0, X0>(u)

=== opaque-equation-with-a-type-at-a-parameter | refuse SP12 10 | an equation of a type member with a type at a module parameter opens nothing yet (SP12)
module t
interface Carrier:
    type T
struct Wrap<Y: Carrier>:
    n: nat
module N: Carrier:
    type T = nat
module W: Carrier:
    type T = Wrap<N>
def f<X: Carrier, Y: Carrier>(x: X::T) -> Wrap<Y> where (X::T == Wrap<Y>): x
def run(x: Wrap<N>) -> Wrap<N>: f<W, N>(x)
// says `X::T` is not `Wrap<Y>`

=== where-equation-specification-deployed | refuse SP12 6 | a deployed item reads no equation that a specification conjunct writes, at an application that gives the value either: no package holds it (SP11, SP12)
module t
interface Carrier:
    type T
module Lists: Carrier:
    type T = [nat; 2]
pub def zeros<X: Carrier, spec e: nat>(x: X::T) -> bool where (X::T == [nat; e]): x == [0, 0]
def use_it(x: [nat; 2]) -> bool: zeros<Lists, spec e = 2>(x)
def plain(x: nat) -> nat: x
// sole package t::plain

=== spec-def | accept | a specification function is typed and emitted as a specification-only function (SX1, §7.2)
module t
spec def square(x: nat) -> nat: x * x
spec def twice(x: nat) -> nat: square(x) + square(x)

=== mut-written | accept | an update widens to the written type of a `mut` name (TY10)
module t
def f(a: index<3>) -> index<8>:
    mut x: index<8> = 0
    x := a
    return x

=== mut-join | accept | after a choice a `mut` name has the join of its types (TY5, TY10)
module t
def f(c: bool, xs: [byte; 4], ys: [byte; 8]) -> [byte]:
    mut out = xs
    if c:
        out := ys
    return out

=== skipped-default-called | refuse SP4 2:35 | a call at values that a default instance skipped is refused (SP4, SP7)
module t
pub def f<n: nat>() -> nat where (n != 0): n
pub def top() -> nat: f<n = 0>()

=== skipped-default-private | refuse SP4 2:31 | the same refusal when the callee has no default instance (SP4)
module t
def f<n: nat>() -> nat where (n != 0): n
pub def top() -> nat: f<n = 0>()

=== skipped-default-from-default | refuse SP4 2:35 | a default instance that calls at skipped values is refused (SP4, SP7)
module t
pub def f<n: nat>() -> nat where (n != 0): n
pub def g<m: nat>() -> nat: f<n = 0>()

=== skipped-default-later | refuse SP4 3:35 | the refusal does not depend on the order of the declarations (SP4, SP7)
module t
pub def g<m: nat>() -> nat: f<n = 0>()
pub def f<n: nat>() -> nat where (n != 0): n

=== empty-loop-record | refuse TY5 11:23 | the type that a loop of no iteration collects names its own record, not the next one made (TY16)
module t
struct Pair<T>:
    pub a: T
    pub b: T
struct R<T>:
    pub z: T
def f() -> nat:
    for i in 0..0 collect (ys = Pair{a = i, b = i}):
        x = 0
    q = R{z = true}
    w: [R<bool>; 0] = ys
    return length(w)

=== empty-loop-record-read | accept | a name collected by a loop of no iteration is read at the record of its type (TY16)
module t
struct Pair<T>:
    pub a: T
    pub b: T
def f() -> nat:
    for i in 0..0 collect (ys = Pair{a = i, b = i}):
        x = 0
    zs = [p.a for p in ys]
    return length(zs)

=== empty-loop-types-nothing | accept | a loop of no iteration types no function that only its body calls (TY10)
module t
def h<n: nat>() -> nat: true
def f() -> nat:
    for i in 0..0 collect (ys = h<n = 2>()):
        x = 0
    return length(ys)

=== case-name-of-another-variant | accept | a case that is one name is decided against the matched variant: an alternative of another variant of that name does not make it one (TY13)
module t
enum Color:
    Red
    Green
enum Unrelated:
    other
    more
def f(c: Color) -> nat:
    mut r = 0
    match c:
        case Red:
            r := 1
        case other:
            r := 2
    return r

=== case-name-twice | refuse TY13 10 | a case that is one name of an alternative of the matched variant is the case of that alternative (TY13)
module t
enum Color:
    Red
    Green
def f(c: Color) -> nat:
    mut r = 0
    match c:
        case Red:
            r := 1
        case Red:
            r := 2
        case Green:
            r := 3
    return r

=== fact-mut-until-assigned | accept | a fact about a `mut` name is about the value it has, until it is assigned again (TY4)
module t
def f(xs: [nat; 8], start: nat) -> nat:
    mut i = start
    guard i < 8 else refused
    return xs[i]

=== fact-mut-after-assignment | refuse TY7 6 | an assignment makes a `mut` name another value, of which nothing is known (TY4)
module t
def f(xs: [nat; 8], start: nat) -> nat:
    mut i = start
    guard i < 8 else refused
    i := i + 1
    return xs[i]

=== fact-through-binding | accept | a name is the value of its right side, with its order facts (TY4)
module t
def f(a: nat, b: nat) -> nat:
    guard b <= a else refused
    c = b
    return a - c

=== fact-code-that-does-not-run | accept | code that does not run at an instance is asked no fact: the body of a comprehension over an empty range (TY4)
module t
def last<n: nat>(xs: [nat; n]) -> [nat; n]: [xs[n - 1 - i] for i in 0..n]
def f() -> [nat; 0]: last<n = 0>([])

=== every-refusal-of-a-function | refuse TY5 3 | every refusal of a function body is reported, in the order of the source: the first is on line 3
module t
def f(a: nat) -> bool:
    x: bool = a
    y: bool = a
    return x

=== literal-scale-of-a-collection | accept | the literal on the right of `*` at a sized collection of group elements is a scalar, as beside a value (TY6, TY11)
module t
type G = primitive(\"bls12-381.g1\")
def scaled() -> [G; 2]:
    xs: [G; 2] = 0 * 3
    return xs
def beside(xs: [G; 2]) -> [G; 2]: xs * 3
// uses seq.scale

=== empty-collection-declared | accept | every value of the type of `[]`, a declared one included, is the collection of no elements (TY6)
module t
def named() -> [nat]:
    e = []
    return e ++ [1, 2]
def declared(e: [(); 0]) -> [nat; 0]: e
def other(e: [(); 0], xs: [nat]) -> [nat]: e ++ xs

=== inner-product-of-naturals | accept | `⟪a, b⟫` of naturals is the sum of the products, term by term (§3.5)
module t
def dot(xs: [nat; 3], ys: [nat; 3]) -> nat: ⟪xs, ys⟫
def indices(xs: [index<4>; 2], ys: [nat; 2]) -> nat: ⟪xs, ys⟫
// uses nat.mul

=== record-pattern-in-a-payload | accept | a record pattern inside a payload covers its type (TY13)
module t
use zkc::option::{Option}
struct Pair:
    pub left: nat
    pub right: nat
def total(o: Option<Pair>) -> nat:
    mut out: nat = 0
    match o:
        case Some(Pair{left, right}):
            out := left + right
        case None:
            ()
    return out

=== record-pattern-in-a-payload-field | refuse TY13 9 | a record pattern names fields of the record (TY13)
module t
use zkc::option::{Option}
struct Pair:
    pub left: nat
    pub right: nat
def total(o: Option<Pair>) -> nat:
    mut out: nat = 0
    match o:
        case Some(Pair{middle}):
            out := middle
        case None:
            ()
    return out

=== bound-row-without-statics | refuse NL9 3 | a name of the vocabulary bound at static arguments for which it has no row is refused (NL9)
module t
type F = primitive(\"koala-bear\")
def nz(x: F) -> nonzero<F> = primitive(\"field.nonzero\")
def use_it(x: F) -> nonzero<F>: nz(x)
// says is a row of the vocabulary

=== bound-row-signature | refuse NL9 3 | the signature written is that of the row at the instance (NL9)
module t
type F = primitive(\"koala-bear\")
def nz(x: F) -> F = primitive(\"field.nonzero\", F)
// says the signature written is not that of the row

=== bound-row-domain | refuse TY5 4 | a function bound to a restricted row is applied where its domain is known (TY5)
module t
type F = primitive(\"koala-bear\")
def nz(x: F) -> nonzero<F> = primitive(\"field.nonzero\", F)
def use_it(x: F) -> nonzero<F>: nz(x)
// says applies the row `field.nonzero`, which is defined where `field.is_nonzero` holds

=== project-row-at-a-record | accept | a row of a project at a record is no row of the vocabulary, and its package is admitted (NL9)
module t
struct Pair:
    pub left: nat
    pub right: nat
def size_of<T>(x: T) -> nat = primitive(\"custom.size_of\")
def at_record(p: Pair) -> nat: size_of(p)
def at_nat(n: nat) -> nat: size_of(n)

=== wording-index | refuse TY7 2 | the message of an index without its fact (TY7)
module t
def f(xs: [nat], i: nat) -> nat: xs[i]
// says `xs[i]` reads a collection whose length is a run-time value: `i < length(xs)` is not known; write `guard i < length(xs)` before it

=== wording-subtraction | refuse TY8 2 | the message of a subtraction without its order (TY8)
module t
def f(a: nat, b: nat) -> nat: a - b
// says `a - b` subtracts naturals: `b <= a` is not known; write `guard b <= a` before it

=== wording-sized-index | refuse TY7 2 | the message of an index that can be too large (TY7)
module t
def f(xs: [nat; 8], i: index<10>) -> nat: xs[i]
// says `i` can be as large as 9; `xs` has 8 elements

=== linear-taken-apart-by-all-holders | accept | the holders of a linear value take it apart together (LN2)
module t
pub linear struct Ticket:
    pub value: nat
pub protocol Open roles(P, V)(t: Ticket @(P, V)) -> y: nat @(P, V):
    Ticket{value} = t
    return value

=== linear-taken-apart-by-one-holder | refuse LN2 5 | one holder of a linear value does not take it apart alone (LN2)
module t
pub linear struct Ticket:
    pub value: nat
pub protocol Lose roles(P, V)(t: Ticket @(P, V)) -> y: nat @P:
    Ticket{value} @P = t
    return value
// says `t` is held by P, V and is used here by P only; a linear value is used at all of its holders

=== linear-returned-at-one-holder | refuse LN2 5 | a linear value is returned at all of its holders (LN2)
module t
pub linear struct Ticket:
    pub value: nat
pub protocol Lose roles(P, V)(t: Ticket @(P, V)) -> y: Ticket @P:
    return t
// says `t` is held by P, V and is used here by P only; a linear value is used at all of its holders

=== linear-made-and-returned | accept | a linear value made by a role is returned at that role (LN2)
module t
pub linear struct Ticket:
    pub value: nat
pub protocol Make roles(P, V)(x: nat @P) -> y: Ticket @P:
    t @P = Ticket{value = x}
    return t

=== linear-collected | accept | linear values made in a loop are collected at their holder (LN2, TY16)
module t
pub linear struct Ticket:
    pub value: nat
pub protocol Gather roles(P, V)(x: nat @P) -> ts: [Ticket; 2] @P:
    for i in 0..2 collect (ts = t):
        t @P = Ticket{value = x + i}
    return ts

=== linear-sent-and-returned-at-both | accept | a linear value that is sent is held by the sender and the receiver (LN2, EV5)
module t
pub linear struct Ticket:
    pub value: nat
pub protocol Give roles(P, V)(t: Ticket @P) -> y: Ticket @(P, V):
    u <- send t to V
    return u

=== linear-sent-and-returned-at-receiver | refuse LN2 6 | the sender of a linear value still holds it (LN2, EV5)
module t
pub linear struct Ticket:
    pub value: nat
pub protocol Give roles(P, V)(t: Ticket @P) -> y: Ticket @V:
    u <- send t to V
    return u
// says `u` is held by P, V and is used here by V only; a linear value is used at all of its holders

=== linear-passed-to-port-of-all-holders | accept | a linear value is passed to a port that its holders hold (LN2, RM2)
module t
pub linear struct Ticket:
    pub value: nat
pub protocol Keep roles(P, V)(t: Ticket @(P, V)) -> y: Ticket @(P, V):
    return t
pub protocol Pass roles(P, V)(t: Ticket @(P, V)) -> y: Ticket @(P, V):
    u <- Keep(t)
    return u

=== linear-passed-to-port-of-one-holder | refuse LN2 7 | a linear value is not passed to a port that one of its holders does not hold (LN2, RM2)
module t
pub linear struct Ticket:
    pub value: nat
pub protocol Keep roles(P, V)(t: Ticket @P) -> y: Ticket @P:
    return t
pub protocol Pass roles(P, V)(t: Ticket @(P, V)) -> y: Ticket @P:
    u <- Keep(t)
    return u
// says `t` is held by P, V and is used here by P only; a linear value is used at all of its holders

=== linear-used-in-choice-of-one-holder | refuse LN2 7 | a linear value is not used in a choice that one of its holders takes no part in (LN2, CT1)
module t
pub linear struct Ticket:
    pub value: nat
pub protocol Choose roles(P, V)(t: Ticket @(P, V), c: bool @P) -> y: nat @P:
    mut value @P = 0
    if c:
        Ticket{value = inner} @P = t
        value := inner
    else:
        Ticket{value = other} @P = t
        value := other
    return value
=== linear-in-loop-taken-apart-by-all-holders | accept | the holders of linear values take each apart together in a loop over them (LN2, CT3)
module t
pub linear struct Ticket:
    pub value: nat
pub protocol Sum roles(P, V)(ts: [Ticket; 2] @(P, V)) -> y: nat @(P, V):
    mut total = 0
    for t in ts:
        Ticket{value} = t
        total := total + value
    return total
=== linear-in-loop-of-one-holder | refuse LN2 7 | linear values that two roles hold are not the source of a loop that one of them takes no part in (LN2, CT3)
// says `ts` is held by P, V and is used here by P only
module t
pub linear struct Ticket:
    pub value: nat
pub protocol Sum roles(P, V)(ts: [Ticket; 2] @(P, V)) -> y: nat @P:
    mut total @P = 0
    for t in ts:
        Ticket{value} @P = t
        total := total + value
    return total
=== linear-payload-taken-apart-by-all-holders | accept | the holders of a variant take a linear payload apart together; a case that names an alternative without a payload binds nothing (LN2, TY13)
module t
pub linear struct Ticket:
    pub value: nat
pub enum Slot:
    Full(Ticket)
    Empty
pub protocol Take roles(P, V)(s: Slot @(P, V)) -> y: nat @(P, V):
    mut total = 0
    match s:
        case Full(t):
            Ticket{value} = t
            total := value
        case Empty:
            total := 0
    return total
=== linear-payload-matched-by-one-holder | refuse LN2 10 | a variant with a linear payload is not matched in a choice that one of its holders takes no part in (LN2, TY13)
// says `s` is held by P, V and is used here by P only
module t
pub linear struct Ticket:
    pub value: nat
pub enum Slot:
    Full(Ticket)
    Empty
pub protocol Take roles(P, V)(s: Slot @(P, V)) -> y: nat @P:
    mut total @P = 0
    match s:
        case Full(t):
            Ticket{value} @P = t
            total := value
        case Empty:
            total := 0
    return total
"

end Zkc.Tests.Frontend
