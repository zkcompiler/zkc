module

import Quod.Frontend.File
import QuodTests.Support.GivenVocabulary
import QuodTests.Support.KernelRfl
import QuodTests.Support.SourceText

/-!
# Sizes that are too large

The reader takes no size that is above `2 ^ 65536` where each natural in it counts as one, and so
does zero. A text makes a size in several ways. Each has a text here whose size is above that, and
the test gives the place at which it is refused. Beside some of them stands the same text with a
size within it, which is accepted. Each is refused for the size and for nothing else, so each fails
where the reader does not ask there.
-/

namespace QuodTests.Frontend.Magnitude

open Quod.Datum Quod.Frontend

/-- As many truth values as two to the power of the first static natural. -/
abbrev bits : Ty := .sequence .bool (.two (.parameter 0))

/-- The vocabulary of the tests: functions and operations over one static natural. Each has a power
of two in what it takes, or in what it gives. -/
def vocabulary : Vocabulary where
  types := []
  functions := [
    ⟨key% "bits.at", ⟨1, []⟩, [bits, .bounded (.two (.parameter 0))], .bool, false, false⟩,
    ⟨key% "bits.row", ⟨1, []⟩, [.bool, .bounded (.literal 1)], bits, false, false⟩,
    ⟨key% "bits.none", ⟨1, []⟩, [], bits, false, false⟩,
    ⟨key% "bits.same", ⟨1, []⟩, [bits], .bool, false, false⟩]
  operations := [
    ⟨.declared key% "tell", ⟨1, []⟩, [bits], .bool⟩,
    ⟨.declared key% "fetch", ⟨1, []⟩, [], bits⟩]
  kinds := []

/-- Whether a module with these lines is refused for a size that is too large, and where the mark
stands. -/
def refused (marked : List Nat) : Bool :=
  refusedBeside vocabulary .size (.large 65536) marked

/-- Whether a module with these lines is refused for the type of a value that a loop carries, and
where the mark stands. -/
def refusedCarried (marked : List Nat) : Bool :=
  refusedBeside vocabulary .size (.largeCarried 65536) marked

/-- Whether a module with these lines is accepted. -/
def accepted (lines : List Nat) : Bool :=
  (valueOf (fun _ => ()) (readBeside vocabulary ((characters% "module m\n") ++ lines))).isSome

/-! ## A power that a text writes -/

example : accepted (characters% "type T = index<2 ^ 65536>") := by kernel_rfl

example : refused (characters% "type T = index<2 ^ ¶65537>") := by kernel_rfl

-- The power is refused before it is computed: this one has ten thousand million binary digits.
example : refused (characters% "type T = index<2 ^ ¶10000000000>") := by kernel_rfl

-- An exponent may be a power.
example : accepted (characters% "type T = index<2 ^ 2 ^ 16>") := by kernel_rfl

example : refused (characters% "type T = index<2 ^ ¶2 ^ 17>") := by kernel_rfl

-- A static natural counts as one.
example : accepted (characters% "type T<n: nat> = index<2 ^ (65536 * n)>") := by kernel_rfl

example : refused (characters% "type T<n: nat> = index<2 ^ ¶(65537 * n)>") := by kernel_rfl

example : accepted (characters% "type T<n: nat> = index<2 ^ (n + 65535)>") := by kernel_rfl

example : refused (characters% "type T<n: nat> = index<2 ^ ¶(n + 65536)>") := by kernel_rfl

example : accepted (characters% "type T<n: nat> = index<2 ^ 2 ^ (n + 15)>") := by kernel_rfl

example : refused (characters% "type T<n: nat> = index<2 ^ ¶2 ^ (n + 16)>") := by kernel_rfl

/-! ## A number, and the other operators -/

-- A number above the bound has more than nineteen thousand digits, so the tree of one stands here.
example : [2 ^ 65536, 2 ^ 65536 + 1].map (fun value =>
    (difference (.of []) (.number ⟨1, 1⟩ value)).toOption.isSome) = [true, false] := by kernel_rfl

example : accepted (characters% "type T = index<(2 ^ 32768) * (2 ^ 32768)>") := by kernel_rfl

example : refused (characters% "type T = index<(2 ^ 32768) ¶* (2 ^ 32769)>") := by kernel_rfl

example : accepted (characters% "type T = index<2 ^ 65535 + 2 ^ 65535>") := by kernel_rfl

example : refused (characters% "type T = index<2 ^ 65536 ¶+ 1>") := by kernel_rfl

-- What a difference is, is asked where the whole size is known: with `i` and the rounds after it,
-- `n - i` is the number of these and one more.
example : accepted (characters% "type T<n: nat> = [index<(n - i) * 2 ^ 65535> for i in 0..n]") := by
  kernel_rfl

example : refused (characters% "type T<n: nat> = [index<¶(n - i) * 2 ^ 65536> for i in 0..n]") := by
  kernel_rfl

-- What is added and what is taken away are asked each by itself. Here `(i + j) * 2 ^ 65536` is
-- taken from `n * 2 ^ 65536`, and then 1 is taken from `2 ^ 65536 + 1`.
example : refused (characters% "
type T<n: nat> = [[index<(n - i - j) ¶* 2 ^ 65536> for j in 0..n - i] for i in 0..n]") := by
  kernel_rfl

example : refused (characters% "type T = index<2 ^ 65536 - 1 ¶+ 1>") := by kernel_rfl

/-! ## A declaration at the static naturals of a use -/

-- At an item the number of those before it counts as one, and so does the number of those after it,
-- whatever the length is. So `i` counts as one, and `3 - i` as two.
example : accepted (characters% "type Rows<n: nat> = [[bool; 2 ^ (n * i)] for i in 0..3]
type T = Rows<65536>") := by kernel_rfl

example : refused (characters% "type Rows<n: nat> = [[bool; 2 ^ (n * i)] for i in 0..3]
type T = ¶Rows<65537>") := by kernel_rfl

example : accepted (characters% "type Rows<n: nat> = [[bool; 2 ^ (n * (3 - i))] for i in 0..3]
type T = Rows<32768>") := by kernel_rfl

example : refused (characters% "type Rows<n: nat> = [[bool; 2 ^ (n * (3 - i))] for i in 0..3]
type T = ¶Rows<32769>") := by kernel_rfl

-- Zero counts as one, whatever the order of the factors is. The sizes of the first line are one.
example : accepted (characters% "type Sum<a: nat, b: nat> = index<a * 2 ^ b + 1>
type T = Sum<0, 65535>") := by kernel_rfl

example : refused (characters% "type Sum<a: nat, b: nat> = index<a * 2 ^ b + 1>
type T = ¶Sum<0, 65537>") := by kernel_rfl

example : refused (characters% "type Product<a: nat, b: nat, c: nat> = index<a * b * c + 1>
type T = ¶Product<0, 2 ^ 40000, 2 ^ 40000>") := by kernel_rfl

example : refused (characters% "type Product<a: nat, b: nat, c: nat> = index<a * b * c + 1>
type T = ¶Product<2 ^ 40000, 2 ^ 40000, 0>") := by kernel_rfl

-- The types of a definition are asked, and the sizes in its body are not.
example : accepted (characters% "def turned<n: nat>(x: bool) -> bool:
    mut y = x
    for i in 0..2 ^ n:
        y := not y
    return y
def f(x: bool) -> bool: turned<65537>(x)") := by kernel_rfl

example : accepted (characters% "type Cube<n: nat> = index<2 ^ (n * n * n)>
type T = Cube<40>") := by kernel_rfl

example : refused (characters% "type Cube<n: nat> = index<2 ^ (n * n * n)>
type T = ¶Cube<41>") := by kernel_rfl

-- The number that a power has as its factor counts with it, and so does the number that a use puts
-- for a natural.
example : accepted (characters% "type Wide<n: nat> = index<2 ^ (n + 40000)>
type T = Wide<25536>") := by kernel_rfl

example : refused (characters% "type Wide<n: nat> = index<2 ^ (n + 40000)>
type T = ¶Wide<25537>") := by kernel_rfl

example : refused (characters% "type Wide<n: nat> = index<2 ^ (n + 40000)>
type T<m: nat> = ¶Wide<m + 40000>") := by kernel_rfl

example : accepted (characters% "type Square<n: nat> = index<n * n>
type T = Square<2 ^ 32768>") := by kernel_rfl

example : refused (characters% "type Square<n: nat> = index<n * n>
type T = ¶Square<2 ^ 32769>") := by kernel_rfl

-- A power in an exponent is refused before it is computed too.
example : refused (characters% "type Tower<n: nat> = index<2 ^ 2 ^ n>
type T<m: nat> = ¶Tower<m + 16>") := by kernel_rfl

example : refused (characters% "type Tower<n: nat> = index<2 ^ 2 ^ n>
type T = ¶Tower<10000000000>") := by kernel_rfl

-- A definition: what it takes, and what it gives.
example : refused (characters% "def same<n: nat>(x: [bool; 2 ^ n]) -> bool = given
def f(x: bool) -> bool: ¶same<65537>(x)") := by kernel_rfl

example : refused (characters% "def none<n: nat>() -> [bool; 2 ^ n] = given
def f() -> bool: ¶none<65537>()[0]") := by kernel_rfl

-- A function of a unit.
example : refused (characters% "def f(x: bool) -> bool: ¶bits::same<65537>(x)") := by kernel_rfl

example : refused (characters% "def f() -> bool: ¶bits::none<65537>()[0]") := by kernel_rfl

-- An operation.
example : refused (characters% "def f(x: bool) -> bool:
    y <- ask ¶tell<65537>(x)
    return y") := by kernel_rfl

example : refused (characters% "def f() -> bool:
    y <- ask ¶fetch<65537>()
    return y[0]") := by kernel_rfl

-- A kind of oracle message: what its reader takes, what it gives, and what a message is.
example : refused (characters% "kind table = ¶bits::at<65537>") := by kernel_rfl

example : refused (characters% "kind table = ¶bits::row<65537>") := by kernel_rfl

example : refused (characters% "kind table<k: nat> = bits::at<k>
protocol t roles(P, public V)(x: bool @P):
    sent <- send x to V as oracle ¶table<65537>") := by kernel_rfl

/-! ## A type that depends on the position or on the round -/

example : accepted (characters% "def f(xs: [[bool; 2 ^ i] for i in 0..70000]) -> bool:
    return xs[65536][0]") := by kernel_rfl

example : refused (characters% "def f(xs: [[bool; 2 ^ i] for i in 0..70000]) -> bool:
    return xs[¶65537][0]") := by kernel_rfl

-- The first item has 69999 after it.
example : refused (characters% "def f(xs: [[bool; 2 ^ (70000 - i)] for i in 0..70000]) -> bool:
    return xs[¶0][0]") := by kernel_rfl

-- An index inside the type of an item is no index of the item.
example : accepted (characters% "
def f(xs: [[[bool; 2 ^ j] for j in 0..2] for i in 0..70000]) -> bool:
    return xs[65537][0][0]") := by kernel_rfl

-- What a loop carries: before the first round, after the last, and where one round more is done or
-- one more is left.
example : refusedCarried (characters% "def f(x: bool) -> bool:
    mut y = x
    for i in 0..65537 carry (¶y: [bool; 2 ^ (65537 - i)]):
        y := x
    return x") := by kernel_rfl

example : refusedCarried (characters% "def f(x: bool) -> bool:
    mut y = x
    for i in 0..65537 carry (¶y: [bool; 2 ^ i]):
        y := x
    return x") := by kernel_rfl

example : refusedCarried (characters% "def f<n: nat>(x: bool) -> bool:
    mut y = x
    for i in 0..n carry (¶y: [bool; 2 ^ (40000 * i)]):
        y := x
    return x") := by kernel_rfl

example : refusedCarried (characters% "def f<n: nat>(x: bool) -> bool:
    mut y = x
    for i in 0..n carry (¶y: [bool; 2 ^ (40000 * (n - i))]):
        y := x
    return x") := by kernel_rfl

-- The loop of a protocol carries its values in the same way.
example : refusedCarried (characters% "protocol t<n: nat> roles(P, public V)(x: bool @P):
    mut y @P = x
    for i in 0..n carry (¶y: [bool; 2 ^ (40000 * i)]):
        y := x
        sent <- send x to V") := by kernel_rfl

/-! ## A protocol that is called

Its ports, its public result, the result of a role and its transcript are written over its static
naturals. In each text one of the four has the power. -/

example : refused (characters% "
protocol inner<n: nat> roles(P, public V)(x: [bool; 2 ^ n] @P):
    sent <- send x to V

protocol t roles(P, public V)(x: bool @P):
    () <- ¶inner<65537>(x)") := by kernel_rfl

example : refused (characters% "
protocol inner<n: nat> roles(P, public V)(x: bool @P) -> row: [bool; 2 ^ n] @all:
    sent <- send x to V
    return bits::none<n>()

protocol t roles(P, public V)(x: bool @P):
    row <- ¶inner<65537>(x)") := by kernel_rfl

example : refused (characters% "
protocol inner<n: nat> roles(P, public V)(x: bool @P) -> own: [bool; 2 ^ n] @P:
    sent <- send x to V
    return bits::none<n>()

protocol t roles(P, public V)(x: bool @P):
    own <- ¶inner<65537>(x)") := by kernel_rfl

example : refused (characters% "
protocol inner<n: nat> roles(P, public V)(x: bool @P):
    row @P = bits::none<n>()
    sent <- send row to V

protocol t roles(P, public V)(x: bool @P):
    () <- ¶inner<65537>(x)") := by kernel_rfl

/-! ## Tables and sums

No text writes one, and a type in a declaration of a unit may have one. -/

/-- Whether a size over one static natural and one public natural is within the bound where the
static natural is a number. -/
def fitsAt (number : Nat) (size : Size) : Bool :=
  sizeFits (fun _ => number) oneEach size

-- A table and a sum hide nothing where they are zero: a number beside one is asked, and so is what
-- a use puts there. The sum of the positions below one is zero.
example : [2 ^ 65536, 2 ^ 65536 + 1].map (fun number =>
    fitsAt 1 ((Size.select [0] (.parameter 0)).mul (.literal number))) = [true, false] := by
  kernel_rfl

/-- The square of the static natural beside a table of zeros, and beside a sum of positions. -/
def beside : List Size :=
  [Size.select [0, 0] (.index 0), Size.sum (.index 0) (.index 0)].map fun zero =>
    zero.mul ((Size.parameter 0).mul (.parameter 0))

example : beside.map (fitsAt (2 ^ 32768)) = [true, true] ∧
    beside.map (fitsAt (2 ^ 32769)) = [false, false] := by
  constructor <;> kernel_rfl

-- The position of an entry in a table may be a power, and the greatest entry counts.
example : fitsAt 65536 (.select [1, 2] (.two (.parameter 0))) = true := by kernel_rfl

example : fitsAt 65537 (.select [1, 2] (.two (.parameter 0))) = false := by kernel_rfl

example : fitsAt 0 (.select [1, 2 ^ 65536 + 1, 2] (.parameter 0)) = false := by kernel_rfl

-- So may the count of a sum.
example : fitsAt 65537 (.sum (.literal 1) (.two (.parameter 0))) = false := by kernel_rfl

-- A sum has at most 65536 summands, whatever they are.
example : fitsAt 100 (.sum .zero (.parameter 0)) = true := by kernel_rfl

example : fitsAt 65537 (.sum .zero (.parameter 0)) = false := by kernel_rfl

example : fitsAt 10000000000 (.sum .zero (.parameter 0)) = false := by kernel_rfl

/-- Two to 32768 times the position of the summand. -/
abbrev summand : Size := .two ((Size.literal 32768).mul (.index 0))

-- Two summands have the positions 0 and 1, and three have the position 2 too. So two count as
-- `2 ^ 32768` each, and the third alone is `2 ^ 65536`.
example : fitsAt 2 (.sum summand (.parameter 0)) = true := by kernel_rfl

example : fitsAt 3 (.sum summand (.parameter 0)) = false := by kernel_rfl

/-- The position of the summand times the square of the static natural. -/
abbrev squared : Size := (Size.index 0).mul ((Size.parameter 0).mul (.parameter 0))

-- Of one summand the position is zero, which counts as one.
example : fitsAt (2 ^ 32768) (.sum squared (.index 0)) = true := by kernel_rfl

example : fitsAt (2 ^ 32769) (.sum squared (.index 0)) = false := by kernel_rfl

/-! ## Each place of a size in a type -/

/-- A type for each place at which a type has a size, with two to the static natural there. -/
def places : List Ty :=
  let size : Size := .two (.parameter 0)
  [.bounded size, .sequence .bool size, .sequence (.bounded size) (.literal 1),
    .tuple [.bool, .bounded size], .variant [.bool, .bounded size],
    .handle key% "table" [.zero, size] [], .handle key% "table" [] [.bool, .bounded size],
    .parameter 0 [.zero, size]]

example : places.all (typeFits ([65536].getD · 0) oneEach) = true := by kernel_rfl

example : places.any (typeFits ([65537].getD · 0) oneEach) = false := by kernel_rfl

/-! ## What a size counts as -/

/-- What a size counts as at two static naturals and two public ones, with its value there. -/
def counted (size : Size) : Option Nat × Nat :=
  (sizeWithin ([3, 5].getD · 0) ([2, 4].getD · 0) size, size.eval [3, 5] [2, 4])

-- It is the value, where no natural is zero and neither a table nor a sum is there.
example : [Size.zero, .literal 7, .parameter 1, .index 0, .two (.two (.parameter 0)),
      ((Size.parameter 0).add (.index 1)).mul ((Size.parameter 1).add (.literal 3))].all
    (fun size => (counted size).1 == some (counted size).2) = true := by
  kernel_rfl

-- Otherwise it is at least the value: a sum has the position zero, and a table is its greatest
-- entry.
example : [Size.sum ((Size.index 0).mul (.index 1)) (.parameter 1),
      .sum (.two (.index 0)) ((Size.index 0).add (.literal 2)),
      .select [3, 9, 4] (.index 0)].map counted =
    [(some 22, 20), (some 16, 15), (some 9, 4)] := by
  kernel_rfl

end QuodTests.Frontend.Magnitude
