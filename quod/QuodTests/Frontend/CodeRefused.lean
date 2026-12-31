module

import Quod.Frontend.File
import QuodTests.Description.Sumcheck
import QuodTests.Support.GivenVocabulary
import QuodTests.Support.KernelRfl
import QuodTests.Support.SourceText

/-!
# Texts of definitions that are refused

Each text breaks one rule of the definitions, and the test gives the stage, the rule and, with the
mark `¶`, the place. The kernel decides each.
-/

namespace QuodTests.Frontend.CodeRefused

open Quod.Datum Quod.Frontend

/-- The vocabulary of the tests: a field, a kind of oracle message, and one operation. -/
def vocabulary : Vocabulary :=
  { Description.Sumcheck.vocabulary with
    operations := [⟨.declared key% "hash", ⟨0, [.data]⟩, [.parameter 0 []],
      .primitive key% "field"⟩] }

/-- Whether a module with these lines is refused where the mark stands. -/
def refused (stage : Stage) (rule : Rule) (marked : List Nat) : Bool :=
  refusedBeside vocabulary stage rule marked

/-- Whether a module with these lines is accepted. -/
def accepted (lines : List Nat) (vocabulary : Vocabulary := vocabulary) : Bool :=
  (valueOf (fun _ => ()) (readBeside vocabulary ((characters% "module m\n") ++ lines))).isSome

/-! ## Names -/

example : refused .name (.unknown .value)
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    return ¶y") := by kernel_rfl

-- A name of a loop is of that loop alone.
example : refused .name (.unknown .value)
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    mut y = x
    for i in 0..3:
        z = field::mul(y, y)
        y := z
    return ¶z") := by kernel_rfl

example : refused .name (.unknown .value)
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    mut y = x
    for i in 0..3:
        y := field::mul(y, y)
    n = ¶i
    return y") := by kernel_rfl

example : refused .name .used
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    ¶x = p.0
    return x") := by kernel_rfl

example : refused .tree .twice
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    (y, ¶y) = p
    return y") := by kernel_rfl

example : refused .name .used
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    mut y = x
    for ¶x in 0..3:
        y := field::mul(y, y)
    return y") := by kernel_rfl

example : refused .name .used
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    for i in 0..3 collect (¶x = y):
        y = xs[i]
    return x") := by kernel_rfl

example : refused .name .used (characters% "def f<n: nat>(¶n: field) -> field: n") := by kernel_rfl

example : refused .name .used (characters% "def f<n: nat>(x: field) -> field:
    ¶n = x
    return n") := by kernel_rfl

-- The name of a declaration, of a unit or of the text, is given to nothing else.
example : refused .name .used
    (characters% "def g(x: field) -> field = given\ndef f(¶g: field) -> field: g(g)") := by
  kernel_rfl

example : refused .name .used (characters% "def f(¶field: field) -> field: field") := by kernel_rfl

example : refused .name .used
    (characters% "type T = bool\ndef f<¶T: nat>(x: index<T>) -> index<T>: x") := by kernel_rfl

example : refused .name .used (characters% "def f(¶f: field) -> field: f") := by kernel_rfl

example : refused .name .used (characters% "def f(x: field, ¶coin: bool) -> bool = given") := by
  kernel_rfl

example : refused .name .used (characters% "def f(x: field) -> field:
    ¶hash = x
    return hash") := by kernel_rfl

example : refused .name .used (characters% "def f(xs: [field; 2]) -> [field; 2]:
    for ¶codeword in 0..2 collect (ys = y):
        y = xs[codeword]
    return ys") := by kernel_rfl

-- Also where a type is written among the values.
example : refused .name .used (characters% "def f(x: [field; 2]) -> bool:
    return data::eq<[field for ¶x in 0..2]>(x, x)") := by kernel_rfl

example : refused .name .used (characters% "def f(xs: [field; 2]) -> [field; 2]:
    mut ys = xs
    for i in 0..2 carry (ys: [field for ¶xs in 0..2]):
        ys := ys
    return ys") := by kernel_rfl

-- A second name that nothing reads would leave no trace.
example : refused .name .idle
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    ¶y = x
    return x") := by kernel_rfl

example : refused .name .idle
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    (y, ¶z) = p
    return y") := by kernel_rfl

example : refused .name .idle
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    ¶(_, _) = p
    return x") := by kernel_rfl

example : refused .name .idle
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    mut z = x
    for i in 0..3:
        ¶y = x
        z := field::mul(z, x)
    return z") := by kernel_rfl

example : refused .name .idle
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    mut ¶y = x
    y := field::mul(x, x)
    return y") := by kernel_rfl

example : refused .name .idle
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    mut y = field::mul(x, x)
    ¶y := x
    return x") := by kernel_rfl

example : refused .name .idle
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    mut y = field::mul(x, x)
    ¶y := (y)
    return y") := by kernel_rfl

example : refused .name .neverUpdated
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    mut ¶y = x
    return y") := by kernel_rfl

example : refused .name .neverUpdated
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    mut z = x
    for i in 0..3:
        mut ¶y = x
        z := field::mul(z, y)
    return z") := by kernel_rfl

example : refused .name .fixed
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    y = x
    ¶y := field::mul(x, x)
    return y") := by kernel_rfl

example : refused .name .fixed
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    ¶x := field::mul(x, x)
    return x") := by kernel_rfl

/-! ## Functions, definitions and operations -/

example : refused .name (.unknown .function)
    (characters% "def f(x: field, b: bool, p: (field, bool)) -> field: ¶field::div(x, x)") := by
  kernel_rfl

example : refused .name (.unknown .function)
    (characters% "def f(x: field, b: bool, p: (field, bool)) -> field: ¶f(x, b, p)") := by
  kernel_rfl

example : refused .name (.unknown .operation)
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    y <- ask ¶digest<field>(x)
    return y") := by kernel_rfl

-- What is no question is asked by no `ask`.
example : refused .name (.unknown .operation)
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    y <- ask ¶coin<field>(x)
    return y") := by kernel_rfl

example : refused .name (.unknown .function)
    (characters% "def f(x: field, b: bool, p: (field, bool)) -> field: ¶hash<field>(x)") := by
  kernel_rfl

example : refused .type (.statics 0)
    (characters% "def f(x: field, b: bool, p: (field, bool)) -> field: ¶field::mul<3>(x, x)") := by
  kernel_rfl

example : refused .type (.statics 1)
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    y <- ask ¶hash(x)
    return y") := by kernel_rfl

example : refused .type (.statics 1) (characters% "def g<n: nat>(x: index<n>) -> bool = given
def f(x: index<3>) -> bool: ¶g(x)") := by kernel_rfl

example : refused .type (.arguments 2)
    (characters% "def f(x: field, b: bool, p: (field, bool)) -> field: ¶field::mul(x)") := by
  kernel_rfl

example : refused .type (.arguments 1)
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    y <- ask ¶hash<field>(x, x)
    return y") := by kernel_rfl

example : refused .type .argument
    (characters% "def f(x: field, b: bool, p: (field, bool)) -> field: field::mul(x, ¶b)") := by
  kernel_rfl

example : refused .type .argument
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    y <- ask hash<bool>(¶x)
    return y") := by kernel_rfl

example : refused .type .argument (characters% "def g<n: nat>(x: index<n>) -> bool = given
def f(x: index<3>) -> bool: g<2>(¶x)") := by kernel_rfl

-- Two arguments, each in the place of the other.
example : refused .type .argument (characters% "def g(x: field, b: bool) -> bool = given
def f(x: field, b: bool) -> bool: g(¶b, x)") := by kernel_rfl

example : refused .type .value
    (characters% "def f(x: field, b: bool, p: (field, bool)) -> field: ¶x<3>") := by kernel_rfl

/-! ## Values -/

example : refused .type .value
    (characters% "def f(x: field, b: bool, p: (field, bool)) -> field: ¶[x; 3]") := by kernel_rfl

-- A string is bytes and nothing else: no number, no size and no type.
example : refused .type .alike (characters% "def f(n: nat) -> bool: n == ¶\"3\"") := by kernel_rfl

example : refused .size .size (characters% "def f(x: index<¶\"3\">) -> bool = given") := by
  kernel_rfl

example : refused .type .type (characters% "def f(x: ¶\"bool\") -> bool = given") := by kernel_rfl

example : refused .type .operator
    (characters% "def f(x: field, b: bool, p: (field, bool)) -> field: x ¶+ x") := by kernel_rfl

example : refused .type .operator
    (characters% "def f(x: field, b: bool, p: (field, bool)) -> nat: 1 ¶+ 2") := by kernel_rfl

example : refused .type .alike
    (characters% "def f(x: field, b: bool, p: (field, bool)) -> bool: x == ¶b") := by kernel_rfl

example : refused .type .alike
    (characters% "def f(x: field, b: bool, p: (field, bool)) -> [field; 2]: [x, ¶b]") := by
  kernel_rfl

example : refused .type .alike
    (characters% "def f(x: field, b: bool, p: (field, bool)) -> field: if b then x else ¶b") := by
  kernel_rfl

example : refused .type .truth
    (characters% "def f(x: field, b: bool, p: (field, bool)) -> bool: b and ¶x") := by kernel_rfl

example : refused .type .truth
    (characters% "def f(x: field, b: bool, p: (field, bool)) -> bool: ¶x or b") := by kernel_rfl

example : refused .type .truth
    (characters% "def f(x: field, b: bool, p: (field, bool)) -> bool: not ¶x") := by kernel_rfl

example : refused .type .truth
    (characters% "def f(x: field, b: bool, p: (field, bool)) -> field: if ¶x then x else x") := by
  kernel_rfl

example : refused .type .tuple
    (characters% "def f(x: field, b: bool, p: (field, bool)) -> field: x¶.0") := by kernel_rfl

example : refused .type (.parts 2)
    (characters% "def f(x: field, b: bool, p: (field, bool)) -> field: p¶.2") := by kernel_rfl

example : refused .type .tuple
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    ¶(y, z) = x
    return y") := by kernel_rfl

example : refused .type (.parts 2)
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    ¶(y, z, _) = p
    return y") := by kernel_rfl

example : refused .type .sequence
    (characters% "def f(x: field, b: bool, p: (field, bool)) -> field: x¶[0]") := by kernel_rfl

example : refused .size .below
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    return xs[¶3]") := by kernel_rfl

example : refused .size .below
    (characters% "def f<n: nat>(xs: [field; n]) -> field: xs[¶0]") := by kernel_rfl

example : refused .type .staticIndex
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    return xs[¶(0, 1)]") := by kernel_rfl

-- The item is read at a value by a function of a unit.
example : refused .type .staticIndex
    (characters% "def f(xs: [field; 3], i: nat) -> field: xs[¶i]") := by kernel_rfl

example : refused .type .gives
    (characters% "def f(x: field, b: bool, p: (field, bool)) -> field: ¶b") := by kernel_rfl

example : refused .type .gives
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    y = x
    return ¶(y, b)") := by kernel_rfl

/-! ## Loops -/

example : refused .code .notCarried
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    mut y = x
    z = x
    for i in 0..3 carry (¶z: field):
        y := field::mul(y, z)
    return y") := by kernel_rfl

example : refused .code .idleLoop
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    ¶for i in 0..3:
        y = field::mul(x, x)
    return x") := by kernel_rfl

example : refused .code .oneCollected
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    for i in 0..3 collect (ys = y, ¶zs = z):
        y = xs[i]
        z = xs[i]
    return x") := by kernel_rfl

example : refused .code .changing
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    mut ys = xs
    for i in 0..3 collect (zs = z):
        z = ¶ys[i]
        ys := [z, z, z]
    return ys[0]") := by kernel_rfl

example : refused .size .below
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    mut y = x
    for i in 0..4:
        y := xs[¶i]
    return y") := by kernel_rfl

example : refused .size .below
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    mut y = x
    for i in 0..3:
        y := xs[¶i + 1]
    return y") := by kernel_rfl

example : refused .name (.unknown .value)
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    for i in 0..3 collect (ys = ¶y):
        z = xs[i]
    return x") := by kernel_rfl

-- The state has one type between any two rounds.
example : refused .code .between
    (characters% "def next<k: nat>(x: index<k + 1>) -> index<k + 2> = given
def f(x: index<1>) -> index<5>:
    mut y = x
    for i in 0..3 carry (¶y: index<i + 2>):
        y := next<i + 1>(y)
    return y") := by kernel_rfl

example : refused .code .between
    (characters% "def same<k: nat>(x: index<k>) -> index<k> = given
def f(x: index<4>) -> index<1>:
    mut y = x
    for i in 0..3 carry (¶y: index<4 - i>):
        y := same<4 - i>(y)
    return y") := by kernel_rfl

example : refused .code .between
    (characters% "def next<k: nat>(x: index<k + 1>) -> index<k + 2> = given
def f(x: index<1>) -> index<1>:
    mut y = x
    ¶for i in 0..3:
        y := next<0>(y)
    return y") := by kernel_rfl

/-! ## What a definition holds -/

example : refused .code .noReturn
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    ¶y = field::mul(x, x)") := by kernel_rfl

example : refused .code .returnLast
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    ¶return x
    return x") := by kernel_rfl

example : refused .code .returnLast
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    mut y = x
    for i in 0..3:
        y := xs[i]
        ¶return y
    return y") := by kernel_rfl

example : refused .code .noRoles
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    y @¶P = field::mul(x, x)
    return y") := by kernel_rfl

example : refused .code .ofProtocol
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    ¶y <- send x to V
    return y") := by kernel_rfl

example : refused .code .ofProtocol
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    ¶y <- draw field from V to P
    return y") := by kernel_rfl

example : refused .code .ofProtocol
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    ¶guard @V b
    return x") := by kernel_rfl

example : refused .code .ofProtocol
    (characters% "def f(x: field, b: bool, xs: [field; 3], p: (field, bool)) -> field:
    ¶P:
        y <- sample field
    return x") := by kernel_rfl

example : refused .name .asks (characters% "def f(x: field) -> field asks (¶codeword::query):
    y <- ask hash<field>(x)
    return y") := by kernel_rfl

example : refused .name .asks
    (characters% "def ¶f(w: Oracle<codeword<2, field>>, at: index<2>) -> field asks (hash):
    x <- ask codeword::query<2, field>(w, at)
    y <- ask hash<field>(x)
    return y") := by kernel_rfl

example : refused .name (.unknown .operation)
    (characters% "def f(x: field) -> field asks (¶digest) = given") := by kernel_rfl

-- A unit that declares an operation under the name of a kind's query leaves the name with two
-- meanings.
example : refusedBeside { vocabulary with operations :=
      [⟨.declared key% "codeword.query", ⟨0, []⟩, [], .bool⟩] } .name .twoOperations
    (characters% "def f() -> bool:
    b <- ask ¶codeword::query()
    return b") := by kernel_rfl

/-! ## Types of a class

A declaration that takes a type says of which class the type is: that it shows by its form that it
has a value, that it is data, or that its values can be drawn. The type is refused where it stands,
and where the text writes none, the index or the operator that asks for it. -/

example : refused .type (.ofClass .any)
    (characters% "def f<n: nat>(xs: [index<n>; 4], i: index<4>) -> index<n>:
    return sequence::item<4, ¶index<n>>(xs, i)") := by kernel_rfl

example : refused .type (.ofClass .any)
    (characters% "def f<n: nat>(xs: [index<n>; 4]) -> index<n>:
    return xs¶[0]") := by kernel_rfl

example : refused .type (.ofClass .data)
    (characters% "def f<n: nat>(x: index<n>, y: index<n>) -> bool:
    return x ¶== y") := by kernel_rfl

example : refused .type (.ofClass .data)
    (characters% "def f(x: Oracle<codeword<2, field>>, y: Oracle<codeword<2, field>>) -> bool:
    return x ¶== y") := by kernel_rfl

-- The form of the type decides: this one has a value at every natural, the empty sequence at zero.
example : refused .type (.ofClass .data)
    (characters% "def f<n: nat>(x: [index<n>; n], y: [index<n>; n]) -> bool:
    return x ¶== y") := by kernel_rfl

example : refused .type (.ofClass .data)
    (characters% "def f(w: Oracle<codeword<2, field>>) -> field:
    y <- ask hash<¶Oracle<codeword<2, field>>>(w)
    return y") := by kernel_rfl

example : refused .type (.ofClass .data)
    (characters% "def f(w: Oracle<codeword<2, field>>, i: index<2>) -> field:
    y <- ask codeword::query<2, ¶Oracle<codeword<2, field>>>(w, i)
    return y") := by kernel_rfl

example : accepted (characters% "def f(w: Oracle<codeword<2, field>>, i: index<2>) -> field:
    x <- ask codeword::query<2, field>(w, i)
    y <- ask hash<field>(x)
    return y") := by kernel_rfl

-- The items of the messages of this kind are data, wherever the kind stands.
example : refused .type (.ofClass .data)
    (characters% "def f(w: Oracle<codeword<2, ¶Oracle<codeword<2, field>>>>) -> field = given") :=
  by kernel_rfl

example : refused .type (.ofClass .data)
    (characters% "type T = Oracle<codeword<2, ¶Oracle<codeword<2, field>>>>") := by kernel_rfl

example : accepted (characters% "type T = Oracle<codeword<2, [field; 2]>>
def f(w: Oracle<codeword<2, [field; 2]>>) -> field = given") := by kernel_rfl

example : refused .type (.ofClass .coin)
    (characters% "def f(x: bytes) -> bool:
    y = coin::decode<¶nat>(x)
    return true") := by kernel_rfl

example : accepted (characters% "def f(x: bytes) -> bool:
    y = coin::decode<field>(x)
    return true") := by kernel_rfl

/-- The vocabulary with a function of two types, the first of data and the second of a coin. -/
def paired : Vocabulary :=
  { vocabulary with functions := vocabulary.functions ++ [⟨key% "sequence.pairing",
      ⟨0, [⟨0, .data⟩, ⟨0, .coin⟩]⟩, [.parameter 0 [], .parameter 1 []], .bool, false, false⟩] }

-- Each type is asked for the class of its own place.
example : refusedBeside paired .type (.ofClass .data)
    (characters% "def f(w: Oracle<codeword<2, field>>, x: field) -> bool:
    return sequence::pairing<¶Oracle<codeword<2, field>>, field>(w, x)") := by kernel_rfl

example : refusedBeside paired .type (.ofClass .coin)
    (characters% "def f(x: nat, y: nat) -> bool:
    return sequence::pairing<nat, ¶nat>(x, y)") := by kernel_rfl

example : accepted (characters% "def f(x: nat, y: field) -> bool:
    return sequence::pairing<nat, field>(x, y)") paired := by kernel_rfl

-- With one more value the type is never empty. A loop gives the items of a sequence to its rounds,
-- and there the type of an item is not asked for a value.
example : accepted
    (characters% "def f<n: nat>(xs: [index<n + 1>; 4], i: index<4>) -> bool:
    return sequence::item<4, index<n + 1>>(xs, i) == xs[0]
def g<n: nat>(xs: [index<n>; 4]) -> [index<n>; 4]:
    for i in 0..4 collect (ys = y):
        y = xs[i]
    return ys") := by kernel_rfl

/-! ## The check of the datum

The code of each definition is checked at the end, at the vocabulary around the text. Here this
declares one type twice, which is no rule of the text. No units give such a vocabulary, so the
declarations of the text are read in it by themselves. -/

example : refusedIn (fun text => do
      declareAll { vocabulary := { vocabulary with types := vocabulary.types ++ vocabulary.types } }
        (← parse text).items)
    .code (.check (.order "types")) (characters% "def ¶f(x: field) -> field: x") := by
  kernel_rfl

end QuodTests.Frontend.CodeRefused
