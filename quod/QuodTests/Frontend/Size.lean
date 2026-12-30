module

import Quod.Frontend.File
import QuodTests.Description.Sumcheck
import QuodTests.Support.GivenVocabulary
import QuodTests.Support.KernelRfl
import QuodTests.Support.SourceText

/-!
# Tests of the sizes and the types of a text

A type in the head of a definition is compared with the datum, whose sizes are written with the
datum's own operations. Two texts of one size give one datum. The kernel decides each comparison.
-/

namespace QuodTests.Frontend.Size

open Quod.Datum Quod.Frontend

/-- The vocabulary of the tests: a field, and a kind of oracle message. -/
abbrev vocabulary : Vocabulary := Description.Sumcheck.vocabulary

/-- The type that a text writes, over the static naturals `n`, `k` and `m`, in a module that names
the types `Word` and `Halves`. -/
def typeRead (text : List Nat) : Except Refusal Ty := do
  let made ← readBeside vocabulary ((characters% "module m
type Word<k: nat> = [field; 2 ^ k]
type Halves<n: nat> = [Word<n - i> for i in 0..n]
def f<n: nat, k: nat, m: nat>(x: ") ++ text ++ characters% ") -> bool = given")
  match made.definitions.flatMap (·.signature.parameters) with
  | [type] => return type
  | _ => refuse ⟨0, 0⟩ .type

/-- The size that a text writes over `n`, `k` and `m`. -/
def sizeRead (text : List Nat) : Option Size :=
  match typeRead ((characters% "index<") ++ text ++ characters% ">") with
  | .ok (.bounded size) => some size
  | _ => none

/-- Whether two texts write one size. -/
def oneSize (first second : List Nat) : Bool :=
  match sizeRead first, sizeRead second with
  | some first, some second => first = second
  | _, _ => false

/-- Whether two texts write one type. -/
def oneType (first second : List Nat) : Bool :=
  match typeRead first, typeRead second with
  | .ok first, .ok second => first = second
  | _, _ => false

abbrev n : Size := .parameter 0
abbrev k : Size := .parameter 1
abbrev m : Size := .parameter 2

/-! ## Sizes -/

example : sizeRead (characters% "2 ^ (k + 1) * n + 3") =
    some (((Size.two (k.add (.literal 1))).mul n).add (.literal 3)) := by kernel_rfl

example : oneSize (characters% "2 ^ (k + 1)") (characters% "2 * 2 ^ k") := by kernel_rfl

example : oneSize (characters% "2 ^ k * 2 ^ n") (characters% "2 ^ (n + k)") := by kernel_rfl

example : oneSize (characters% "(m + 1) * n") (characters% "n + n * m") := by kernel_rfl

example : oneSize (characters% "m * (n + 1) - m") (characters% "m * n") := by kernel_rfl

example : oneSize (characters% "n + k - (k + n)") (characters% "0") := by kernel_rfl

example : oneSize (characters% "3 * n - n") (characters% "2 * n") := by kernel_rfl

example : oneSize (characters% "n - (k - k)") (characters% "n") := by kernel_rfl

example : oneSize (characters% "2 ^ k + n") (characters% "2 ^ n + k") = false := by kernel_rfl

/-! ## Sizes over the index of a repetition

In an item of `[t for i in 0..n]` the innermost public natural is `i` and the next is the number of
items after it, so `n - i` is that number and one more. -/

/-- The type of the item of a family that a text writes. -/
def itemRead (text : List Nat) : Option Ty :=
  match typeRead text with
  | .ok (.sequence item _) => some item
  | _ => none

example : itemRead (characters% "[index<n - i> for i in 0..n]") =
    some (.bounded ((Size.index 1).add (.literal 1))) := by kernel_rfl

example : itemRead (characters% "[index<n - i - 1> for i in 0..n]") =
    some (.bounded (.index 1)) := by
  kernel_rfl

example : oneType (characters% "[index<2 ^ (n - i)> for i in 0..n]")
    (characters% "[index<2 * 2 ^ (n - i - 1)> for i in 0..n]") := by kernel_rfl

example : itemRead (characters% "[index<i + (n - i)> for i in 0..n]") = some (.bounded n) := by
  kernel_rfl

example : oneType (characters% "[index<n - (i + 1)> for i in 0..n]")
    (characters% "[index<n - i - 1> for i in 0..n]") := by kernel_rfl

example : itemRead (characters% "[index<i * k + (n - i) * k - n * k + m> for i in 0..n]") =
    some (.bounded m) := by kernel_rfl

-- Two repetitions: each index with its own bound.
example : itemRead (characters% "[[index<(n - i) * (k - j)> for j in 0..k] for i in 0..n]") =
    some (.sequence (.bounded (((Size.index 3).add (.literal 1)).mul
      ((Size.index 1).add (.literal 1)))) k) := by kernel_rfl

/-! ## Types -/

example : valueOf id (typeRead (characters% "(bool, nat, bytes, field, (), (index<4>,))")) =
    some (.tuple [.bool, .nat, .bytes, .primitive key% "field", .tuple [],
      .tuple [.bounded (.literal 4)]]) := by kernel_rfl

example : valueOf id (typeRead (characters% "Oracle<codeword<2 ^ n, field>>")) =
    some (.handle key% "codeword" [.two n] [.primitive key% "field"]) := by kernel_rfl

-- A name of a type is the type that it names, at the sizes of the use.
example : oneType (characters% "Word<n + 1>")
    (characters% "[field; 2 * 2 ^ n]") := by kernel_rfl

example : oneType (characters% "Halves<k>")
    (characters% "[[field; 2 ^ (k - i)] for i in 0..k]") := by kernel_rfl

-- Also under a repetition of the use.
example : oneType (characters% "[Word<n - i> for i in 0..n]")
    (characters% "[[field; 2 ^ (n - j)] for j in 0..n]") := by kernel_rfl

/-! ## What is refused -/

/-- Whether a module with these lines is refused where the mark stands. -/
def refused (stage : Stage) (rule : Rule) (marked : List Nat) : Bool :=
  refusedBeside vocabulary stage rule marked

/-! ### Sizes -/

-- The parameter may be zero.
example : refused .size .difference
    (characters% "type T<n: nat, k: nat> = index<¶n - 1 + k>") := by kernel_rfl

example : refused .size .difference
    (characters% "type T<n: nat, k: nat> = [index<¶n - i - 2> for i in 0..n]") := by kernel_rfl

example : refused .size .difference
    (characters% "type T<n: nat, k: nat> = [index<¶i - n + k> for i in 0..n]") := by kernel_rfl

-- Each difference is a natural by itself, whatever is added to it or multiplied with it.
example : refused .size .difference
    (characters% "type T<n: nat, k: nat> = index<¶n - 1 + 1>") := by kernel_rfl

example : refused .size .difference
    (characters% "type T<n: nat, k: nat> = [index<¶n - 1 - i> for i in 0..n]") := by kernel_rfl

example : refused .size .difference
    (characters% "type T<n: nat, k: nat> = index<(¶0 - 1) * (0 - 1)>") := by kernel_rfl

example : refused .size .difference
    (characters% "type T<n: nat, k: nat> = [index<¶(n - i) * k - n * k + i * k + 1> for i in 0..n]")
      := by kernel_rfl

-- A power is of a number that is known.
example : refused .size .difference
    (characters% "type T<n: nat, k: nat> = index<2 ^ (¶n - k)>") := by kernel_rfl

example : refused .size .difference
    (characters% "type T<n: nat, k: nat> = index<(¶n - k) ^ 2>") := by kernel_rfl

example : refused .size .base
    (characters% "type T<n: nat, k: nat> = index<¶4 ^ k + n>") := by kernel_rfl

example : refused .size .base
    (characters% "type T<n: nat, k: nat> = index<¶n ^ k>") := by kernel_rfl

example : refused .size .size
    (characters% "type T<n: nat, k: nat> = index<n ¶== k>") := by kernel_rfl

example : refused .size .size (characters% "type T<n: nat, k: nat> = index<¶true>") := by kernel_rfl

example : refused .size .size
    (characters% "type T<n: nat, k: nat> = index<n + ¶(n, k)>") := by kernel_rfl

example : refused .size .size (characters% "type T<n: nat, k: nat> = index<¶f(n)>") := by kernel_rfl

example : refused .name (.unknown .natural)
    (characters% "type T<n: nat, k: nat> = index<n + ¶j>") := by kernel_rfl

-- The index of a repetition is in scope in its item, and not in its length.
example : refused .name (.unknown .natural)
    (characters% "type T<n: nat, k: nat> = [index<n + k> for i in 0..¶i]") := by kernel_rfl

/-! ### Types -/

example : refused .name (.unknown .type) (characters% "type T = ¶Word") := by kernel_rfl

-- A declaration speaks of those before it.
example : refused .name (.unknown .type)
    (characters% "type T = [¶S; 2]\ntype S = bool") := by kernel_rfl

example : refused .name (.unknown .type) (characters% "type T = ¶T") := by kernel_rfl

example : refused .type .type (characters% "type T = ¶3") := by kernel_rfl

example : refused .type .type (characters% "type T = (bool, ¶[bool, bool])") := by kernel_rfl

example : refused .type .type (characters% "type T = ¶if true then bool else nat") := by kernel_rfl

example : refused .type (.statics 0) (characters% "type T<n: nat> = ¶bool<n>") := by kernel_rfl

example : refused .type (.statics 0) (characters% "type T<n: nat> = ¶field<n>") := by kernel_rfl

example : refused .type (.statics 1) (characters% "type T = ¶index") := by kernel_rfl

example : refused .type (.statics 1) (characters% "type T<n: nat> = ¶index<n, n>") := by kernel_rfl

example : refused .type (.statics 1)
    (characters% "type S<n: nat> = index<n>\ntype T = ¶S") := by kernel_rfl

example : refused .type (.statics 0)
    (characters% "type S = bool\ntype T<n: nat> = ¶S<n>") := by kernel_rfl

example : refused .type .kind (characters% "type T = ¶Oracle") := by kernel_rfl

example : refused .type .kind
    (characters% "type T = ¶Oracle<codeword<2, field>, bool>") := by kernel_rfl

example : refused .type .kind (characters% "type T = ¶Oracle<3>") := by kernel_rfl

example : refused .name (.unknown .kind)
    (characters% "type T = Oracle<¶vector<2>>") := by kernel_rfl

example : refused .type (.statics 2) (characters% "type T = Oracle<¶codeword<2>>") := by kernel_rfl

-- A static natural that makes no difference would be written for nothing.
example : refused .type .constant
    (characters% "type T<n: nat, ¶k: nat> = index<n>") := by kernel_rfl

example : refused .type .constant
    (characters% "type T<n: nat, ¶k: nat> = index<n + k - k>") := by kernel_rfl

/-! ### Names of declarations -/

example : refused .name .used (characters% "type T = bool\ntype ¶T = nat") := by kernel_rfl

example : refused .name .used (characters% "type T = bool\ndef ¶T() -> bool: true") := by kernel_rfl

-- The names of a unit, and of the language's own operations.
example : refused .name .used (characters% "type ¶field = bool") := by kernel_rfl

example : refused .name .used (characters% "type ¶codeword = bool") := by kernel_rfl

example : refused .name .used (characters% "def ¶coin() -> bool: true") := by kernel_rfl

/-! ### A name stands for one thing -/

example : refused .name .used
    (characters% "type T<n: nat, k: nat> = [index<n + k> for ¶n in 0..k]") := by kernel_rfl

example : refused .name .used
    (characters% "type S = bool\ntype T = [bool for ¶S in 0..2]") := by kernel_rfl

example : refused .name .used
    (characters% "type S = bool\ntype T<¶S: nat> = index<S>") := by kernel_rfl

example : refused .name .used (characters% "type T<¶T: nat> = index<T>") := by kernel_rfl

example : refused .name .used
    (characters% "type T<n: nat, ¶codeword: nat> = index<n + codeword>") := by kernel_rfl

end QuodTests.Frontend.Size
