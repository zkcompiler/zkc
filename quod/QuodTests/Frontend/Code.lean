module

import Quod.Frontend.File
import QuodTests.Description.Sumcheck
import QuodTests.Support.KernelRfl
import QuodTests.Support.SourceText

/-!
# Tests of the definitions of a text

What each form of a definition gives is compared with code that is written by hand, statement by
statement, and each rule has a text that breaks it. The kernel decides each comparison.
-/

namespace QuodTests.Frontend.Code

open Quod.Datum Quod.Frontend

abbrev field : Ty := .primitive key% "field"
abbrev unit : Ty := .tuple []

/-- A question of the tests: of data of any type, answered by an element of the field. -/
def hash : OperationDecl := ⟨.declared key% "hash", ⟨0, [.data]⟩, [.parameter 0 []], field⟩

/-- The vocabulary of the tests: a field, a kind of oracle message, and one operation. -/
def vocabulary : Vocabulary := { Description.Sumcheck.vocabulary with operations := [hash] }

/-- The last definition of a module with these lines. -/
def last (text : List Nat) : Option Definition :=
  match elaborate vocabulary ((characters% "module m\n") ++ text) with
  | .ok made => made.definitions.getLast?
  | .error _ => none

/-- The body of the last definition. -/
def body (text : List Nat) : Option Body := (last text).bind fun made => made.code.map (·.body)

/-- A function of the field. -/
def apply (name : Key) (arguments : List Nat) : Statement :=
  .compute field (.function name ⟨[], []⟩ arguments)

/-! ## Values -/

example : body (characters% "def f() -> (nat, bool): (3, true)") =
    some (.mk [.compute .nat (.natural (.literal 3)), .compute .bool (.boolean true),
      .compute (.tuple [.nat, .bool]) (.tuple [1, 0])] 0) := by kernel_rfl

-- A string is its bytes, and two strings that differ are two sequences of bytes.
example : body (characters% "def f(x: bytes) -> bytes: bytes::concat(\"\\x02 a\", x)") =
    some (.mk [.compute .bytes (.bytes ⟨#[2, 32, 97]⟩),
      .compute .bytes (.function Core.bytesConcat.key ⟨[], []⟩ [0, 1])] 0) := by kernel_rfl

example : body (characters% "def f(x: bytes) -> bool: x == \"\"") =
    some (.mk [.compute .bytes (.bytes ⟨#[]⟩),
      .compute .bool (.function Core.dataEq.key ⟨[], [.bytes]⟩ [1, 0])] 0) := by kernel_rfl

-- A static natural is a value of the type `nat`.
example : body (characters% "def f<n: nat, k: nat>() -> nat: k") =
    some (.mk [.compute .nat (.natural (.parameter 1))] 0) := by kernel_rfl

example : body (characters% "def f(x: field, y: field) -> [field; 3]: [y, x, y]") =
    some (.mk [.compute (.sequence field (.literal 3)) (.sequence [0, 1, 0])] 0) := by kernel_rfl

-- Operands are computed left to right.
example : body (characters% "def f(x: field, y: field) -> field:
    return field::mul(field::add(x, y), (field::sub(x, y)))") =
    some (.mk [apply key% "field.add" [1, 0], apply key% "field.sub" [2, 1],
      apply key% "field.mul" [1, 0]] 0) := by kernel_rfl

example : body (characters% "def f(x: field, y: field) -> bool: x == y") =
    some (.mk [.compute .bool (.function Core.dataEq.key ⟨[], [field]⟩ [1, 0])] 0) := by kernel_rfl

-- The second operand is computed only where the first does not decide.
example : body (characters% "def f(a: bool, x: field, y: field) -> bool: a and x == y") =
    some (.mk [.branch .bool .boolean 2 [.mk [] 2,
      .mk [.compute .bool (.function Core.dataEq.key ⟨[], [field]⟩ [1, 0])] 0]] 0) := by kernel_rfl

example : body (characters% "def f(a: bool, x: field, y: field) -> bool: a or x == y") =
    some (.mk [.branch .bool .boolean 2 [
      .mk [.compute .bool (.function Core.dataEq.key ⟨[], [field]⟩ [1, 0])] 0,
      .mk [] 2]] 0) := by kernel_rfl

example : body (characters% "def f(a: bool) -> bool: not a") =
    some (.mk [.branch .bool .boolean 0 [.mk [.compute .bool (.boolean true)] 0,
      .mk [.compute .bool (.boolean false)] 0]] 0) := by kernel_rfl

example : body (characters% "def f(a: bool, x: field) -> field:
    return if a then field::mul(x, x) else x") =
    some (.mk [.branch field .boolean 1 [.mk [] 0, .mk [apply key% "field.mul" [0, 0]] 0]] 0) := by
  kernel_rfl

/-! ## Names -/

-- A name for a value that has one makes no statement, and a part is computed where it is read.
example : body (characters% "def f(p: (field, (bool, field))) -> field:
    q = p
    (x, r) = q
    (_, y) = r
    return field::mul(field::mul(x, y), x)") =
    some (.mk [.compute field (.project 0 0),
      .compute (.tuple [.bool, field]) (.project 1 1), .compute field (.project 0 1),
      apply key% "field.mul" [2, 0],
      .compute field (.project 4 0), apply key% "field.mul" [1, 0]] 0) := by kernel_rfl

-- A named part that is written as an expression is computed once.
example : body (characters% "def f(p: (field, field)) -> field:
    x = p.0
    return field::mul(x, x)") =
    some (.mk [.compute field (.project 0 0), apply key% "field.mul" [0, 0]] 0) := by kernel_rfl

example : body (characters% "def f(x: field, y: field) -> field:
    mut z = x
    z := field::mul(z, y)
    z := field::add(z, y)
    return z") =
    some (.mk [apply key% "field.mul" [1, 0], apply key% "field.add" [0, 1]] 0) := by kernel_rfl

/-! ## Items at static naturals -/

example : body (characters% "def f<n: nat>(xs: [field; n + 2]) -> field: xs[1]") =
    some (.mk [.compute field
      (.function Core.sequenceGet.key ⟨[.literal 1, .parameter 0], [field]⟩ [0])] 0) := by
  kernel_rfl

-- The type of the item is the one at the index.
example : body (characters% "def f(xs: [[field; i + 1] for i in 0..4]) -> [field; 3]: xs[2]") =
    some (.mk [.compute (.sequence field (.literal 3)) (.function Core.sequenceGet.key
      ⟨[.literal 2, .literal 1], [.sequence field ((Size.index 0).add (.literal 1))]⟩ [0])] 0) := by
  kernel_rfl

/-! ## Questions, calls and slots -/

example : body (characters% "def f(x: field) -> field:
    a <- ask hash<field>(x)
    b <- ask hash<(field, nat)>((a, 2))
    return b") =
    some (.mk [.op field (.declared key% "hash") ⟨[], [field]⟩ [0],
      .compute .nat (.natural (.literal 2)),
      .compute (.tuple [field, .nat]) (.tuple [1, 0]),
      .op field (.declared key% "hash") ⟨[], [.tuple [field, .nat]]⟩ [0]] 0) := by kernel_rfl

/-- A text whose last definition calls two others and asks what they ask. -/
abbrev calling : List Nat := characters% "def one(x: field) -> field:
    y <- ask hash<field>(x)
    return y
def two<n: nat>(w: Oracle<codeword<n, field>>, at: index<n>) -> field:
    y <- ask codeword::query<n, field>(w, at)
    return y
def f(w: Oracle<codeword<2, field>>, at: index<2>) -> field:
    return field::mul(one(two<2>(w, at)), two<2>(w, at))"

-- Slots and operations are in the order of their first use.
example : body calling =
    some (.mk [.call field 0 [.literal 2] [1, 0], .call field 1 [] [0],
      .call field 0 [.literal 2] [3, 2], apply key% "field.mul" [1, 0]] 0) := by kernel_rfl

example : (last calling).map (·.signature.interface) =
    some ⟨[.ofKind key% "codeword" .query, .declared key% "hash"], []⟩ := by kernel_rfl

/-- The definitions of a module with these lines, by name. -/
def named (text : List Nat) (name : Key) : Option Definition :=
  match elaborate vocabulary ((characters% "module m\n") ++ text) with
  | .ok made => made.definitions.find? (·.name = name)
  | .error _ => none

-- Code in hand is the code with what its slots call.
example : (last calling).bind (·.linked) = (do
    let one ← (← named calling key% "one").code
    let two ← (← named calling key% "two").code
    let f ← (← named calling key% "f").code
    return .mk f 0 [] [] [(.mk two 0 [] [] [] [], []), (.mk one 0 [] [] [] [], [])] []) := by
  kernel_rfl

example : ((last calling).bind (·.linked)).isSome := by kernel_rfl

-- A definition whose body is elsewhere has a type and is called, and gives no code in hand.
example : (last (characters% "pub def g<n: nat>(x: index<n>) -> field asks (hash) = given")).map
      (fun made => (made.exported, made.signature, made.code)) =
    some (true, ⟨1, [.bounded (.parameter 0)], field, ⟨[.declared key% "hash"], []⟩⟩, none) := by
  kernel_rfl

example : (last (characters% "def g(x: field) -> field = given
def f(x: field) -> field: g(x)")).map (fun made => (made.exported, made.code.isSome, made.linked)) =
    some (false, true, none) := by kernel_rfl

/-! ## Loops -/

-- Two names are carried as a tuple, in the order in which they are declared. The index is a value.
example : body (characters% "def f(xs: [field; 3], y: field) -> field:
    mut a = y
    mut b = 0
    for i in 0..3:
        b := i
        a := field::mul(a, xs[i])
    return a") =
    some (.mk [
      .compute .nat (.natural (.literal 0)),
      .compute (.tuple [field, .nat]) (.tuple [1, 0]),
      .loop (.tuple [.tuple [field, .nat], .sequence unit (.literal 3)]) (.literal 3)
        (.tuple [field, .nat]) 0 [3] unit (.mk [
          .compute .nat (.natural (.index 0)),
          .compute field (.project 1 0),
          apply key% "field.mul" [0, 3],
          .compute (.tuple [field, .nat]) (.tuple [0, 2]),
          .compute unit (.tuple []),
          .compute (.tuple [.tuple [field, .nat], unit]) (.tuple [1, 0])] 0),
      .compute (.tuple [field, .nat]) (.project 0 0),
      .compute field (.project 0 0)] 0) := by kernel_rfl

-- A loop in a loop: the index of the outer one is two public naturals further out, and a part
-- that is read at a round is computed before the loop.
example : body (characters% "def f<n: nat>(p: ([field; n], bool)) -> [[(nat, field); n]; 2]:
    (xs, _) = p
    for i in 0..2 collect (rows = row):
        for j in 0..n collect (row = one):
            one = (i, xs[j])
    return rows") =
    some (.mk [
      .compute unit (.tuple []),
      .loop
        (.tuple [unit, .sequence (.sequence (.tuple [.nat, field]) (.parameter 0)) (.literal 2)])
        (.literal 2) unit 0 [] (.sequence (.tuple [.nat, field]) (.parameter 0)) (.mk [
          .compute unit (.tuple []),
          .compute (.sequence field (.parameter 0)) (.project 3 0),
          .loop (.tuple [unit, .sequence (.tuple [.nat, field]) (.parameter 0)])
            (.parameter 0) unit 1 [0] (.tuple [.nat, field]) (.mk [
              .compute .nat (.natural (.index 2)),
              .compute (.tuple [.nat, field]) (.tuple [0, 2]),
              .compute (.tuple [unit, .tuple [.nat, field]]) (.tuple [2, 0])] 0),
          .compute (.sequence (.tuple [.nat, field]) (.parameter 0)) (.project 0 1),
          .compute (.tuple [unit, .sequence (.tuple [.nat, field]) (.parameter 0)])
            (.tuple [4, 0])] 0),
      .compute (.sequence (.sequence (.tuple [.nat, field]) (.parameter 0)) (.literal 2))
        (.project 0 1)] 0) := by kernel_rfl

-- A type that is a static argument may depend on the round. Here `i` is the index of the loop.
example : body (characters% "def first<k: nat>() -> index<k + 1> = given
def f() -> [bool; 3]:
    for i in 0..3 collect (oks = ok):
        ok = data::eq<index<i + 1>>(first<i>(), first<i>())
    return oks") =
    some (let i : Size := .index 0
      let below : Ty := .bounded (i.add (.literal 1))
      .mk [
        .compute unit (.tuple []),
        .loop (.tuple [unit, .sequence .bool (.literal 3)]) (.literal 3) unit 0 [] .bool (.mk [
          .call below 0 [i] [],
          .call below 0 [i] [],
          .compute .bool (.function key% "data.eq" ⟨[], [below]⟩ [1, 0]),
          .compute (.tuple [unit, .bool]) (.tuple [3, 0])] 0),
        .compute (.sequence .bool (.literal 3)) (.project 0 1)] 0) := by kernel_rfl

example : body (characters% "def pair<k: nat>() -> [index<k + 1>; 2] = given
def widen<k: nat>(x: index<k + 1>) -> index<3> = given
def f() -> [index<3>; 3]:
    for i in 0..3 collect (all_of = one):
        two = sequence::get<0, 1, index<i + 1>>(pair<i>())
        one = widen<i>(two)
    return all_of") =
    some (let i : Size := .index 0
      -- The item of a sequence, and what is said of it, stand under two more public naturals.
      let item : Ty := .bounded ((Size.index 2).add (.literal 1))
      let three : Ty := .bounded (.literal 3)
      .mk [
        .compute unit (.tuple []),
        .loop (.tuple [unit, .sequence three (.literal 3)]) (.literal 3) unit 0 [] three (.mk [
          .call (.sequence item (.literal 2)) 0 [i] [],
          .compute (.bounded (i.add (.literal 1)))
            (.function key% "sequence.get" ⟨[.literal 0, .literal 1], [item]⟩ [0]),
          .call three 1 [i] [0],
          .compute (.tuple [unit, three]) (.tuple [3, 0])] 0),
        .compute (.sequence three (.literal 3)) (.project 0 1)] 0) := by kernel_rfl

-- The type of a carried name between two rounds is written where it depends on the round.
example : body (characters% "def next<k: nat>(x: index<k + 1>) -> index<k + 2> = given
def f(x: index<1>) -> index<4>:
    mut y = x
    for i in 0..3 carry (y: index<i + 1>):
        y := next<i>(y)
    return y") =
    some (let i : Size := .index 0
      let after : Ty := .bounded (i.add (.literal 2))
      .mk [
        .loop (.tuple [.bounded (.literal 4), .sequence unit (.literal 3)]) (.literal 3)
          (.bounded (i.add (.literal 1))) 0 [] unit (.mk [
            .call after 0 [i] [0],
            .compute unit (.tuple []),
            .compute (.tuple [after, unit]) (.tuple [1, 0])] 0),
        .compute (.bounded (.literal 4)) (.project 0 0)] 0) := by kernel_rfl

-- What `asks` lists is the interface, in the order of the list.
example : (last (characters% "def f(w: Oracle<codeword<2, field>>, at: index<2>) -> field asks (
        hash, codeword::query):
    y <- ask codeword::query<2, field>(w, at)
    z <- ask hash<field>(y)
    return z")).map (·.signature.interface.keys) =
    some [.declared key% "hash", .ofKind key% "codeword" .query] := by kernel_rfl

/-! ## What an accepted text gives is checked -/

/-- The code in hand of the definition at a place of a text that declares no kind of oracle
message. -/
def inHand (text : List Nat) (place : Nat) : Option Resolved :=
  (valueOf (fun made => (made.kinds, made.definitions)) (elaborate vocabulary text)).bind fun
    | ([], definitions) => (definitions[place]?).bind (·.linked)
    | _ => none

/-- `checked_of_elaborate` read at one text: code in hand that the text gives passes the check of
code in hand, and each item of it declares what the item mentions and nothing else. -/
theorem checked_of_inHand {text : List Nat} {place : Nat} {whole : Resolved}
    (found : inHand text place = some whole) :
    whole.checked vocabulary = true ∧ whole.least = whole := by
  unfold inHand at found
  cases accepted : elaborate vocabulary text with
  | error => rw [accepted] at found; nomatch found
  | ok made =>
    rw [accepted] at found
    obtain ⟨read, same, found⟩ := Option.bind_eq_some_iff.mp found
    split at found
    case h_2 => nomatch found
    obtain ⟨kinds, definitions⟩ := Prod.mk.inj (Option.some.inj same)
    subst definitions
    obtain ⟨definition, at_, linked⟩ := Option.bind_eq_some_iff.mp found
    rw [← vocabulary_of_elaborate_of_none accepted kinds]
    have holds := ((checked_of_elaborate accepted).definitions definition
      (List.mem_of_getElem? at_)).linked whole linked
    exact ⟨holds.checked, holds.least⟩

/-- A text of two definitions, the second of which calls the first. -/
abbrev twice : List Nat := characters% "module m
def square(x: field) -> field: field::mul(x, x)
def fourth(x: field) -> field: square(square(x))
"

/-- The code of `square`, by hand. -/
def square : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [field], field, ⟨[], []⟩⟩
  body := .mk [apply key% "field.mul" [0, 0]] 0

/-- The code of `fourth`, by hand, with that of `square` in its slot. -/
def fourth : Resolved :=
  .mk { square with
    slots := [square.signature]
    body := .mk [.call field 0 [] [0], .call field 0 [] [0]] 0 } 0 [] []
    [(.mk square 0 [] [] [] [], [])] []

example : fourth.least.checked vocabulary = true ∧ fourth.least.least = fourth.least :=
  checked_of_inHand (text := twice) (place := 1) (by kernel_rfl)

-- What a call stands for is checked beside the code: code whose slot has another signature than
-- what fills it is not in hand.
example : joins vocabulary fourth.source [(.mk square 0 [] [] [] [], [])] = true := by kernel_rfl

example : joins vocabulary fourth.source
    [(.mk { square with signature := ⟨0, [field], .bool, ⟨[], []⟩⟩ } 0 [] [] [] [], [])] =
      false := by kernel_rfl

example : joins vocabulary fourth.source [] = false := by kernel_rfl

/-! ## The names of a head are kept

A definition keeps its name, those of its static naturals and of its parameters, and the names of
what it calls, whether or not the text gives their code. -/

example : (last (characters% "def g(x: field) -> field = given
def h(x: field) -> field: x
def f<n: nat, k: nat>(x: field, at: (index<k>, index<n>)) -> field: h(g(h(x)))")).map
      (fun made => (made.name, made.naturals, made.parameters, made.calls, made.linked.isSome)) =
    some (key% "f", [key% "n", key% "k"], [key% "x", key% "at"], [key% "h", key% "g"], false) := by
  kernel_rfl

-- `pub` marks a type and a definition, and the module has its name.
example : valueOf (fun made => (made.name, made.types.map fun type => (type.name, type.exported),
      made.definitions.map fun found => (found.name, found.exported)))
    (elaborate vocabulary (characters% "module shapes
pub type A = bool
type B = nat
def f(a: A) -> A: a
pub def g(b: B) -> B = given
pub def h(b: B) -> B: b")) =
    some (key% "shapes", [(key% "A", true), (key% "B", false)],
      [(key% "f", false), (key% "g", true), (key% "h", true)]) := by kernel_rfl

end QuodTests.Frontend.Code
