module

public import Quod.Datum.Equality
public import Quod.Frontend.Beside
public import QuodTests.Frontend.Units
public import QuodTests.Support.SourceText
import QuodTests.Support.KernelRfl

/-!
# Tests of a value that is written beside a text

An expression has beside a text the code of a definition with this expression as its body, which
stands after the last declaration. The kernel compares the two at some expressions, and the laws
are read at one. Then each rule on such a value has an expression that breaks it, at a place in the
expression.
-/

namespace QuodTests.Frontend.Beside

open Quod.Datum Quod.Frontend

@[expose] public section

/-- A unit with one operation, which takes a natural and gives one, and with a sum of naturals, for
which `+` stands. -/
def line : UnitData :=
  let declared : Vocabulary :=
    ⟨[], [⟨key% "line.sum", ⟨0, []⟩, [.nat, .nat], .nat, false, false⟩],
      [⟨.declared key% "line.hash", ⟨0, []⟩, [.nat], .nat⟩], []⟩
  ⟨⟨key% "line", 1⟩, declared, declared⟩

/-- The records beside the text: that of the unit, with its operator. -/
def records : List UnitRecord := [Units.record line [(.plus, key% "line.sum")]]

/-- Definitions with a body that asks nothing, one that asks, one that is given, and one that calls
it. -/
def text : List Nat := characters% "module m
use line 1
type Pair = (nat, nat)
def twice(x: nat) -> nat: nat::add(x, x)
def second(p: Pair) -> nat: p.1
def first<n: nat>(xs: [nat; n + 1]) -> nat: xs[0]
def hashed(x: nat) -> nat asks (line::hash):
    y <- ask line::hash(x)
    return y
def left(x: nat) -> nat = given
def calls(x: nat) -> nat: left(x)
"

/-- The declarations of the text, with these lines after them. -/
def declared (last : List Nat := []) : Except Refusal Environment := do
  Environment.ofFile ⟨[], [], [], []⟩ [line] records (← parse (text ++ last))

/-- The code of an expression beside the text. -/
def beside (type : Ty) (value : List Nat) : Option Resolved :=
  valueOf id (declared.bind (·.value type value))

/-- What the last definition of the text with this line has. -/
def last {α : Type} (read : Definition → α) (line : List Nat) : Option α :=
  (valueOf (·.definitions.getLast?.map read) (declared line)).join

/-- Whether an expression has beside the text the code of the last definition of the text with this
line. -/
def isBody (type : Ty) (value line : List Nat) : Bool :=
  match beside type value, last (·.linked) line with
  | some code, some (some last) => code = last
  | _, _ => false

/-! ## A value is what the text would give for it -/

example : (beside .nat (characters% "3")).map (·.source.body) =
    some (.mk [.compute .nat (.natural (.literal 3))] 0) := by kernel_rfl

example : isBody .nat (characters% "3") (characters% "def v() -> nat: 3") = true := by kernel_rfl

-- Another value is another body.
example : isBody .nat (characters% "3") (characters% "def v() -> nat: 4") = false := by kernel_rfl

example : isBody (.tuple [.bool, .bytes]) (characters% "(true, \"\\x02 a\")")
    (characters% "def v() -> (bool, bytes): (true, \"\\x02 a\")") = true := by kernel_rfl

-- It calls the definitions of the text, and what they call goes with it.
example : isBody .nat (characters% "nat::add(twice(second((3, 4))), first<1>([5, 6]))")
    (characters% "def v() -> nat: nat::add(twice(second((3, 4))), first<1>([5, 6]))") = true := by
  kernel_rfl

example : isBody (.sequence .nat (.literal 2)) (characters% "[if true then 1 else 2, 3]")
    (characters% "def v() -> [nat; 2]: [if true then 1 else 2, 3]") = true := by kernel_rfl

-- An operator has the meaning that a unit of the text gives it.
example : isBody .nat (characters% "twice(1 + 2)") (characters% "def v() -> nat: twice(1 + 2)") =
    true := by kernel_rfl

-- Brackets nest at any depth, and inside them a line goes on.
example : isBody .nat (characters% "((((((((1))))))))") (characters% "def v() -> nat: 1") =
    true := by kernel_rfl

example : isBody .nat (characters% "nat::add(\n1,\n  2)")
    (characters% "def v() -> nat: nat::add(1, 2)") = true := by kernel_rfl

/-! ## The laws at one value -/

/-- `value_eq_last` read at the type `nat`, which a text writes `nat`: where the text goes on with
`def value() -> nat: e`, the code of `e` beside it is that of its last definition. -/
example {file : File} {environment after : Environment} {text : List Nat} {value : Exp}
    (said : Environment.ofFile ⟨[], [], [], []⟩ [line] records file = .ok environment)
    (free : environment.names.contains key% "value" = false)
    (tree : parseExpression text = .ok value)
    (goesOn : Environment.ofFile ⟨[], [], [], []⟩ [line] records { file with
      items := file.items ++ [.definition (value.definition
        (.use ⟨⟨1, 1⟩, key% "nat", false⟩ [] none))] } = .ok after) :
    ∃ last, after = { environment with definitions := environment.definitions ++ [last] } ∧
      environment.value .nat text = environment.alone text last := by
  obtain ⟨all, own⟩ := value_eq_last (result := .use ⟨⟨1, 1⟩, key% "nat", false⟩ [] none)
    said free tree (type := .nat) rfl
  rw [goesOn] at all
  cases made : define environment (value.definition (.use ⟨⟨1, 1⟩, key% "nat", false⟩ [] none))
  · rw [made] at all; nomatch all
  · rw [made] at all own; exact ⟨_, Except.ok.inj all, own⟩

-- The premise on the name: where the text declares `value`, it does not go on with another one,
-- and an expression has its code all the same.
example : (Environment.ofFile ⟨[], [], [], []⟩ [] [] =<< parse (characters% "module m
def value(x: nat) -> nat: x
def value() -> nat: value(3)")).toOption.isNone = true := by kernel_rfl

example : ((parse (characters% "module m\ndef value(x: nat) -> nat: x")).bind fun file => do
    (← Environment.ofFile ⟨[], [], [], []⟩ [] [] file).value .nat
      (characters% "value(3)")).toOption.isSome = true := by kernel_rfl

/-- `of_value` read at `twice(3)`: its code passes the check, takes nothing and asks nothing. -/
example : ∃ (environment : Environment) (whole : Resolved),
    environment.value .nat (characters% "twice(3)") = .ok whole ∧
      whole.checked environment.vocabulary = true ∧
        ∃ code slots, whole = .mk code 0 [] [] slots [] ∧
          code.signature = ⟨0, [], .nat, ⟨[], []⟩⟩ := by
  obtain ⟨file, tree, -⟩ := exists_of_valueOf (result := parse text) (read := (·.name.key))
    (value := key% "m") (by kernel_rfl)
  obtain ⟨environment, said, value⟩ := exists_of_valueOf
    (result := (parse text).bind (Environment.ofFile ⟨[], [], [], []⟩ [line] records))
    (read := fun made => (valueOf (fun _ => ()) (made.value .nat (characters% "twice(3)"))))
    (value := some ()) (by kernel_rfl)
  obtain ⟨whole, accepted, -⟩ := exists_of_valueOf value
  rw [tree] at said
  obtain ⟨hand, only⟩ := of_value (checked_of_ofFile said).1 accepted
  exact ⟨environment, whole, accepted, hand.checked, only⟩

/-- A definition of the text with the body `hashed(3)` has code that asks: it is no value. -/
example : last (·.signature.interface.keys) (characters% "def v() -> nat: hashed(3)") =
    some [.declared key% "line.hash"] := by kernel_rfl

/-- `tokens_of_parseExpression` read at one expression. -/
example {value : Exp} (accepted : parseExpression (characters% "f(3) // a comment") = .ok value) :
    value.tokens [.newline, .finish] = [.name key% "f", .symbol key% "(", .number 3,
      .symbol key% ")", .newline, .finish] := by
  have tokens := tokens_of_parseExpression accepted
  rw [show (tokensOf (characters% "f(3) // a comment")).map (·.map (·.tok)) =
    .ok [.name key% "f", .symbol key% "(", .number 3, .symbol key% ")", .newline, .finish] by
      kernel_rfl] at tokens
  exact (Except.ok.inj tokens).symm

/-! ## Refusals

The mark `¶` shows the place in the expression. -/

/-- Whether an expression is refused at this type where the mark stands. -/
def refused (stage : Stage) (rule : Rule) (type : Ty) (marked : List Nat) : Bool :=
  match declared.bind (·.value type (marked.filter (· != 182))) with
  | .ok _ => false
  | .error refusal =>
    refusal.stage = stage && refusal.rule = rule && some refusal.position = markedAt marked 1 1

-- The type is that of the value.
example : refused .type .gives .bool (characters% "¶3") := by kernel_rfl

example : refused .type .gives (.tuple [.nat]) (characters% "¶(3, 4)") := by kernel_rfl

-- No literal is an index. The function that makes one of a natural gives a variant, and no
-- expression opens it.
example : refused .type .gives (.bounded (.literal 3)) (characters% "¶2") := by kernel_rfl

example : refused .type .gives (.bounded (.literal 3)) (characters% "¶bounded::of<3>(2)") := by
  kernel_rfl

example : (beside (.variant [.tuple [], .bounded (.literal 3)])
    (characters% "bounded::of<3>(2)")).isSome = true := by kernel_rfl

-- A sequence that is written out has an item, and its items have one type.
example : refused .tree .expression (.sequence .nat (.literal 0)) (characters% "[¶]") := by
  kernel_rfl

example : refused .type .alike (.sequence (.sequence .nat (.literal 2)) (.literal 2))
    (characters% "[[1], ¶[1, 2]]") := by kernel_rfl

-- One expression, at the start of its line.
example : refused .text .indentation .nat (characters% " ¶3") := by kernel_rfl

example : refused .tree .noSuite .nat (characters% "    ¶3") := by kernel_rfl

example : refused .tree (.expected .newline) .nat (characters% "3 ¶4") := by kernel_rfl

example : refused .tree (.expected .finish) .nat (characters% "3\n¶4") := by kernel_rfl

example : refused .tree .expression .nat (characters% "¶") := by kernel_rfl

example : refused .tree .expression .nat (characters% "3 +¶") := by kernel_rfl

-- What is not declared, and a rule inside the expression.
example : refused .name (.unknown .value) .nat (characters% "twice(¶x)") := by kernel_rfl

example : refused .name (.unknown .function) .nat (characters% "¶thrice(3)") := by kernel_rfl

example : refused .type .operator .nat (characters% "3 ¶+ true") := by kernel_rfl

-- It asks nothing, and is computed with the code that the text gives. The place is that of the
-- first call that breaks the rule.
example : refused .code .valueAsks .nat (characters% "¶hashed(3)") := by kernel_rfl

example : refused .code .valueAsks .nat
    (characters% "nat::add(twice(1),\n  twice(¶hashed(hashed(3))))") := by kernel_rfl

example : refused .code .valueGiven .nat (characters% "¶left(3)") := by kernel_rfl

example : refused .code .valueGiven .nat (characters% "nat::add(¶calls(3), 1)") := by kernel_rfl

example : refused .code .valueGiven .nat (characters% "nat::add(hashed(3), ¶left(3))") := by
  kernel_rfl

end

end QuodTests.Frontend.Beside
