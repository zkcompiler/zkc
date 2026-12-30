module

import Quod.Frontend.File
import QuodTests.Description.Sumcheck
import QuodTests.Support.GivenVocabulary
import QuodTests.Support.KernelRfl
import QuodTests.Support.SourceText

/-!
# Tests of relations in a text

The code of a relation is compared with one written by hand: its two parameters, and what the ports
and the static naturals of the protocol stand for. Then each rule on relations has a text that
breaks it.
-/

namespace QuodTests.Frontend.Relations

open Quod.Datum Quod.Frontend

/-- The vocabulary of the tests: a field and one operation. -/
def vocabulary : Vocabulary :=
  { Description.Sumcheck.vocabulary with
    operations := [⟨.declared key% "hash", ⟨0, [.data]⟩, [.parameter 0 []],
      .primitive key% "field"⟩] }

def field : Ty := .primitive key% "field"

/-- The relations of a text: the protocol, the names, the signature and the body. -/
def relations (text : List Nat) :
    Option (List (Key × Key × List Key × Signature × Option Body)) :=
  valueOf (·.relations.map fun made => (made.protocol, made.definition.name,
      made.definition.naturals, made.definition.signature, made.definition.code.map (·.body)))
    (readBeside vocabulary ((characters% "module m\n") ++ text))

/-- One more than the static natural. -/
def next : Size := (Size.parameter 0).add (.literal 1)

/-! ## The claim and the witness -/

-- Several ports of one holder are the parts of one value, in the order of the head.
example : relations (characters% "protocol t<n: nat> roles(P, public V)(
        a: field @all, x: index<n + 1> @P, b: field @(P, V), y: index<n + 1> @P):
    c <- draw field from V to P
relation R of t: a == b and x == y") =
    some [(key% "t", key% "R", [key% "n"],
      ⟨1, [.tuple [field, field], .tuple [.bounded next,
        .bounded next]], .bool, ⟨[], []⟩⟩,
      some (.mk [
        .compute field (.project 1 0),
        .compute field (.project 2 1),
        .compute .bool (.function Core.dataEq.key ⟨[], [field]⟩ [1, 0]),
        .branch .bool .boolean 0 [
          .mk [] 0,
          .mk [
            .compute (.bounded next) (.project 3 0),
            .compute (.bounded next) (.project 4 1),
            .compute .bool
              (.function Core.dataEq.key ⟨[], [.bounded next]⟩ [1, 0])] 0]] 0))] := by
  kernel_rfl

-- One port is the value itself, and what has no port is the empty tuple.
example : relations (characters% "protocol t roles(public V, P)(x: bool @P):
    c <- draw field from V to P
relation R of t: x") =
    some [(key% "t", key% "R", [], ⟨0, [.tuple [], .bool], .bool, ⟨[], []⟩⟩, some (.mk [] 0))] := by
  kernel_rfl

-- A static natural of the protocol is a value of the relation, and a definition is called.
example : relations (characters% "def same(a: nat, b: nat) -> bool: a == b
protocol t<n: nat> roles(P, public V)(a: nat @all):
    c <- draw field from V to P
relation R of t:
    top = n
    return same(a, top)") =
    some [(key% "t", key% "R", [key% "n"], ⟨1, [.nat, .tuple []], .bool, ⟨[], []⟩⟩,
      some (.mk [.compute .nat (.natural (.parameter 0)), .call .bool 0 [] [2, 0]] 0))] := by
  kernel_rfl

-- What is linked holds the definition that is called, and `pub` is kept.
example : valueOf (·.relations.map fun made =>
      (made.definition.exported, made.definition.calls, made.definition.linked.isSome))
    (readBeside vocabulary (characters% "module m
def yes(a: bool) -> bool: a
def far(a: bool) -> bool = given
protocol t roles(P, public V)(a: bool @all):
    c <- draw field from V to P
pub relation R of t: yes(a)
relation S of t: far(a)")) =
    some [(true, [key% "yes"], true), (false, [key% "far"], false)] := by kernel_rfl

/-! ## Refused -/

/-- Whether a module with these lines is refused where the mark stands. -/
def refused (stage : Stage) (rule : Rule) (marked : List Nat) : Bool :=
  refusedBeside vocabulary stage rule marked

/-- A protocol before a last declaration. -/
def after (last : List Nat) : List Nat := (characters% "protocol t<n: nat> roles(P, public V)(
        a: bool @all, x: field @P):
    c <- draw field from V to P
") ++ last

example : refused .name (.unknown .protocol) (after (characters% "relation R of ¶s: a")) := by
  kernel_rfl

-- A relation is a truth value, of the names of its protocol, and asks nothing.
example : refused .type .gives (after (characters% "relation R of t: ¶x")) := by kernel_rfl

example : refused .name (.unknown .value) (after (characters% "relation R of t: ¶c == x")) := by
  kernel_rfl

example : refused .protocol .relationAsks (after (characters% "relation ¶R of t:
    h <- ask hash<field>(x)
    return h == x")) := by kernel_rfl

-- A relation is checked as code that runs is, so it calls no function that nothing implements.
example : refusedBeside ⟨[⟨key% "field", true⟩],
    [⟨key% "field.log", ⟨0, []⟩, [field], field, false, true⟩], [], []⟩
    .type .statementsAlone (after (characters% "relation R of t:
    return ¶field::log(x) == x")) = true := by kernel_rfl

-- One role beside a public verifier that is given nothing alone.
example : refused .protocol .related (characters% "protocol t roles(P, Q, public V)(a: bool @all):
    c <- draw field from V to all
relation R of ¶t: a") := by kernel_rfl

example : refused .protocol .related (characters% "protocol t roles(P, Q)(a: bool @all):
    b <- send a from P to Q
relation R of ¶t: a") := by kernel_rfl

example : refused .protocol .related (characters% "protocol t roles(P, public V)(a: bool @V):
    c <- draw field from V to P
relation R of ¶t: true") := by kernel_rfl

-- The names of the protocol are in the scope of the relation, so nothing else has them.
example : refused .name (.inScope key% "x") (after (characters% "def x(b: bool) -> bool: b
relation R of ¶t: a")) := by kernel_rfl

example : refused .name (.inScope key% "n") (after (characters% "def n(b: bool) -> bool: b
relation R of ¶t: a")) := by kernel_rfl

example : refused .name (.inScope key% "x") (after (characters% "relation x of ¶t: a")) := by
  kernel_rfl

example : refused .name .used (after (characters% "relation ¶t of t: a")) := by kernel_rfl

example : refused .name .used (after (characters% "relation R of t: a
def ¶R(b: bool) -> bool: b")) := by kernel_rfl

-- A relation is no function.
example : refused .name (.unknown .function) (after (characters% "relation R of t: a
relation S of t: ¶R(a, x)")) := by kernel_rfl

example : refused .tree (.expected (.name key% "of"))
    (after (characters% "relation R ¶for t: a")) := by kernel_rfl

-- The naturals are those of the protocol, and the body stands in the text.
example : refused .tree (.expected (.name key% "of"))
    (after (characters% "relation R¶<n: nat> of t: a")) := by kernel_rfl

example : refused .tree (.expected (.symbol key% ":"))
    (after (characters% "relation R of t ¶= given")) := by kernel_rfl

end QuodTests.Frontend.Relations
