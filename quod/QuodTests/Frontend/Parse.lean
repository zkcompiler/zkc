module

import Quod.Frontend.Parse
meta import Quod.Frontend.Refusal
import QuodTests.Support.KernelRfl
import QuodTests.Support.SourceText

/-!
# Tests of the tree of a text

A tree is compared with one written by hand, with its places, and the grouping of the operators
with the same text in brackets. Then each rule of the stage has a text that breaks it, with the
place at which it is refused. The kernel decides each comparison.
-/

namespace QuodTests.Frontend.Parse

open Quod.Datum Quod.Frontend

/-! ## A tree with its places -/

example :
    parse (characters% "module m
pub def f<n: nat>(x: [bool; n]) -> bool asks (tree::query):
    return x[0] == true
") =
      .ok ⟨⟨⟨1, 8⟩, key% "m", false⟩, [], [], [
        .definition {
          position := ⟨2, 1⟩
          exported := true
          name := ⟨⟨2, 9⟩, key% "f", false⟩
          naturals := [⟨⟨2, 11⟩, key% "n", false⟩]
          parameters := [
            ⟨⟨⟨2, 19⟩, key% "x", false⟩,
              .sequence ⟨2, 22⟩ (.use ⟨⟨2, 23⟩, key% "bool", false⟩ [] none)
                (.use ⟨⟨2, 29⟩, key% "n", false⟩ [] none)⟩]
          result := .use ⟨⟨2, 36⟩, key% "bool", false⟩ [] none
          asks := [⟨⟨2, 47⟩, key% "tree.query", true⟩]
          code := .suite [
            .result ⟨3, 5⟩
              (.binary .equal ⟨3, 17⟩
                (.item (.use ⟨⟨3, 12⟩, key% "x", false⟩ [] none) ⟨3, 13⟩ (.number ⟨3, 14⟩ 0))
                (.truth ⟨3, 20⟩ true))] }]⟩ := by
  kernel_rfl

/-! ## Every form of the language -/

/-- A text with every form of a declaration, a statement and an expression. -/
abbrev everyForm : List Nat := characters% "module every_form
use tree 2
use message::hash 1

kind entries = sequence::item<4, nat>
kind codeword<n: nat, k: nat> = sequence::item<2 ^ n, [bool; k]>

type Word<k: nat> = [bool; 2 ^ k]
pub type Claims<n: nat> = [Word<n - i> for i in 0..n]
type Pair = (group, bytes)
type Single = (index<4>,)

def given_elsewhere<n: nat, m: nat>(x: Word<n>, y: ()) -> [nat; m] asks (tree::query, hash) = given
def line() -> bool: not true == false or false and not (true)
def suite(a: nat, b: Pair) -> (nat, [nat; 2]):
    mut s = a
    (first, _) = b
    c <- ask hash<3>(first, ())
    for i in 0..4 carry (s: nat) collect (all_of = d):
        d = if a == s then f(i) else g<i, [nat; 2]>(s, c)
        s := s + d * 2 - 1
    return (s, [a, all_of[0]])

pub protocol Nothing<n: nat> roles(P, public V)() -> done: () @all:
    return ()

pub protocol Exchange<n: nat> roles(P, Q, public V)(x: field @(P, V), w: Word<n> @P) -> (
        y: field @all, z: field @P):
    r @P <- sample field
    (u, v) @(P, V) = x
    mut t @P = r
    a <- send (r, u) from P to all
    b <- send r from P privately to Q
    o <- send w to (Q, V) as oracle codeword<n, 2>
    (c, _) <- draw (field, field) from V to all
    P:
        k <- sample field
        e = k.0.1
        t := e
        h <- ask hash(t)
        mut q = h
        q := t
    () <- Nothing<n + 1>()
    d <- Exchange<n>(c, w) roles (P = P, Q = Q, V = V)
    guard @V check(c, d)
    guard @V:
        l <- ask tree::query(o, \"\\x00 a\")
        return l
    for i in 0..n:
        for j in 0..i:
            guard @V true
    return (x, t)

relation Line of Exchange: x == y
pub relation Suite of Exchange:
    z = x
    return z == y

scheme Plain of Exchange:
    relation = Line
    deployment = transcript(format = 0)
pub scheme Full of Exchange:
    relation = Suite
    deployment = line(purpose = \"a\\x0a\", format = 1):
        line = transport 1 (slot = 16, hash = \"sha2-256.mgf1\")
        entries = entries 1
    goal soundness <= (line::queries + n) * 17 / 16 / 2 ^ (n + 1)
    goal completeness <= 0
"

/-- The text is accepted, with its two units, its two kinds of oracle message and its thirteen other
declarations, so what follows is said of a tree. -/
example : valueOf (fun tree => (tree.uses.length, tree.kinds.length, tree.items.length))
    (parse everyForm) = some (2, 2, 13) := by kernel_rfl

/-- The tree of a text with every form holds every token of it. -/
example (tree : File) (accepted : parse everyForm = .ok tree) :
    (tokensOf everyForm).map (·.map (·.tok)) = .ok tree.tokens :=
  tokens_of_parse accepted

-- The comparison finds the first token that a tree does not hold.
example :
    firstUnread [⟨⟨1, 1⟩, .word key% "pub"⟩, ⟨⟨1, 5⟩, .name key% "a"⟩, ⟨⟨1, 7⟩, .name key% "b"⟩]
      [.word key% "pub", .name key% "b"] = some ⟨1, 5⟩ := by
  kernel_rfl

example :
    firstUnread [⟨⟨1, 1⟩, .word key% "pub"⟩, ⟨⟨1, 5⟩, .name key% "a"⟩] [.word key% "pub"] =
      some ⟨1, 5⟩ := by
  kernel_rfl

-- A text whose tree says something else than its tokens is refused at the first difference, and
-- one that needs a greater depth than it is given is refused and not cut short.
example : refusedAt .tree 1 8 .unread (do
    let tree ← parse (characters% "module other")
    confirmed (← tokensOf (characters% "module m")) tree.tokens tree) = true := by kernel_rfl

example : refusedAt .tree 2 11 .unread (do
    let tree ← parse (characters% "module m\ndef f(x: a) -> nat = given")
    confirmed (← tokensOf (characters% "module m\ndef f(x: a, y: b) -> nat = given"))
      tree.tokens tree) = true := by kernel_rfl

example : refusedAt .tree 2 10 .depth (do
    treeWithin 1 (← tokensOf (characters% "module m\ntype T = ((((bool))))"))) = true := by
  kernel_rfl

example : valueOf (·.items.length) (do
    treeWithin 40 (← tokensOf (characters% "module m\ntype T = ((((bool))))"))) = some 1 := by
  kernel_rfl

-- The end of the text is the end of its last line, and the end of a line stands before the
-- comment.
example : refusedAt .tree 2 14 .expression
    (parse (characters% "module m\ntype T = a ==\n\n// more\n")) = true := by kernel_rfl

example : refusedAt .tree 2 5 .newName
    (parse (characters% "module m\ntype // the name\n")) = true := by kernel_rfl

/-! ## How operators group -/

/-- The tokens of an expression with brackets around each operator and what it binds. -/
def grouped : Exp → List Tok → List Tok
  | .binary operator _ left right, rest =>
    .symbol key% "(" :: grouped left (operator.token :: grouped right (.symbol key% ")" :: rest))
  | .negation _ inner, rest =>
    .symbol key% "(" :: .word key% "not" :: grouped inner (.symbol key% ")" :: rest)
  | .choose _ condition yes no, rest =>
    .symbol key% "(" :: .word key% "if" :: grouped condition
      (.word key% "then" :: grouped yes
        (.word key% "else" :: grouped no (.symbol key% ")" :: rest)))
  | other, rest => other.tokens rest

/-- An expression, without the end of its line. -/
def read (text : List Nat) : Except Refusal (Exp × List Token) := do
  (expression 100).run (← tokensOf text)

/-- Whether a text groups as another text says with brackets. -/
def groupsAs (text bracketed : List Nat) : Bool :=
  match read text, tokensOf bracketed with
  | .ok (tree, [_, _]), .ok tokens =>
    grouped tree [.newline, .finish] = tokens.map (·.tok)
  | _, _ => false

example : groupsAs (characters% "a or b and c") (characters% "(a or (b and c))") = true := by
  kernel_rfl

example : groupsAs (characters% "a and b or c") (characters% "((a and b) or c)") = true := by
  kernel_rfl

example : groupsAs (characters% "a and b and c") (characters% "(a and (b and c))") = true := by
  kernel_rfl

example :
    groupsAs (characters% "not a == b and c") (characters% "((not (a == b)) and c)") = true := by
  kernel_rfl

example : groupsAs (characters% "a - b - c + d") (characters% "(((a - b) - c) + d)") = true := by
  kernel_rfl

example : groupsAs (characters% "a + b - c") (characters% "((a + b) - c)") = true := by kernel_rfl

example :
    groupsAs (characters% "a + b * 2 ^ n - 1 == c")
      (characters% "(((a + (b * (2 ^ n))) - 1) == c)") = true := by
  kernel_rfl

example : groupsAs (characters% "2 ^ 2 ^ n") (characters% "(2 ^ (2 ^ n))") = true := by kernel_rfl

example :
    groupsAs (characters% "a + b * c / d / 2 ^ e * f")
      (characters% "(a + ((((b * c) / d) / (2 ^ e)) * f))") = true := by
  kernel_rfl

example : groupsAs (characters% "a == (not b)") (characters% "(a == (not b))") = true := by
  kernel_rfl

-- A string is an operand, as a number is.
example : groupsAs (characters% "a == \"\\x02\" and b") (characters% "((a == \"\\x02\") and b)") =
    true := by kernel_rfl

example : refusedAt .tree 1 6 .expression (read (characters% "a == not b")) = true := by kernel_rfl

example :
    groupsAs (characters% "if a then b else c + d") (characters% "(if a then b else (c + d))") =
      true := by
  kernel_rfl

-- Another grouping is another tree.
example : groupsAs (characters% "a - b - c") (characters% "(a - (b - c))") = false := by
  kernel_rfl

/-! ## Texts that have no tree -/

example : refusedAt .tree 1 1 (.expected (.word key% "module"))
    (parse (characters% "def f() -> bool: true")) = true := by kernel_rfl

example : refusedAt .tree 1 10 (.expected .newline) (parse (characters% "module m n")) = true := by
  kernel_rfl

-- A module has a name of its own.
example : refusedAt .tree 1 8 .newName (parse (characters% "module a::b")) = true := by kernel_rfl

/-- Whether a module with these lines is refused where the mark stands. -/
def refused (rule : Rule) (marked : List Nat) : Bool := refusedIn parse .tree rule marked

/-- The same for lines after the head of a definition. The first of them is indented. -/
def refusedInDef (rule : Rule) (marked : List Nat) : Bool :=
  refused rule ((characters% "def f() -> bool:\n    ") ++ marked)

/-- The same for lines after the head of a protocol. The first of them is indented. -/
def refusedInProtocol (rule : Rule) (marked : List Nat) : Bool :=
  refused rule ((characters% "protocol S roles(P, public V)():\n    ") ++ marked)

/-- The same for lines in the block of a role of a protocol. The first of them is indented. -/
def refusedInBlock (rule : Rule) (marked : List Nat) : Bool :=
  refusedInProtocol rule ((characters% "P:\n        ") ++ marked)

/-! ### Declarations -/

example : refused .declaration (characters% "¶x = 1") := by kernel_rfl

example : refused .declaration (characters% "pub ¶x = 1") := by kernel_rfl

-- The name of a unit's declaration, a name of the language and a word are no new names.
example : refused .newName (characters% "type ¶a::b = bool") := by kernel_rfl

example : refused .newName (characters% "type ¶bool = nat") := by kernel_rfl

example : refused .newName (characters% "def ¶return() -> bool: true") := by kernel_rfl

example : refused .newName (characters% "type T<n: nat, ¶index: nat> = bool") := by kernel_rfl

-- A static parameter is a natural, and brackets are written where there is one.
example : refused (.expected (.name key% "nat"))
    (characters% "type T<n: ¶bool> = bool") := by kernel_rfl

example : refused .newName (characters% "type T<¶> = bool") := by kernel_rfl

example : refused (.commaOr key% ">")
    (characters% "type T<n: nat¶; m: nat> = bool") := by kernel_rfl

-- One name stands once in a list of new names.
example : refused .twice (characters% "type T<n: nat, ¶n: nat> = bool") := by kernel_rfl

example : refused .twice (characters% "def f(x: bool, ¶x: nat) -> bool: x") := by kernel_rfl

example : refused .twice
    (characters% "def f() -> bool asks (tree::query, ¶tree::query) = given") := by kernel_rfl

example : refused .twice
    (characters% "protocol S roles(P, public ¶P)():\n    return ()") := by kernel_rfl

example : refused .twice
    (characters% "protocol S roles(P, public V)(x: nat @P, ¶x: nat @P):\n    return ()") := by
  kernel_rfl

example : refused .twice
    (characters% "protocol S roles(P, public V)() -> (y: nat @P, ¶y: nat @P):\n    return ()") := by
  kernel_rfl

example : refused (.expected (.word key% "given"))
    (characters% "def f() -> bool = ¶true") := by kernel_rfl

-- A definition says the type of its result.
example : refused (.expected (.symbol key% "->")) (characters% "def f()¶: true") := by kernel_rfl

example : refused (.expected (.symbol key% ":"))
    (characters% "def f() -> bool ¶true") := by kernel_rfl

-- A suite has a line.
example : refused (.expected .indent)
    (characters% "def f() -> bool:\n¶def g() -> bool: true") := by kernel_rfl

example : refused (.expected .newline) (characters% "type T = bool ¶bool") := by kernel_rfl

example : refused (.expected .newline) (characters% "def f() -> bool: true ¶true") := by kernel_rfl

-- A protocol says its roles, and has one.
example : refused (.expected (.word key% "roles"))
    (characters% "protocol S¶(x: nat @P):\n    return ()") := by kernel_rfl

example : refused .newName (characters% "protocol S roles(¶)():\n    return ()") := by kernel_rfl

-- The type of a port is followed by who holds it.
example : refused (.expected (.symbol key% "@"))
    (characters% "protocol S roles(P, public V)(x: nat¶):\n    return ()") := by kernel_rfl

example : refused (.expected (.symbol key% "@"))
    (characters% "protocol S roles(P, public V)() -> y: nat¶:\n    return ()") := by kernel_rfl

-- A protocol that yields nothing writes no result.
example : refused .newName
    (characters% "protocol S roles(P, public V)() -> (¶):\n    return ()") := by kernel_rfl

-- `asks` names an operation.
example : refused .name (characters% "def f() -> bool asks (¶) = given") := by kernel_rfl

/-! ### Schemes -/

/-- The tree of a scheme with its places. -/
example :
    valueOf (·.items) (parse (characters% "module m
pub scheme S of P:
    relation = R
    deployment = line(format = 1):
        a = b 2 (c = \"d\")
    h = 3
    goal e <= f::g
")) =
      some [.scheme {
        position := ⟨2, 1⟩
        exported := true
        name := ⟨⟨2, 12⟩, key% "S", false⟩
        protocol := ⟨⟨2, 17⟩, key% "P", false⟩
        relation := ⟨⟨3, 16⟩, key% "R", false⟩
        deployment := {
          carrier := ⟨⟨4, 18⟩, key% "line", false⟩
          settings := [⟨⟨⟨4, 23⟩, key% "format", false⟩, .number 1⟩]
          uses := [{
            key := ⟨⟨5, 9⟩, key% "a", false⟩
            unit := ⟨⟨⟨5, 13⟩, key% "b", false⟩, 2⟩
            settings := [⟨⟨⟨5, 18⟩, key% "c", false⟩, .string [100]⟩] }] }
        parts := [⟨⟨⟨6, 5⟩, key% "h", false⟩, .number ⟨6, 9⟩ 3⟩]
        goals := [⟨⟨⟨7, 10⟩, key% "e", false⟩, .use ⟨⟨7, 15⟩, key% "f.g", true⟩ [] none⟩] }] := by
  kernel_rfl

example : refused .newName (characters% "scheme ¶a::b of P:") := by kernel_rfl

example : refused (.expected (.name key% "of")) (characters% "scheme S¶:\n    relation = R") := by
  kernel_rfl

example : refused (.expected (.symbol key% ":")) (characters% "scheme S of P¶\n") := by kernel_rfl

/-- The same for lines in the suite of a scheme. The first of them is indented. -/
def refusedInScheme (rule : Rule) (marked : List Nat) : Bool :=
  refused rule ((characters% "scheme S of P:\n    ") ++ marked)

-- A scheme names its relation, then its deployment, then its goals, the first two once.
example : refusedInScheme (.expected (.name key% "relation"))
    (characters% "¶deployment = line(format = 0)") := by kernel_rfl

example : refusedInScheme (.expected (.name key% "deployment"))
    (characters% "relation = R\n    ¶relation = R") := by kernel_rfl

example : refusedInScheme (.expected (.name key% "goal"))
    (characters% "relation = R\n    deployment = line(format = 0)\n    ¶deployment = 0") := by
  kernel_rfl

/-- The same for what stands after `deployment =`. -/
def refusedInDeployment (rule : Rule) (marked : List Nat) : Bool :=
  refusedInScheme rule ((characters% "relation = R\n    deployment = ") ++ marked)

-- A carrier has settings, and a setting is a number or a string.
example : refusedInDeployment .name (characters% "¶0") := by kernel_rfl

example : refusedInDeployment (.expected (.symbol key% "(")) (characters% "line¶\n") := by
  kernel_rfl

example : refusedInDeployment .name (characters% "line(¶)") := by kernel_rfl

example : refusedInDeployment (.expected (.symbol key% "=")) (characters% "line(format¶)") := by
  kernel_rfl

example : refusedInDeployment .settingValue (characters% "line(format = ¶n)") := by kernel_rfl

example : refusedInDeployment .settingValue (characters% "line(format = ¶(1))") := by kernel_rfl

example : refusedInDeployment (.expected (.symbol key% ":"))
    (characters% "line(format = 0) ¶+ 1") := by kernel_rfl

-- A use has a key of its own that is no path, a unit with its version, and one line.
example : refusedInDeployment .newName
    (characters% "line(format = 0):\n        ¶a::b = u 1") := by kernel_rfl

-- The key of a use is a new name, so it is no type of the language.
example : refusedInDeployment .newName
    (characters% "line(format = 0):\n        ¶nat = tree 1") := by kernel_rfl

example : refusedInDeployment (.expected (.symbol key% "="))
    (characters% "line(format = 0):\n        a¶(b = 1)") := by kernel_rfl

example : refusedInDeployment .version
    (characters% "line(format = 0):\n        a = u¶\n") := by kernel_rfl

example : refusedInDeployment .version
    (characters% "line(format = 0):\n        a = u ¶(b = 1)") := by kernel_rfl

example : refusedInDeployment .name
    (characters% "line(format = 0):\n        a = u 1 (¶)") := by kernel_rfl

example : refusedInDeployment (.expected .newline)
    (characters% "line(format = 0):\n        a = u 1 ¶b = u 1") := by kernel_rfl

-- A goal says its property and its bound.
example : refusedInDeployment (.expected (.symbol key% "<="))
    (characters% "line(format = 0)\n    goal soundness ¶= 1") := by kernel_rfl

example : refusedInDeployment .name (characters% "line(format = 0)\n    goal ¶<= 1") := by
  kernel_rfl

example : refusedInDeployment .expression
    (characters% "line(format = 0)\n    goal soundness <= ¶<=") := by kernel_rfl

/-! ### Where a suite starts

A suite starts after a line that ends with `:`. Where the `:` is left out, the text is refused at
the end of its line. Where the line before says all that it is to say, a line that is further in is
refused at its own start. -/

example : refused (.expected (.symbol key% ":"))
    (characters% "def f() -> bool¶\n    return true") := by kernel_rfl

example : refused (.expected (.symbol key% ":"))
    (characters% "protocol S roles(P, public V)()¶ // of two\n    x @P <- sample nat") := by
  kernel_rfl

example : refused (.expected (.symbol key% ":"))
    (characters% "relation R of S¶\n    return true") := by kernel_rfl

example : refused (.expected (.symbol key% ":"))
    (characters% "scheme A of S¶\n    relation = R") := by kernel_rfl

example : refusedInDef (.expected (.symbol key% ":"))
    (characters% "for i in 0..n¶\n        x := a") := by kernel_rfl

example : refusedInDef (.expected (.symbol key% ":"))
    (characters% "for i in 0..n collect (y = x)¶\n        x = a") := by kernel_rfl

example : refused .noSuite (characters% "type T = bool\n    ¶type S = bool") := by kernel_rfl

example : refused .noSuite
    (characters% "def f() -> bool: true\n    ¶def g() -> bool: true") := by kernel_rfl

example : refused .noSuite (characters% "def f() -> bool = given\n    ¶return true") := by
  kernel_rfl

example : refused .noSuite (characters% "use u 1\n    ¶type T = bool") := by kernel_rfl

example : refused .noSuite (characters% "    ¶type T = bool") := by kernel_rfl

example : refusedInDef .noSuite (characters% "x = a\n        ¶y = b") := by kernel_rfl

example : refusedInProtocol .noSuite
    (characters% "x <- draw nat from V to P\n        ¶guard @V x") := by kernel_rfl

example : refusedInScheme .noSuite
    (characters% "relation = R\n        ¶deployment = line(format = 0)") := by kernel_rfl

example : refusedInDeployment .noSuite
    (characters% "line(format = 0)\n        ¶a = u 1") := by kernel_rfl

-- No line stands before the first one, so the first one starts no suite.
example : refusedAt .tree 1 5 .noSuite (parse (characters% "    module m")) = true := by kernel_rfl

-- A line that holds a comment alone starts no suite, and ends none.
example : refusedInDef .noSuite (characters% "x = a\n    // c:\n        ¶y = b") := by kernel_rfl

example : valueOf (·.items.length) (parse (characters% "module m
def f() -> bool: // a comment
// c

    x = a
        // d
    return x")) = some 1 := by kernel_rfl

-- Inside brackets a line goes on at any column, and a `:` there starts no suite.
example : valueOf (·.items.length) (parse (characters% "module m
def f(x:
        bool) -> bool:
    y = g(x,
            x)
    return y")) = some 1 := by kernel_rfl

/-! ### Expressions -/

example : refused .expression (characters% "type T =¶ ") := by kernel_rfl

example : refused .expression (characters% "def f() -> bool: ¶return true") := by kernel_rfl

example : refused .expression (characters% "def f() -> bool: a + ¶* b") := by kernel_rfl

example : refused .expression (characters% "def f() -> bool: f(a, ¶)") := by kernel_rfl

example : refused .expression (characters% "def f() -> bool: [¶]") := by kernel_rfl

example : refused .expression (characters% "type T = index<¶>") := by kernel_rfl

-- `not` is looser than a sum and than a comparison.
example : refused .expression (characters% "def f() -> bool: a + ¶not b") := by kernel_rfl

example : refused .expression (characters% "def f() -> bool: a == ¶not b") := by kernel_rfl

-- A choice that is an operand stands in brackets.
example : refused .expression
    (characters% "def f() -> bool: a + ¶if b then c else d") := by kernel_rfl

example : refused (.expected (.word key% "else"))
    (characters% "def f() -> bool: if a then b¶") := by kernel_rfl

example : refused (.expected (.word key% "then"))
    (characters% "def f() -> bool: if a ¶else b") := by kernel_rfl

example : refused .comparison (characters% "def f() -> bool: a == b ¶== c") := by kernel_rfl

example : refused .partNumber (characters% "def f() -> bool: a.¶b") := by kernel_rfl

-- A value is not applied: a function is named.
example : refused (.expected .newline) (characters% "def f() -> bool: f(a)¶(b)") := by kernel_rfl

example : refused (.expected .newline) (characters% "def f() -> bool: (a)¶(b)") := by kernel_rfl

example : refused (.commaOr key% ")") (characters% "def f() -> bool: (a ¶b)") := by kernel_rfl

example : refused (.commaOr key% "]") (characters% "def f() -> bool: [a ¶b]") := by kernel_rfl

example : refused (.commaOr key% ">") (characters% "def f() -> bool: g<n ¶m>(a)") := by kernel_rfl

example : refused (.expected (.symbol key% "]"))
    (characters% "def f() -> bool: a[0¶, 1]") := by kernel_rfl

example : refused (.expected (.symbol key% "]"))
    (characters% "type T = [bool; 2¶, 3]") := by kernel_rfl

-- A repetition starts at zero, and says so.
example : refused (.expected (.number 0))
    (characters% "type T = [bool for i in ¶1..n]") := by kernel_rfl

example : refused (.expected (.word key% "in"))
    (characters% "type T = [bool for i ¶0..n]") := by kernel_rfl

example : refused .newName (characters% "type T = [bool for ¶_ in 0..n]") := by kernel_rfl

/-! ### Statements -/

example : refusedInDef .statement (characters% "¶true") := by kernel_rfl

example : refusedInDef .statement (characters% "¶if a then b else c") := by kernel_rfl

-- A word that starts no statement here.
example : refusedInDef .statement (characters% "¶else") := by kernel_rfl

example : refusedInDef (.expected (.symbol key% "<-")) (characters% "x ¶y") := by kernel_rfl

example : refusedInDef (.expected (.symbol key% "<-")) (characters% "x ¶== y") := by kernel_rfl

example : refusedInDef .expression (characters% "x =¶ ") := by kernel_rfl

example : refusedInDef (.expected .newline) (characters% "x = a ¶= b") := by kernel_rfl

-- A path is a declaration of a unit, and binds nothing.
example : refusedInDef .statement (characters% "¶a::b = c") := by kernel_rfl

-- A whole value has a name; a part may have none.
example : refusedInDef .dropped (characters% "¶_ = a") := by kernel_rfl

example : refusedInProtocol .dropped (characters% "¶_ <- draw nat from V to P") := by kernel_rfl

-- A pattern has two parts or more.
example : refusedInDef (.expected (.symbol key% ",")) (characters% "(a¶) = b") := by kernel_rfl

example : refusedInDef .twice (characters% "(a, _, ¶a) = b") := by kernel_rfl

example : refusedInDef .newName (characters% "mut ¶(a, b) = c") := by kernel_rfl

example : refusedInDef (.expected (.symbol key% "="))
    (characters% "mut a ¶<- ask q()") := by kernel_rfl

example : refusedInDef (.expected (.symbol key% "=")) (characters% "mut a ¶:= b") := by kernel_rfl

-- What yields nothing is a call of a protocol.
example : refusedInProtocol .newName (characters% "¶() <- ask q()") := by kernel_rfl

example : refusedInProtocol .name (characters% "() <- ¶send x to V") := by kernel_rfl

example : refusedInDef (.expected (.symbol key% "<-")) (characters% "() ¶= x") := by kernel_rfl

-- A sample is one value with one name.
example : refusedInProtocol .newName (characters% "¶(a, b) @P <- sample nat") := by kernel_rfl

example : refusedInProtocol .name (characters% "x <- ask ¶1") := by kernel_rfl

-- A question and a call have brackets, also with nothing in them.
example : refusedInDef (.expected (.symbol key% "(")) (characters% "x <- ask q¶") := by kernel_rfl

example : refusedInProtocol (.expected (.symbol key% "(")) (characters% "x <- S¶") := by kernel_rfl

example : refusedInProtocol (.expected (.word key% "to"))
    (characters% "x <- send y¶") := by kernel_rfl

example : refusedInProtocol (.expected (.word key% "to"))
    (characters% "x <- send y privately ¶from P to V") := by kernel_rfl

example : refusedInProtocol .name (characters% "x <- send y to¶ ") := by kernel_rfl

example : refusedInProtocol .twice (characters% "x <- send y to (P, ¶P)") := by kernel_rfl

example : refusedInProtocol (.expected (.name key% "oracle"))
    (characters% "x <- send y to V as ¶codeword<n>") := by kernel_rfl

example : refusedInProtocol (.expected (.word key% "from"))
    (characters% "x <- draw nat ¶to P") := by kernel_rfl

-- The event says who holds what it gives.
example : refusedInProtocol .eventHeld (characters% "x ¶@P <- send y to V") := by kernel_rfl

example : refusedInProtocol .eventHeld
    (characters% "x ¶@all <- draw nat from V to P") := by kernel_rfl

example : refusedInProtocol .eventHeld (characters% "x ¶@P <- S()") := by kernel_rfl

example : refusedInProtocol .twice (characters% "x <- S() roles (P = P, ¶P = V)") := by kernel_rfl

example : refusedInProtocol (.expected (.symbol key% "="))
    (characters% "x <- S() roles (P¶)") := by kernel_rfl

example : refusedInProtocol (.expected (.symbol key% "@")) (characters% "guard ¶x") := by kernel_rfl

example : refusedInProtocol .name (characters% "guard @¶all x") := by kernel_rfl

example : refusedInProtocol .expression (characters% "guard @V¶") := by kernel_rfl

example : refusedInDef (.expected (.number 0))
    (characters% "for i in ¶n..n:\n        x := y") := by kernel_rfl

example : refusedInDef .newName
    (characters% "for i in 0..n carry (¶):\n        x := y") := by kernel_rfl

example : refusedInDef .twice
    (characters% "for i in 0..n carry (x: nat, ¶x: nat):\n        x := y") := by kernel_rfl

example : refusedInDef .twice
    (characters% "for i in 0..n collect (x = a, ¶x = b):\n        x := y") := by kernel_rfl

example : refusedInDef (.expected (.symbol key% ":"))
    (characters% "for i in 0..n collect (x = a) ¶carry (y: nat):\n        x := y") := by kernel_rfl

example : refusedInDef (.expected .indent)
    (characters% "for i in 0..n:\n    ¶x := y") := by kernel_rfl

/-! ### The block of a role -/

example : refusedInBlock .block (characters% "¶a <- send b to V") := by kernel_rfl

example : refusedInBlock .block (characters% "¶a <- draw nat from V to P") := by kernel_rfl

example : refusedInBlock .block (characters% "¶a <- S()") := by kernel_rfl

example : refusedInBlock .block (characters% "¶() <- S()") := by kernel_rfl

example : refusedInBlock .block (characters% "¶guard @P a") := by kernel_rfl

example : refusedInBlock .block (characters% "¶return a") := by kernel_rfl

example : refusedInBlock .block (characters% "¶for i in 0..n:\n            x := y") := by kernel_rfl

example : refusedInBlock .block (characters% "¶V:\n            x := y") := by kernel_rfl

-- The line of the block says whose its values are.
example : refusedInBlock .blockHeld (characters% "a ¶@P = b") := by kernel_rfl

example : refusedInBlock .blockHeld (characters% "a ¶@P <- sample nat") := by kernel_rfl

example : refusedInBlock .blockHeld (characters% "mut a ¶@P = b") := by kernel_rfl

/-! ### The first refusal is of the first stage

A text is read whole as tokens before a tree is made of it. -/

example :
    refusedAt .text 3 1 .character (parse (characters% "module m\nx = 1\n?")) = true := by
  kernel_rfl

/-! ## What a refusal says -/

#guard (Refusal.mk ⟨2, 12⟩ (.expected .indent)).shown =
  "2:12: tree: a suite indented by four spaces is expected"

#guard (Refusal.mk ⟨2, 12⟩ (.commaOr key% ">")).shown =
  "2:12: tree: a comma or `>` is expected"

#guard (Refusal.mk ⟨1, 1⟩ (.expected (.path key% "tree.query"))).shown =
  "1:1: tree: `tree::query` is expected"

end QuodTests.Frontend.Parse
