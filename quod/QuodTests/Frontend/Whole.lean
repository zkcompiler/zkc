module

import Quod.Frontend.File
meta import Quod.Frontend.File
import QuodTests.Description.Calls
import QuodTests.Description.Folding
import QuodTests.Description.Sumcheck
import QuodTests.Description.Thread
meta import QuodTests.Description.Calls
meta import QuodTests.Description.Folding
meta import QuodTests.Description.Sumcheck
meta import QuodTests.Description.Thread
import QuodTests.Frontend.Schemes
meta import QuodTests.Frontend.Schemes
import QuodTests.Frontend.Units
meta import QuodTests.Frontend.Units
import QuodTests.Support.ModuleEquality
meta import QuodTests.Support.ModuleEquality
import QuodTests.Support.SourceText
import QuodTests.Support.SourceTexts
meta import QuodTests.Support.SourceTexts

/-!
# Nothing in a text is ignored

Two accepted texts that mean different things give different results, and nothing that is written
is dropped. Here each token of an accepted text is left out in turn, and then each is replaced in
turn: a name by each other name of the text, a path by each other path, a number by the next one, a
string by each other string and by a longer one, an operator or a word by the others of its place.
What comes out is refused, or it gives another
result, where a result is everything that the text gives (`Module`). Then pairs of texts that say
two things are compared, where one line differs.

This is computed by the compiled frontend, for the texts here: it is a test and no proof.
-/

namespace QuodTests.Frontend.Whole

open Quod.Datum Quod.Frontend

/-- What a list of tokens gives, at a vocabulary, beside the units of the tests of units and the
records of the tests of schemes. -/
meta def given (vocabulary : Vocabulary) (tokens : List Token) : Option Module :=
  (treeOf tokens >>= elaborateFile vocabulary Units.units Schemes.records).toOption

/-- The places of the tokens without which a text gives the same, as far as `read` sees. -/
meta def idle {α : Type} [BEq α] (read : Module → α) (vocabulary : Vocabulary)
    (text : List Nat) : Option (List Position) := do
  let tokens ← (tokensOf text).toOption
  let whole ← given vocabulary tokens
  return (List.range tokens.length).filterMap fun place =>
    if (given vocabulary (tokens.eraseIdx place)).map read == some (read whole) then
      tokens[place]?.map (·.position)
    else none

/-- The words and the symbols that can stand in one place. -/
meta def alike : List (List Tok) := [
  [.word key% "true", .word key% "false"],
  [.word key% "and", .word key% "or"],
  [.symbol key% "+", .symbol key% "-", .symbol key% "*", .symbol key% "/", .symbol key% "^"],
  [.symbol key% "==", .symbol key% "<", .symbol key% "<="]]

/-- What a token of a text is replaced by. -/
meta def others (text : List Tok) (tok : Tok) : List Tok :=
  let names := text.filter fun other => match tok, other with
    | .name _, .name _ | .path _, .path _ | .string _, .string _ => true
    | _, _ => false
  let changed := match tok with
    | .number value => [.number (value + 1)]
    | .string bytes => [.string (bytes ++ [0])]
    | _ => []
  (names ++ changed ++ (alike.filter (·.contains tok)).flatten).eraseDups.filter (· ≠ tok)

/-- The replacements after which a text gives the same: the place of the token, and the other. -/
meta def silent (vocabulary : Vocabulary) (text : List Nat) : Option (List (Position × Tok)) := do
  let tokens ← (tokensOf text).toOption
  let whole ← given vocabulary tokens
  return tokens.zipIdx.flatMap fun (token, place) =>
    ((others (tokens.map (·.tok)) token.tok).filter fun other =>
      given vocabulary (tokens.set place { token with tok := other }) == some whole).map
        (token.position, ·)

/-- Definitions whose bodies are elsewhere, and code that calls them. Which one is called, and
with what, is seen in what the text gives. -/
meta def calls : List Nat := characters% "module calls

type Pair<n: nat, k: nat> = (index<n>, index<k>)

def ok(a: field, b: field) -> bool = given
def weak(a: field, b: field) -> bool = given
def low<n: nat, k: nat>(p: Pair<n, k>) -> index<n> = given
def high<n: nat, k: nat>(p: Pair<n, k>) -> index<n>: low<n, k>(p)

def both(x: field, y: field) -> bool: ok(x, y) and not weak(y, x) or true
def ends<n: nat>(p: Pair<n, n>) -> (index<n>, index<n>): (high<n, n>(p), low<n, n>(p))
"

/-- Two protocols of one signature, and one that calls the first, tells definitions whose bodies are
elsewhere, and writes a choice and two checks in place. -/
meta def checks : List Nat := characters% "module checks

def g(x: field) -> field = given
def h(x: field) -> field = given
def ok(a: field, b: field) -> bool = given
def weak(a: field, b: field) -> bool = given

protocol once roles(P, public V)(y: field @all, x: field @P) -> r: field @all:
    m <- send g(x) to V
    return m

protocol twice roles(P, public V)(y: field @all, x: field @P) -> r: field @all:
    m <- send h(x) to V
    return m

protocol both roles(P, public V)(y: field @all, x: field @P) -> (last: field @all, kept: field @P):
    a <- send if x == y then g(x) else y to V
    c <- draw field from V to P
    guard @V ok(a, y)
    guard @V not weak(a, c) and a == y
    b <- once(c, x)
    guard @V:
        same = b == a
        return same or not ok(b, c)
    return (b, x)
"

/-- A text that uses units and their operators, with two protocols of the same ports and a relation
of one of them. -/
meta def related : List Nat := characters% "module related
use arithmetic 1
use group 2

def ok(g: group, x: field, y: field) -> bool: x * g == y * g

protocol once roles(P, public V)(g: group @all, y: field @all, x: field @P):
    a <- send x * y + x to V
    guard @V ok(g, a, y)

protocol twice roles(P, public V)(g: group @all, y: field @all, x: field @P):
    a <- send x + y * x to V
    guard @V ok(g, a, y)

pub relation Known of once: x * g == y * g and x + y == y + x
"

/-- Two schemes of one protocol, with two relations, two carriers and goals. It is read at a
vocabulary with two kinds of messages. -/
meta def deployed : List Nat := characters% "module deployed

protocol asked<n: nat, m: nat> roles(P, public V)(claim: bool @all, x: nat @P):
    a <- send x to V
    c <- draw index<m + 1> from V to P
    guard @V a == n and c == c or claim

relation known of asked: claim
relation other of asked: not claim

scheme plain of asked:
    relation = known
    deployment = transcript(format = 0)
pub scheme full of asked:
    relation = other
    deployment = line(purpose = \"\\x02a\", format = 1):
        openings = tree 2 (digest = 32, slot = 8, hash = \"one\")
        line = transport 1 (slot = 16, hash = \"two\")
        entries = entries 1
    goal soundness <= (line::queries + n) * (17 / 16 * (1 / (m + 1))) + openings::leaves / 2
    goal completeness <= 0
"

/-! ## Leaving out a token -/

#guard idle id Description.Thread.vocabulary Texts.schnorr = some []
#guard idle id Description.Thread.halve.vocabulary Texts.halving = some []
#guard idle id Description.Sumcheck.vocabulary Texts.sumcheck = some []
#guard idle id Description.Folding.vocabulary Texts.folding = some []
#guard idle id Description.Sumcheck.vocabulary calls = some []
#guard idle id Description.Thread.vocabulary Texts.threeMoves = some []
#guard idle id Description.Thread.rounds.vocabulary Texts.rounds = some []
#guard idle id Description.Sumcheck.vocabulary Texts.sumcheckRounds = some []
#guard idle id Description.Sumcheck.vocabulary Texts.terminal = some []
#guard idle id Description.Folding.vocabulary Texts.foldingTest = some []
#guard idle id Description.Calls.words Texts.calling = some []
#guard idle id ⟨[], [], [], []⟩ Texts.dealing = some []
#guard idle id Description.Sumcheck.vocabulary checks = some []
#guard idle id ⟨[], [], [], []⟩ related = some []
#guard idle id Schemes.vocabulary deployed = some []

-- The test sees a token that makes no difference to what is read: `pub` makes none to the code.
#guard idle (·.definitions.map (·.code)) Description.Sumcheck.vocabulary (characters% "module m
pub def f(x: field, y: field) -> field: field::mul(x, y)") = some [⟨2, 1⟩]

/-! ## Replacing a token -/

#guard silent Description.Thread.vocabulary Texts.schnorr = some []
#guard silent Description.Thread.halve.vocabulary Texts.halving = some []
#guard silent Description.Folding.vocabulary Texts.folding = some []
#guard silent Description.Sumcheck.vocabulary calls = some []
#guard silent Description.Thread.vocabulary Texts.threeMoves = some []
#guard silent Description.Thread.rounds.vocabulary Texts.rounds = some []
#guard silent Description.Sumcheck.vocabulary Texts.sumcheckRounds = some []
#guard silent Description.Sumcheck.vocabulary checks = some []
#guard silent ⟨[], [], [], []⟩ related = some []
#guard silent Schemes.vocabulary deployed = some []

-- The test sees a replacement that makes no difference: a name in a body that nothing reads.
#guard silent Description.Sumcheck.vocabulary (characters% "module m
def f(x: field) -> field:
    y = field::mul(x, x)
    return x") = some [(⟨3, 5⟩, .name key% "m")]

-- In this text those are the names of two messages and of a coin that nothing reads.
#guard (silent ⟨[], [], [], []⟩ Texts.dealing).map (fun found => (found.map (·.1)).eraseDups) =
  some [⟨17, 5⟩, ⟨23, 5⟩, ⟨24, 5⟩]

/-! ## Two texts -/

/-- Whether both texts are accepted and give the same, or `none` where one is refused. -/
meta def same (first second : List Nat) : Option Bool := do
  let read := fun text => (elaborate Description.Sumcheck.vocabulary text).toOption
  return (← read first) == (← read second)

-- Two definitions of one signature whose bodies are elsewhere are two callees.
#guard same (characters% "module m
def g(x: field) -> field = given
def h(x: field) -> field = given
def f(x: field) -> field: g(x)") (characters% "module m
def g(x: field) -> field = given
def h(x: field) -> field = given
def f(x: field) -> field: h(x)") = some false

-- The names of a head are part of what is declared.
#guard same (characters% "module m
def f<n: nat>(x: index<n>) -> index<n> = given") (characters% "module m
def f<k: nat>(x: index<k>) -> index<k> = given") = some false

#guard same (characters% "module m
def f(x: field) -> field: x") (characters% "module m
def f(y: field) -> field: y") = some false

#guard same (characters% "module m
type T<n: nat> = index<n>") (characters% "module m
type T<k: nat> = index<k>") = some false

/-- A protocol beside definitions whose bodies are elsewhere, up to its last lines. -/
meta def beside (last : List Nat) : List Nat := (characters% "module m
def g(x: field) -> field = given
def ok(a: field, b: field) -> bool = given
def weak(a: field, b: field) -> bool = given
protocol t roles(P, public V)(y: field @all, x: field @P):
    a <- send g(x) to V
") ++ last

-- A check that is written in place is kept also where something else has no body.
#guard same (beside (characters% "    guard @V not a == a"))
  (beside (characters% "    guard @V a == a")) = some false

#guard same (beside (characters% "    guard @V a == y or true"))
  (beside (characters% "    guard @V a == y and true")) = some false

#guard same (beside (characters% "    b <- send if x == y then x else y to V"))
  (beside (characters% "    b <- send if x == y then y else x to V")) = some false

#guard same (beside (characters% "    guard @V ok(a, y)"))
  (beside (characters% "    guard @V weak(a, y)")) = some false

#guard same (beside (characters% "    guard @V not ok(a, y)"))
  (beside (characters% "    guard @V not weak(a, y)")) = some false

-- Two protocols of one signature are two callees.
#guard same (characters% "module m
protocol c roles(P, public V)(x: field @P):
    a <- send x to V
protocol d roles(P, public V)(x: field @P):
    a <- send field::mul(x, x) to V
protocol t roles(P, public V)(x: field @P):
    () <- c(x)") (characters% "module m
protocol c roles(P, public V)(x: field @P):
    a <- send x to V
protocol d roles(P, public V)(x: field @P):
    a <- send field::mul(x, x) to V
protocol t roles(P, public V)(x: field @P):
    () <- d(x)") = some false

-- The names of the results, of the ports and of the roles are part of what is declared.
#guard same (characters% "module m
protocol t roles(P, public V)(y: field @all) -> z: field @all:
    return y") (characters% "module m
protocol t roles(P, public V)(y: field @all) -> w: field @all:
    return y") = some false

#guard same (characters% "module m
protocol t roles(P, public V)(y: field @all) -> (a: field @all, b: field @all):
    return (y, y)") (characters% "module m
protocol t roles(P, public V)(y: field @all) -> (b: field @all, a: field @all):
    return (y, y)") = some false

#guard same (characters% "module m
protocol t roles(P, public V)(x: field @P):
    a <- send x to V") (characters% "module m
protocol t roles(P, public V)(y: field @P):
    a <- send y to V") = some false

#guard same (characters% "module m
protocol t roles(P, public V)(x: field @P):
    a <- send x to V") (characters% "module m
protocol t roles(Q, public V)(x: field @Q):
    a <- send x to V") = some false

-- A name that a body gives is bound in the body: which name it is makes no difference.
#guard same (characters% "module m
def f(x: field) -> field:
    y = field::mul(x, x)
    return y") (characters% "module m
def f(x: field) -> field:
    z = field::mul(x, x)
    return z") = some true

end QuodTests.Frontend.Whole
