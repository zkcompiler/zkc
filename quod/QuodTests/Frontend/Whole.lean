module

import Quod.Frontend.File
meta import Quod.Frontend.File
import QuodTests.Description.Folding
import QuodTests.Description.Sumcheck
import QuodTests.Description.Thread
meta import QuodTests.Description.Folding
meta import QuodTests.Description.Sumcheck
meta import QuodTests.Description.Thread
import QuodTests.Support.ModuleEquality
meta import QuodTests.Support.ModuleEquality
import QuodTests.Support.SourceText
import QuodTests.Support.SourceTexts
meta import QuodTests.Support.SourceTexts

/-!
# Nothing in a text is ignored

Two accepted texts that mean different things give different results, and nothing that is written
is dropped. Here each token of an accepted text is left out in turn, and then each is replaced in
turn: a name by each other name of the text, a path by each other path, a number by the next one,
an operator or a word by the others of its place. What comes out is refused, or it gives another
result, where a result is everything that the text gives (`Module`).

This is computed by the compiled frontend, for the texts here: it is a test and no proof.
-/

namespace QuodTests.Frontend.Whole

open Quod.Datum Quod.Frontend

/-- What a list of tokens gives. -/
meta def given (vocabulary : Vocabulary) (tokens : List Token) : Option Module :=
  (treeOf tokens >>= elaborateFile vocabulary).toOption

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
  [.symbol key% "+", .symbol key% "-", .symbol key% "*"],
  [.symbol key% "==", .symbol key% "<", .symbol key% "<="]]

/-- What a token of a text is replaced by. -/
meta def others (text : List Tok) (tok : Tok) : List Tok :=
  let names := text.filter fun other => match tok, other with
    | .name _, .name _ | .path _, .path _ => true
    | _, _ => false
  let numbers := match tok with
    | .number value => [.number (value + 1)]
    | _ => []
  (names ++ numbers ++ (alike.filter (·.contains tok)).flatten).eraseDups.filter (· ≠ tok)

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

/-! ## Leaving out a token -/

#guard idle id Description.Thread.vocabulary Texts.schnorr = some []
#guard idle id Description.Thread.halve.vocabulary Texts.halving = some []
#guard idle id Description.Sumcheck.vocabulary Texts.sumcheck = some []
#guard idle id Description.Folding.vocabulary Texts.folding = some []
#guard idle id Description.Sumcheck.vocabulary calls = some []

-- The test sees a token that makes no difference to what is read: `pub` makes none to the code.
#guard idle (·.definitions.map (·.code)) Description.Sumcheck.vocabulary (characters% "module m
pub def f(x: field, y: field) -> field: field::mul(x, y)") = some [⟨2, 1⟩]

/-! ## Replacing a token -/

#guard silent Description.Thread.vocabulary Texts.schnorr = some []
#guard silent Description.Thread.halve.vocabulary Texts.halving = some []
#guard silent Description.Folding.vocabulary Texts.folding = some []
#guard silent Description.Sumcheck.vocabulary calls = some []

-- The test sees a replacement that makes no difference: a name in a body that nothing reads.
#guard silent Description.Sumcheck.vocabulary (characters% "module m
def f(x: field) -> field:
    y = field::mul(x, x)
    return x") = some [(⟨3, 5⟩, .name key% "m")]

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

-- A name that a body gives is bound in the body: which name it is makes no difference.
#guard same (characters% "module m
def f(x: field) -> field:
    y = field::mul(x, x)
    return y") (characters% "module m
def f(x: field) -> field:
    z = field::mul(x, x)
    return z") = some true

end QuodTests.Frontend.Whole
