module

public import QuodTests.Description.Thread
public import QuodTests.Frontend.Units
public import QuodTests.Support.PrintedText
meta import DemonstrandumTests.Support.TextLines
meta import QuodTests.Description.Thread
meta import QuodTests.Frontend.Units

/-!
# A text with each form of the language

Definitions and relations in which each form of a type, an expression, a statement, a head and a
relation stands. The text is made of passages: what all of them use, and then one after the other
the definitions and the relations. A test can change one of them and read it alone. At the end the
forms that the tree of a text can have are compared with those that stand in the definitions and the
relations of this one.
-/

namespace DemonstrandumTests.Text.Forms

open Quod.Datum Quod.Frontend QuodTests.Frontend QuodTests.Frontend.Units

@[expose] public section

/-! ## Units -/

/-- A question of data, a question with a static natural that stands in no type of it, a question of
nothing whose answer has two parts, and a kind of oracle message with a type among its static
arguments. -/
def asking : Vocabulary where
  types := [⟨key% "field", true⟩]
  functions := []
  operations := [⟨.declared key% "hash", ⟨0, [.data]⟩, [.parameter 0 []], field⟩,
    ⟨.declared key% "mark", ⟨1, []⟩, [], field⟩,
    ⟨.declared key% "toss", ⟨0, []⟩, [], .tuple [field, .bool]⟩]
  kinds := [QuodTests.Description.Thread.codeword]

/-- A product with the element of the group on the left. -/
def turning : Vocabulary where
  types := [⟨key% "field", true⟩, ⟨key% "group", false⟩]
  functions := [function key% "group.turn" [group, field] group]
  operations := []
  kinds := []

/-- The units that the tests of the reader do not have, each with its operators. The last one names
a kind and does not own it: a line with `kind` in a text has no type among the static arguments. -/
def entries : List (UnitData × List (UnitOperator × Key)) := [
  (single key% "difference" (function key% "field.sub" [field, field] field),
    [(.minus, key% "field.sub")]),
  (single key% "raised" (function key% "field.pow" [field, field] field),
    [(.power, key% "field.pow")]),
  (⟨⟨key% "turned", 1⟩, turning, turning⟩, [(.times, key% "group.turn")]),
  (single key% "inverse" { function key% "field.inv" [field] field with guarded := true }, []),
  (⟨⟨key% "asking", 1⟩, asking, { asking with kinds := [] }⟩, [])]

def units : List UnitData := Units.units ++ entries.map (·.1)

def records : List UnitRecord :=
  Units.records ++ entries.map fun (unit, operators) => record unit operators

/-! ## The passages -/

/-- What the definitions use. -/
def shared : List Nat := characters% "module forms

use arithmetic 1
use asking 1
use difference 1
use group 2
use inverse 1
use raised 1
use turned 1

kind row<k: nat> = sequence::item<2 ^ k, field>

type Row<n: nat, k: nat> = ([field; n], [bool; k])

def asked(x: field) -> field:
    y <- ask hash<field>(x)
    return y

def second(x: field, y: field) -> field: y
"

def constants : List Nat := characters% "
def constants(x: field) -> (nat, bool, bool, bytes, [field; 2], ()):
    return (3, true, false, \"a\\x00\", [x, (x)], ())
"

def sizes : List Nat := characters% "
def sizes<n: nat, k: nat>(a: [bool; 2 * (n + 1)], b: index<2 ^ k>, c: [nat; n + 3 - 2],
        d: Row<n, k>, e: [index<i + 1> for i in 0..n], f: Oracle<row<k>>,
        g: Oracle<codeword<n, (field, nat)>>, h: (bytes), j: index<n>) -> (nat, nat): (n, k)
"

def parts : List Nat := characters% "
def parts(p: (field, (field, field), field)) -> (field, field, field):
    (x, r, w) = p
    (_, y) = r
    z = x * y
    return (z, w, p.1.0)
"

/-- A tuple of one part. -/
def single : List Nat := characters% "
def single(p: (field,), x: field) -> ((field,), field): ((x * p.0,), p.0)
"

def items : List Nat := characters% "
def items(xs: [field; 3], ys: [[field; i + 1] for i in 0..3]) -> (field, [field; 2]):
    return (xs[2], ys[3 - 2])
"

def choices : List Nat := characters% "
def choices(a: bool, x: field, y: field, z: field) -> (bool, bool, bool, field):
    return (a and x * y == z, a or x + y == z, not a, if a then x * y else y * x)
"

def signs : List Nat := characters% "
def signs(x: field, y: field, g: group) -> (field, field, field, group, group):
    return (x + y * x, x - y, x ^ y, (x + y) * g, g * x)
"

def calls : List Nat := characters% "
def longer<n: nat, k: nat>(xs: [field; n], x: field) -> ([field; n + 1], nat):
    return (sequence::append<n, 1, field>(xs, [x]), k)

def twice(xs: [field; 2], x: field, y: field) -> ([field; 4], nat):
    (ys, _) = longer<2, 5>(xs, x)
    return longer<3, 7>(ys, y)
"

def updates : List Nat := characters% "
def updates(x: field, y: field) -> (field, field):
    mut z = x
    mut w = y
    z := z * w
    w := z * w
    return (z, w)
"

def questions : List Nat := characters% "
def questions(g: group, w: Oracle<row<2>>, u: Oracle<codeword<3, field>>, at: index<4>,
        other: index<3>) -> (field, field, field, field, bool, field):
    a <- ask group::hash(g)
    b <- ask row::query<2>(w, at)
    c <- ask codeword::query<3, field>(u, other)
    d <- ask hash<(field, field)>((b, c))
    (_, e) <- ask toss()
    f <- ask mark<2>()
    return (a, b, c, d, e, f)
"

/-- Definitions that ask are called here, so the order of the operands is that of the questions. -/
def orders : List Nat := characters% "
def orders(x: field, y: field, z: field) -> (field, [field; 2], field, field):
    a = if asked(x) == y then asked(y) else asked(z)
    return (asked(x) * asked(y), [asked(y), asked(z)], second(asked(z), asked(x)), a)
"

/-- What `and` and `or` do not compute asks nothing. -/
def skips : List Nat := characters% "
def skips(x: field, y: field) -> (bool, bool):
    return (asked(x) == y and asked(y) == x, asked(y) == x or asked(x) == y)
"

/-- A function with a domain: outside it the run stops, and what comes after it is not asked. -/
def declines : List Nat := characters% "
def declines(x: field, y: field) -> (field, field):
    z = field::inv(x)
    w = asked(z)
    return (z, field::inv(w * y))
"

def rounds : List Nat := characters% "
def rounds(xs: [field; 2], y: field) -> (field, nat):
    mut a = y
    mut b = 5
    for i in 0..2:
        b := i
        c = a * xs[i]
        a := c
    return (a, b)
"

def grows : List Nat := characters% "
def grows(x: field, y: field) -> [field; 3]:
    mut xs = [x]
    for i in 0..2 carry (xs: [field; i + 1]):
        xs := sequence::append<i + 1, 1, field>(xs, [y])
    return xs
"

/-- Two names, each of a type that is another before each round. -/
def widens : List Nat := characters% "
def widens(x: field, y: field) -> ([field; 3], [nat; 4]):
    mut xs = [x]
    mut ns = [5, 6]
    for i in 0..2 carry (xs: [field; i + 1], ns: [nat; i + 2]):
        xs := sequence::append<i + 1, 1, field>(xs, [y])
        ns := sequence::append<i + 2, 1, nat>(ns, [i])
    return (xs, ns)
"

/-- Rounds in a round, as many as the static naturals say. Those within update a name that stands
outside of both, and the next round without reads it. -/
def table : List Nat := characters% "
def table<n: nat, m: nat>(rows: [[field; m]; n], x: field) -> (field, field):
    mut a = x
    mut b = x
    for i in 0..n:
        b := a
        ys = rows[i]
        for j in 0..m:
            a := ys[j]
    return (a, b)
"

def collects : List Nat := characters% "
def collects(xs: [field; 2]) -> [[(nat, nat, field); 2]; 2]:
    for i in 0..2 collect (rows = line):
        for j in 0..2 collect (line = one):
            one = (i, j, asked(xs[j]))
    return rows
"

/-- Sequences are collected, another length in each round, and an item of the last one is read. -/
def ramps : List Nat := characters% "
def ramps<n: nat>(xs: [[field; i + 1] for i in 0..n + 1]) -> field:
    for i in 0..n + 1 collect (lines = line):
        line = xs[i]
    return lines[n][n]
"

def keeps : List Nat := characters% "
def keeps(xs: [field; 2], y: field) -> (field, [field; 2]):
    mut a = y
    for i in 0..2 collect (kept = before):
        before = a
        a := asked(xs[i])
    return (a, kept)
"

/-- A static natural is a value too. A definition tests its own, also against a position among many
and in a sum with one, and another calls it at one. -/
def picks : List Nat := characters% "
def pick<n: nat>(at: index<2 ^ 128>, x: field, y: field) -> field:
    rest = if nat::add(bounded::natural<2 ^ 128>(at), n) == 5 then x + y else x * y
    return if n == 1 then x else if bounded::is<2 ^ 128>(n, at) then y else rest

def picks<n: nat>(at: index<2 ^ 128>, x: field, y: field) -> field: pick<n>(at, x, y)
"

def scaled : List Nat := characters% "
protocol Several<n: nat> roles(P, public V)(
        g: group @(P, V), x: field @P, h: group @(P, V), k: [index<n + 1>; 2] @P, b: bool @all):
    guard @V g == h

relation Scaled of Several: n == 3 and (if b then h == x * g else k[0] == k[1])
"

def tripled : List Nat := characters% "
protocol Single roles(P, public V)(claim: (group, group) @(P, V), x: field @P):
    guard @V claim.0 == claim.1

relation Tripled of Single:
    (g, h) = claim
    return h == (x + x + x) * g
"

def summed : List Nat := characters% "
protocol Weighted<n: nat> roles(P, public V)(
        g: group @(P, V), h: group @(P, V), xs: [field; n] @P):
    guard @V g == h

relation Summed of Weighted:
    mut a = g
    for i in 0..n:
        a := xs[i] * a
    return h == a
"

def shown : List Nat := characters% "
protocol Bare roles(P, public V)(b: bool @(P, V)):
    guard @V b

relation Shown of Bare: not b
"

/-- The text. -/
def characters : List Nat :=
  shared ++ constants ++ sizes ++ parts ++ single ++ items ++ choices ++ signs ++ calls ++
    updates ++ questions ++ orders ++ skips ++ declines ++ rounds ++ grows ++ widens ++ table ++
    collects ++ ramps ++ keeps ++ picks ++ scaled ++ tripled ++ summed ++ shown

end

printed_text (elaborateWith units characters records)

/-! ## The forms that stand in no definition and no relation

They are `/`, which stands in a bound alone, the statements that a protocol alone has, which have a
text of their own (`DemonstrandumTests.Text.Protocols`), and a body that is elsewhere. Another form
that no definition and no relation of the text has is an error here, and so is a way of holding a
port that no protocol of the text has. So a new form of the language comes with a passage. -/

run_meta do
  let .ok file := parse characters | throwError "the text is refused"
  let said := file.items.filter fun
    | .definition _ | .relation _ => true
    | _ => false
  let held := file.items.flatMap fun
    | .protocol item => item.ports.map (·.held)
    | _ => []
  let present := (Lean.toExpr (said, held)).getUsedConstants
  let forms ← [``Exp, ``Operator, ``Quod.Frontend.Part, ``Pattern, ``Stmt, ``Code,
    ``Roles].flatMapM fun type => return (← Lean.getConstInfoInduct type).ctors
  let missing := forms.filter (!present.contains ·)
  unless missing = [``Operator.over, ``Stmt.sample, ``Stmt.send, ``Stmt.draw, ``Stmt.call,
      ``Stmt.guard, ``Stmt.check, ``Stmt.block, ``Code.given] do
    throwError "these forms stand in no definition and no relation of the text: {missing}"

end DemonstrandumTests.Text.Forms
