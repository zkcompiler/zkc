module

public meta import QuodTests.Frontend.Units
public meta import QuodTests.Support.SourceText

/-!
# What an author reads of a refusal

It is the line and the column, the stage and the words of the rule. Other tests give the place and
the rule of each refusal, which are data. The words here say what an author is to do, or of what
there are two.
-/

namespace QuodTests.Frontend.Refusal

open Quod.Datum Quod.Frontend Units

/-- What is shown of the text that is refused beside the units of the tests and these records. -/
meta def said (text : List Nat) (records : List UnitRecord := records) : String :=
  match elaborateWith units text records with
  | .ok _ => "accepted"
  | .error refusal => refusal.shown

#guard said (characters% "module m
use arithmetic 1

def f(x: field, y: field) -> field:
    x = y
    return x
") = "5:5: name: this name is in use: what is new here takes another name, and a `mut` name is \
  updated with `:=`"

#guard said (characters% "module m
use arithmetic 1
") (records ++ records) =
  "2:5: name: two units, or two records of a unit, are given under this name and version"

-- Each class of types has its own words, which fit a type, a value, an index and an operator.
#guard said (characters% "module m

def f<n: nat>(xs: [index<n>; 4]) -> index<n>: xs[0]
") = "3:49: type: the type here, which at an index is that of the items, does not show by its form \
  that it has a value: `index<n + 1>` does, and `index<n>` does not"

#guard said (characters% "module m

def f<n: nat>(x: index<n>, y: index<n>) -> bool: x == y
") = "3:52: type: data is expected here: it holds no oracle message, and its type shows by its \
  form that it has a value, as `index<n + 1>` does and `index<n>` does not"

#guard said (characters% "module m

protocol t roles(P, public V)(x: nat @P):
    c <- draw nat from V to P
") = "4:15: type: a type is expected here that shows by its form that its values can be drawn: \
  `bool`, `index<n>` where `n` is not zero whatever its naturals are, a type that a unit declares \
  so, and tuples and sequences of these"

-- What the words say is accepted: a new name, a `mut` name that is updated, and one record.
#guard said (characters% "module m
use arithmetic 1

def f(x: field, y: field) -> field:
    mut z = x
    z := z + y
    return z
") = "accepted"

end QuodTests.Frontend.Refusal
