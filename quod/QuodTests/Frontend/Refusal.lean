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

-- What the words say is accepted: a new name, a `mut` name that is updated, and one record.
#guard said (characters% "module m
use arithmetic 1

def f(x: field, y: field) -> field:
    mut z = x
    z := z + y
    return z
") = "accepted"

end QuodTests.Frontend.Refusal
