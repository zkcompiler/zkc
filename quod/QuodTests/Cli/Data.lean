module

public meta import Quod.Cli.Write
public meta import QuodTests.Frontend.Schemes
public meta import QuodTests.Frontend.Units
public meta import QuodTests.Support.SourceText

/-!
# What the module beside a text declares

The names of the declarations, each with what stands above it, for a text with every sort of
declaration, and for one in which a body is left out. Then the texts that have no module, each with
what is said of it.
-/

namespace QuodTests.Cli.Data

open Quod.Datum Quod.Frontend QuodTests.Frontend

public meta section

/-- The records beside a text: those of the tests of units and those of the tests of schemes. -/
def records : List UnitRecord := Units.records ++ Schemes.records

/-- What a text gives, seen through a function. -/
def given {α : Type} (read : Module → α) (text : List Nat) : Option α :=
  valueOf read (elaborateWith Units.units text records)

/-- The names and what stands above them. -/
def heads (made : Module) : List (Lean.Name × String) :=
  made.data.map fun one => (one.name, one.text)

def every : List Nat := characters% "module every
use arithmetic 1

kind row<k: nat> = sequence::item<2 ^ k, field>
kind half = field::mul

type Pair = (field, field)

def first<n: nat>(pair: Pair, at: index<n>) -> field: pair.0
def end() -> bool: true

protocol Quiet roles(P)(x: field @P) -> r: field @P:
    return x

pub protocol Round<n: nat> roles(P, public V)(pair: Pair @(P, V), at: index<n> @P):
    sent <- send first<n>(pair, at) to V
    guard @V sent == pair.0

relation Same of Round: pair.0 == pair.1

scheme Rounds of Round:
    relation = Same
    deployment = transcript(format = 0)
    goal completeness <= 0
"

#guard given heads every = some [
  (`row.kind, "The kind of oracle message `row`, which `sequence::item` reads."),
  (`half.kind, "The kind of oracle message `half`, which `field::mul` reads."),
  (`every.vocabulary, "What the units in use declare, and the kinds of the text."),
  (`first.code, "The definition `first<n>(pair, at)`."),
  (`first.linked, "`first` with everything that it calls."),
  (`end.code, "The definition `end()`."),
  (`end.linked, "`end` with everything that it calls."),
  (`Quiet.description, "The protocol `Quiet(x)` of the role `P`."),
  (`Quiet.linked, "`Quiet` with everything that it calls."),
  (`Round.description, "The protocol `Round<n>(pair, at)` of the roles `P`, `V`."),
  (`Round.linked, "`Round` with everything that it calls."),
  (`Same.code, "The relation `Same` of `Round`."),
  (`Same.linked, "`Same` with everything that it calls."),
  (`Rounds.stages, "The stages of the scheme `Rounds<n>`, the last of `Round`."),
  (`Rounds.relation, "The relation of the scheme `Rounds<n>`, `Same`."),
  (`Rounds.choices, "What is chosen of the deployment of the scheme `Rounds<n>`."),
  (`Rounds.goals, "The goals of the scheme `Rounds<n>`."),
  (`Rounds.scheme, "The scheme `Rounds<n>`.")]

/-! ## A body that is left out -/

def partly : List Nat := characters% "module partly
use arithmetic 1

def low(x: field) -> field = given
def high(x: field) -> field: low(x) + x
def whole(x: field) -> field: x * x
"

#guard given (·.data.map (·.name)) partly =
  some [`partly.vocabulary, `high.code, `whole.code, `whole.linked]
-- This text declares no kind of oracle message, and its vocabulary is that of its units.
#guard given (fun made => ((heads made).lookup `partly.vocabulary, made.kinds.length)) partly =
  some (some "What the units in use declare.", 0)
#guard given (·.unfinished) partly = some [key% "low", key% "high"]
#guard given (fun made => (made.source `Partly ["One."]).paragraphs) partly =
  some ["One.", "Not whole, since a body is left out: `low`, `high`."]
#guard given (fun made => (made.source `Every ["One."]).paragraphs) every = some ["One."]

/-! ## Texts with no module -/

/-- What is said of the bytes of a file, where they give no module. -/
def refused (bytes : ByteArray) : Option String :=
  match Quod.Cli.printed Units.units records `Data "a.quod" bytes with
  | .ok _ => none
  | .error problem => some problem

#guard refused "module m\nuse arithmetic 1\n".toUTF8 = none
#guard refused "module m\nuse arithmetic 2\n".toUTF8 =
  some "a.quod:2:5: name: this unit is given at another version: 1"
#guard refused ⟨#[109, 255]⟩ = some "a.quod: these bytes are no text in UTF-8"

end

end QuodTests.Cli.Data
