module

public meta import Quod.Cli.Rules.Modules
public meta import QuodTests.Frontend.Schemes
public meta import QuodTests.Frontend.Units
public meta import QuodTests.Support.SourceText

/-!
# The modules that are printed of a text

A text with a declaration of each sort is printed, and the tests look at the modules: which there
are, what they import, that each line has the width, and some declarations whole. What has no word
in the printer is said in the module where it would stand. Lean reads printed modules where a text
of the library has them.
-/

namespace QuodTests.Cli.Rules.Modules

open Quod.Datum Quod.Frontend QuodTests.Frontend Quod.Cli.Rules

public meta section

/-! ## The text -/

/-- A field with its four functions. -/
def fields : Vocabulary where
  types := [⟨key% "field", true⟩]
  functions := [Units.function key% "field.of" [.nat] Units.field,
    Units.function key% "field.add" [Units.field, Units.field] Units.field,
    Units.function key% "field.mul" [Units.field, Units.field] Units.field,
    Units.function key% "field.sub" [Units.field, Units.field] Units.field]
  operations := []
  kinds := []

def arithmetic : UnitData :=
  ⟨⟨key% "arithmetic", 1⟩, fields, fields⟩

def arithmeticRecord : UnitRecord :=
  { Units.record arithmetic [(.plus, key% "field.add"), (.minus, key% "field.sub"),
      (.times, key% "field.mul")] with settings := [key% "modulus", key% "bytes"] }

/-- What the printer is told of the arithmetic: a ring `F`, and a field where an author proves. -/
local instance : Algebra where
  unit := arithmetic
  record := arithmeticRecord
  space := `QuodLibrary.Arithmetic
  types := [{
    key := key% "field", letter := "F", name := "Element"
    atNumbers := fun number => apply "ZMod" [number key% "modulus"] }]
  classes := [{ name := "Ring", given := "Field", letters := ["F"] }]
  operations := "ring"
  lawful := "OfRing"
  ofNatural := some key% "field.of"
  numbers := [(key% "modulus", .prime)]
  counted := key% "modulus"
  carried number := [apply "ZMod" [number key% "modulus"]]
  instances := []
  primesModule := `QuodLibrary.Arithmetic.Primes
  primes := [(2 ^ 31 - 1, "Primes.mersenne")]
  words := {
    unit := "the arithmetic"
    lawful := "that of a ring"
    any := "any ring"
    given := "any field `F`"
    atNumbers := "the residues of a prime" }

def records : List UnitRecord :=
  arithmeticRecord :: Schemes.records

def place : Quod.Cli.Rules.Place where
  title := "small"
  file := "small.quod"
  space := `One.Small

/-- What is printed of a text. -/
def printed (text : List Nat) : List Printed :=
  match elaborateWith [arithmetic] text records with
  | .ok made => modulesOf made place
  | .error _ => []

/-- Functions, protocols and a relation. A size, a parameter, a function and two protocols have
names that the printer has uses for. -/
def head : List Nat := characters% "module small
use arithmetic 1

def low(x: field) -> field = given
def high(x: field) -> field: low(x) + x
def agree(xs: [field; 2], ys: [field; 2]) -> bool: xs == ys

def total<i: nat>(F: [field; i], x: field) -> field:
    mut t = field::of(0)
    for j in 0..i:
        t := t + F[j] * x
    return t * t

def value(x: field) -> field: x * x

protocol Round<count: nat> roles(P, public V)(claim: field @all, x: field @P) -> (out: field @all):
    message <- send x to V
    guard @V message * message == claim
    r <- draw field from V to P
    return message + r

protocol Rounds<n: nat> roles(P, public V)(claim: field @all, xs: [field; n] @P) -> (
        out: field @all):
    mut state = claim
    for i in 0..n:
        next <- Round<n>(state, xs[i])
        state := next
    return state

protocol Whole<n: nat> roles(P, public V)(claim: field @all, xs: [field; n] @P):
    first <- Rounds<n>(claim, xs)
    guard @V first == claim

relation Same of Whole: claim == claim
"

/-- Protocols that have no rule. -/
def unruled : List Nat := characters% "
protocol Walk<n: nat> roles(P, public V)(claim: field @all, xs: [field; n] @P):
    for i in 0..n:
        x <- send xs[i] to V
        guard @V x == claim

protocol Each<n: nat> roles(P, public V)(claims: [field; n] @all, x: field @P):
    for i in 0..n:
        out <- Round<n>(claims[i], x)

protocol All<n: nat> roles(P, public V)(claims: [field; n] @all, x: field @P):
    () <- Each<n>(claims, x)
"

/-- Two records, one of them over the line. -/
def schemes : List Nat := characters% "
scheme Line of Whole:
    relation = Same
    deployment = line(purpose = \"\\x07\", format = 0):
        line = transport 1 (slot = 64, hash = \"sha2-256.mgf1\")
        arithmetic = arithmetic 1 (modulus = 2147483647, bytes = 4)
    goal soundness <= (line::queries + n) * (2 / 2147483647)
    goal completeness <= 0

scheme Alone of Whole:
    relation = Same
    deployment = transcript(format = 0)
    goal completeness <= 0
"

def small : List Printed :=
  printed (head ++ unruled ++ schemes)

/-! ## Which modules there are -/

#guard small.map (·.name) = ["Functions", "Decisions", "Decided", "Steps", "Nodes", "Rules",
  "SpokenSteps", "SpokenRules", "Stated", "Records", "SpokenRecords", "Published"]
-- A text without a scheme has no record.
#guard (printed head).map (·.name) = ["Functions", "Decisions", "Decided", "Steps", "Nodes",
  "Rules", "SpokenSteps", "SpokenRules"]

/-- The lines of a module. -/
def linesOf (name : String) (modules : List Printed := small) : List String :=
  ((modules.find? (·.name = name)).map (·.source.splitOn "\n")).getD []

-- The rules stand beside the namespace of the data, and what is published stands in it.
#guard (small.filter fun one => (linesOf one.name).contains "namespace One.SmallRules").length = 11
#guard (linesOf "Published").contains "namespace One.Small.Published"
-- What the author proves is imported in private.
#guard small.flatMap (linesOf ·.name |>.filter (·.startsWith "import ")) =
  ["import One.Small.Author.Given", "import One.Small.SpokenRecords"]
#guard small.all fun one => (linesOf one.name).contains ("`just data` writes this module from " ++
  "`small.quod`, the text beside it, and nothing here is written by")

/-! ## Each line has the width, and the marks of the printer are gone -/

#guard small.all fun one => (linesOf one.name).all (·.length ≤ width)
#guard small.all fun one => !one.source.toList.any "‽⌂␣⏎".toList.contains
#guard small.all fun one => computedBy one.source = []

/-! ## What is left out -/

#guard (small.map fun one => (one.name, one.missing)).filter (!·.2.isEmpty) = [
  ("Functions", ["`low` has no typed code: it has no body.",
    "`high` has no typed code: it has no body.",
    "`agree` has no typed code: an equality of sequences."]),
  ("Nodes", ["`Walk` has no rule here: it calls nothing and is no round.",
    "`Each` has no rule here: it has a loop over an array that the verifiers hold.",
    "`All` has no rule here: it calls `Each`."]),
  ("Rules", ["`Walk` has no rule here: it calls nothing and is no round.",
    "`Each` has no rule here: it has a loop over an array that the verifiers hold.",
    "`All` has no rule here: it calls `Each`."]),
  ("SpokenRules", [
    "`Each` has no speaking rule here: it has a loop over an array that the verifiers hold.",
    "`All` has no speaking rule here: it calls `Each`."]),
  ("SpokenRecords", ["The goal of completeness of `Alone` has no statement here: the record is " ++
    "not over the line and one unit that code is over."]),
  ("Published", ["The goal of completeness of `Alone` has no statement here: the record is not " ++
    "over the line and one unit that code is over."])]
-- The loop has a rule where its rounds read one claim, and so has what calls it.
#guard (printed (head ++ characters% "
protocol Each<n: nat> roles(P, public V)(claim: field @all, x: field @P):
    for i in 0..n:
        out <- Round<n>(claim, x)

protocol All<n: nat> roles(P, public V)(claim: field @all, x: field @P):
    () <- Each<n>(claim, x)
")).map (·.missing.length) = [3, 0, 0, 0, 0, 0, 0, 0]

/-! ## Some declarations -/

/-- A declaration of a module, from the line that starts so up to the next empty line. -/
def declared (name start : String) (modules : List Printed := small) : List String :=
  ((linesOf name modules).dropWhile (!·.startsWith start)).takeWhile (· ≠ "")

/-- The statement of a declaration whose proof begins with a law. -/
def stated (name start : String) : List String :=
  (declared name start).takeWhile (!·.startsWith "  .")

-- A parameter by the name of the field has a number behind it, and the state after the loop, which
-- is used twice, a name.
#guard declared "Functions" "def total " = [
  "def total (i : Nat) (F2 : Nat → F) (x : F) : F :=",
  "  let y := stateAt (fun j s => s + F2 j * x) ((0 : Nat) : F) i",
  "  y * y"]

#guard declared "Decisions" "def Round.decision " = [
  "def Round.decision (count2 : Nat) (claim : F) (wire : F × F × Unit) : Option F :=",
  "  if Round.check count2 claim wire.1 then some (wire.1 + wire.2.1) else none"]

-- An author counts the coins that pass.
#guard stated "Rules" "noncomputable def Round.sound_few " = [
  "noncomputable def Round.sound_few (count2 : Nat) {count : Nat} {valid : Element I → Prop}",
  "    {holds : Element I → Prop}",
  "    (few : ∀ (claim : Element I) (message : Element I), ¬ valid claim →",
  "        {coin : Element I | Round.check (F := Element I) count2 claim message = true ∧ holds",
  "        (message + coin)}.ncard ≤ count) :",
  "    Round.Evidence answers count2 valid holds " ++
    "((count : ENNReal) / (Nat.card (Element I) : ENNReal))",
  "        :="]

-- An author gives the invariant of a loop.
#guard stated "Rules" "noncomputable def Rounds.sound " = [
  "noncomputable def Rounds.sound (n : Nat) {largest : ENNReal} " ++
    "{kept : (i : Nat) → Element I → Prop}",
  "    (round : ∀ i, i < n → Round.Evidence answers n (kept i) (kept (i + 1)) largest)",
  "    : Rounds.Evidence answers n (kept 0) (kept n) largest :="]

-- The check after the call reads the claim before it, so what is asked of the call is asked at it.
#guard stated "Rules" "noncomputable def Whole.sound " = [
  "noncomputable def Whole.sound (n : Nat) {largest : ENNReal} " ++
    "{valid : Element I → Element I → Prop}",
  "    (rounds2 : ∀ claim, Rounds.Evidence answers n (valid claim)",
  "        (fun output => Whole.check (F := Element I) n claim output = true) largest)",
  "    : Whole.Evidence answers n (fun claim => valid claim claim) (fun _ => True) largest :="]

/-- The line in which a theorem of the rules leaves out what it has no use of. -/
def leftOut (modules : List Printed) (title : String) (name : String := "Rules") : List String :=
  ((modules.filter (·.name = name)).flatMap (·.source.splitOn "\n\n")).flatMap fun one =>
    let lines := one.splitOn "\n"
    if lines.any (·.startsWith s!"theorem {title} ") then lines.filter (·.startsWith "omit ")
    else []

-- The check of `Whole` compares and computes nothing, so what stands before the call is no matter
-- of a ring.
#guard leftOut small "Whole.start" = ["omit [Declared v] [Ring (Element I)] [OfRing I] " ++
  "[∀ type, SampleableType (CoinOf I type)] in"]
#guard leftOut (printed <| head ++ characters% "
protocol Squared<n: nat> roles(P, public V)(claim: field @all, xs: [field; n] @P):
    first <- Rounds<n>(claim, xs)
    guard @V first * claim == claim
") "Squared.start" = ["omit [Declared v] [OfRing I] [∀ type, SampleableType (CoinOf I type)] in"]
-- A name that a proof binds is no use of the function of the text that has this name.
#guard leftOut small "Rounds.nodes_given" = ["omit [Ring (Element I)] [OfRing I] in"]

#guard declared "SpokenRules" "abbrev Rounds.Passes " = [
  "abbrev Rounds.Passes {F : Type} [Ring F] [DecidableEq F] (n : Nat) (claim : F) " ++
    "(witness : Nat → F)",
  "    (holds : F → Unit → Prop) : Prop :=",
  "  ∃ kept : (i : Nat) → F → Prop,",
  "      kept 0 claim ∧",
  "      (∀ i, i < n → ∀ state, kept i state → Round.Passes n state (witness i) fun output _ => " ++
    "kept",
  "          (i + 1) output) ∧",
  "      ∀ last, kept n last → holds last ()"]

#guard declared "Stated" "noncomputable def Line.bound " = [
  "noncomputable def Line.bound (n : Nat) (budget : Budget) : ENNReal :=",
  "  (budget key% \"line.queries\" + n) * ((2 : Nat) / (Primes.mersenne : Nat))"]

/-! ## Names that the printer has for variables -/

/-- A function and a protocol with the names of variables, two with words of Lean for names, two
with names that the printed terms have of the unit, and a loop whose last value nothing reads. -/
def taken : List Printed :=
  printed <| head ++ characters% "
def known(x: field, y: field) -> bool: x == y
def open(x: field) -> field: x
def ring(x: field) -> field: x

protocol Named<n: nat> roles(P, public V)(claim: field @all, xs: [field; n] @P):
    first <- Rounds<n>(claim, xs)
    guard @V known(first, claim)

protocol Left<n: nat> roles(P, public V)(claim: field @all, xs: [field; n] @P):
    mut state = claim
    for i in 0..n:
        next <- Round<n>(state, xs[i])
        state := next

protocol held<n: nat> roles(P, public V)(claim: field @all, xs: [field; n] @P):
    () <- Named<n>(claim, xs)

protocol section<n: nat> roles(P, public V)(claim: field @all, xs: [field; n] @P):
    () <- Named<n>(claim, xs)

protocol past<n: nat> roles(P, public V)(claim: field @all, xs: [field; n] @P):
    () <- Named<n>(claim, xs)
"

-- The function stands under its own name, and with its namespace where a variable has the name.
#guard (linesOf "Decisions" taken).any (·.contains "if known out claim then some () else none")
#guard (linesOf "Steps" taken).filter (·.contains "known (F := Element I)") =
  ["      SmallRules.known (F := Element I) output claim = true :="]
#guard taken.flatMap (·.missing) = ["`low` has no typed code: it has no body.",
  "`high` has no typed code: it has no body.",
  "`agree` has no typed code: an equality of sequences.",
  "`open` has no typed code: its name is a word of the printed terms.",
  "`ring` has no typed code: its name is a word of the printed terms.",
  "`held` has no typed code: its name is a word of the printed terms.",
  "`section` has no typed code: its name is a word of the printed terms."]
-- Nothing printed has the name of a protocol alone.
#guard !(declared "SpokenRules" "theorem past.spoken " taken).isEmpty
#guard (linesOf "SpokenRules" taken).contains "        fun _ _ _ =>"

end

end QuodTests.Cli.Rules.Modules
