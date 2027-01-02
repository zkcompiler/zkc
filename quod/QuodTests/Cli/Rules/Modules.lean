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

/-- What is printed of a text, and of one that is refused the reason in the place of a module. -/
def printed (text : List Nat) : List Printed :=
  match elaborateWith [arithmetic] text records with
  | .ok made => modulesOf made place
  | .error refusal => [⟨"refused", "", [refusal.rule.message]⟩]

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

/-- Protocols that have a speaking rule and no rule of soundness, each for a reason of its own. -/
def unsound : List Nat := characters% "
protocol Coin roles(P, public V)(claim: field @all) -> (out: field @all):
    r <- draw field from V to P
    return claim + r

protocol Sends<n: nat> roles(P, public V)(claim: field @all, xs: [field; n] @P):
    first <- Rounds<n>(claim, xs)
    x <- send first + claim from P to V
    guard @V x == claim

protocol Late<n: nat> roles(P, public V)(claim: field @all, xs: [field; n] @P):
    first <- Rounds<n>(claim, xs)
    second <- Coin(first)

protocol Coins<n: nat> roles(P, public V)(claim: field @all):
    mut state = claim
    for i in 0..n:
        for j in 0..n:
            next <- Coin(state)
            state := next

protocol Behind<n: nat> roles(P, public V)(claim: field @all, xs: [field; n] @P):
    mut state = claim
    for i in 0..n:
        next <- Round<n>(state, xs[i])
        state := next + claim

protocol After<n: nat> roles(P, public V)(claim: field @all, xs: [field; n] @P):
    mut state = claim
    for i in 0..n:
        for j in 0..n:
            next <- Round<n>(state, xs[i])
            state := next
        state := state + claim

protocol Within<n: nat> roles(P, public V)(claim: field @all, xs: [field; n] @P):
    mut state = claim
    for i in 0..n:
        for j in 0..n:
            next <- Round<n>(state + claim, xs[i])
            state := next

protocol Around<n: nat> roles(P, public V)(claim: field @all, xs: [field; n] @P):
    mut state = claim
    for i in 0..n:
        for j in 0..n:
            next <- Round<n>(state, xs[i])
            state := next
    guard @V state == claim
"

#guard ((printed (head ++ unsound)).filter (·.name = "Rules")).flatMap (·.missing) = [
  "`Sends` has no rule here: it says or draws something beside a call or a loop.",
  "`Late` has no rule here: a call or a loop stands in it before one that starts at a coin.",
  "`Coins` has no rule here: a loop that starts at a coin stands in it in another loop.",
  "`Behind` has no rule here: behind a call in a loop it reads a value from before the loop.",
  "`After` has no rule here: behind a loop in a loop it reads a value from before the loop.",
  "`Within` has no rule here: in a loop in a loop it reads a value from before the loop.",
  "`Around` has no rule here: the invariant of a loop with a loop in it reads a value from " ++
    "before it."]
#guard ((printed (head ++ unsound)).filter (·.name = "SpokenRules")).flatMap (·.missing) = []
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
def stated (name start : String) (modules : List Printed := small) : List String :=
  (declared name start modules).takeWhile (!·.startsWith "  .")

-- A parameter by the name of the field has a prime behind it, and the state after the loop, which
-- is used twice, a name.
#guard declared "Functions" "def total " = [
  "def total (i : Nat) (F' : Nat → F) (x : F) : F :=",
  "  let y := stateAt (fun j s => s + F' j * x) ((0 : Nat) : F) i",
  "  y * y"]

#guard declared "Decisions" "def Round.decision " = [
  "def Round.decision (count' : Nat) (claim : F) (wire : F × F × Unit) : Option F :=",
  "  if Round.check count' claim wire.1 then some (wire.1 + wire.2.1) else none"]

-- An author counts the coins that pass.
#guard stated "Rules" "noncomputable def Round.sound_few " = [
  "noncomputable def Round.sound_few (count' : Nat) {count : Nat} {valid : Element I → Prop}",
  "    {holds : Element I → Prop}",
  "    (few : ∀ (claim : Element I) (message : Element I), ¬ valid claim →",
  "        {coin : Element I | Round.check (F := Element I) count' claim message = true ∧ holds",
  "        (message + coin)}.ncard ≤ count) :",
  "    Round.Evidence answers count' valid holds " ++
    "((count : ENNReal) / (Nat.card (Element I) : ENNReal))",
  "        :="]

/-- Truth values: functions of them alone and with an equality, and a round whose check and whose
result have some. -/
def truthful : List Printed :=
  printed <| head ++ characters% "
def one_of(x: bool, y: bool) -> bool:
    return bool::and(bool::or(x, y), bool::not(bool::and(x, y)))

def turned(x: field, y: field, b: bool) -> bool:
    return bool::not(b) == bool::not(x == y)

protocol Tells roles(P, public V)(claim: bool @all, own: field @P) -> (next: bool @all):
    a <- send own to V
    r <- draw bool from V to P
    guard @V bool::or(a == field::of(0), bool::not(bool::or(r, claim)))
    return bool::and(claim, r)
"

-- They are operators of Lean, with the brackets that these need.
#guard declared "Functions" "def one_of " truthful = [
  "def one_of (x : Bool) (y : Bool) : Bool :=",
  "  (x || y) && !(x && y)"]
#guard declared "Functions" "def turned " truthful = [
  "def turned [DecidableEq F] (x : F) (y : F) (b : Bool) : Bool :=",
  "  decide ((!b) = (!decide (x = y)))"]
-- In typed code each is known by its place among the three.
#guard (declared "Functions" "def one_of.typed " truthful).drop 4 = [
  "    .compute (.truth (.at 0 rfl) (.at [1, 0] rfl)) <|",
  "    .compute (.truth (.at 1 rfl) (.at [2, 1] rfl)) <|",
  "    .compute (.truth (.at 2 rfl) (.at [0] rfl)) <|",
  "    .compute (.truth (.at 1 rfl) (.at [2, 0] rfl)) <|",
  "    .result (.at 0 rfl)"]
#guard (declared "Decisions" "def Tells.check " truthful).drop 1 = [
  "  decide (message = ((0 : Nat) : F)) || !(coin || claim)"]
#guard stated "Rules" "noncomputable def Tells.sound_few " truthful = [
  "noncomputable def Tells.sound_few {count : Nat} {valid : Bool → Prop} {holds : Bool → Prop}",
  "    (few : ∀ (claim : Bool) (message : Element I), ¬ valid claim →",
  "        {coin : Bool | Tells.check (F := Element I) claim message coin = true ∧ holds",
  "        (claim && coin)}.ncard ≤ count) :",
  "    Tells.Evidence answers valid holds ((count : ENNReal) / (Nat.card Bool : ENNReal)) :="]

/-- Rounds in which something is said after a coin: in the first something is said before the coin
too, and both answers are read. In the second nothing reads the answer, and the third has a second
coin. -/
def answered : List Printed :=
  printed <| head ++ characters% "
protocol Answers<n: nat> roles(P, public V)(claim: field @all, own: field @P) -> (
        next: field @all):
    a <- send own to V
    r <- draw field from V to P
    b <- send own + r to V
    guard @V a + r == b
    c <- send own to V
    return b * c

protocol Unheard roles(P, public V)(claim: field @all) -> (next: field @all):
    r <- draw field from V to P
    a <- send claim from P to V
    return claim + r

protocol Again roles(P, public V)(claim: field @all) -> (next: field @all):
    r <- draw field from V to P
    a <- send claim from P to V
    s <- draw field from V to P
    return a * r + s
"

-- The coins are counted after which something can be said that passes. What is said before the coin
-- is given first, and what is said after it is in the count.
#guard stated "Rules" "noncomputable def Answers.sound_few " answered = [
  "noncomputable def Answers.sound_few (n : Nat) {count : Nat} {valid : Element I → Prop}",
  "    {holds : Element I → Prop}",
  "    (few : ∀ (claim : Element I) (message1 : Element I), ¬ valid claim →",
  "        {coin : Element I | ∃ (message2 : Element I) (message3 : Element I), Answers.check",
  "        (F := Element I) n message1 coin message2 = true ∧ holds (message2 * message3)}.ncard ≤",
  "        count) :",
  "    Answers.Evidence answers n valid holds " ++
    "((count : ENNReal) / (Nat.card (Element I) : ENNReal)) :="]
#guard ((stated "Rules" "noncomputable def Unheard.sound_few " answered).drop 2).take 2 = [
  "    (few : ∀ (claim : Element I), ¬ valid claim →",
  "        {coin : Element I | ∃ (_message : Element I), holds (claim + coin)}.ncard ≤ count) :"]
-- A round with two coins has the rule for what an author says of a round, and no count.
#guard (["sound ", "sound_few "].map fun name =>
  (declared "Rules" s!"noncomputable def Again.{name}" answered).isEmpty) = [false, true]

/-- A round that gives an index, a protocol that calls it, and a round whose prover says one. -/
def indexed : List Printed :=
  printed <| head ++ characters% "
protocol Place<n: nat> roles(P, public V)(claim: index<n + 1> @all) -> (next: index<n + 1> @all):
    r <- draw field from V to P
    return claim

protocol Calls<n: nat> roles(P, public V)(claim: index<n + 1> @all):
    next <- Place<n>(claim)

protocol Tells<n: nat> roles(P, public V)(claim: index<n + 1> @all, x: field @all):
    said <- send (claim, x) from P to V
    guard @V said.0 == claim
"

-- A function gives a natural for an index, and nothing says that it is below the bound.
#guard ((indexed.filter (·.name = "Functions")).flatMap (·.missing)).drop 3 = [
  "`Place` has no typed code: nothing says that a natural there is below the bound of an `index`.",
  "`Calls` has no typed code: it calls `Place`."]
#guard (indexed.filter (·.name = "SpokenRules")).flatMap (·.missing) = [
  "`Tells` has no speaking rule here: nothing says that a natural there is below the bound of " ++
    "an `index`."]
#guard !(declared "Rules" "noncomputable def Tells.sound " indexed).isEmpty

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

/-- A loop in a loop. -/
def nested : List Printed :=
  printed <| head ++ characters% "
protocol Nested<n: nat, m: nat> roles(P, public V)(claim: field @all, xs: [field; n] @P) -> (
        out: field @all):
    mut state = claim
    for i in 0..n:
        for j in 0..m:
            next <- Round<m>(state, xs[i])
            state := next
    return state
"

-- The invariant of the inner loop has the round of the outer one before its own.
#guard (declared "Rules" "noncomputable def Nested.sound " nested).take 7 = [
  "noncomputable def Nested.sound (n m : Nat) {largest : ENNReal}",
  "    {keptLoop1 : (i : Nat) → Element I → Prop}",
  "    {keptLoop2 : (i : Nat) → (j : Nat) → Element I → Prop}",
  "    (round : ∀ i, i < n → ∀ j, j < m → Round.Evidence answers m (keptLoop2 i j)",
  "        (keptLoop2 i (j + 1)) largest)",
  "    (loop2_gives : ∀ i, i < n → ∀ last, keptLoop1 (i + 1) last → keptLoop2 i m last)",
  "    (loop1_step : ∀ i, i < n → ∀ state, keptLoop2 i 0 state → keptLoop1 i state)"]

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
with names that the printed terms have of the unit, one of each with a name that they have of the
library, a protocol whose name stands behind that of every other, and a loop whose last value
nothing reads, over a natural with the name of a variable. -/
def taken : List Printed :=
  printed <| head ++ characters% "
def known(x: field, y: field) -> bool: x == y
def open(x: field) -> field: x
def ring(x: field) -> field: x
def listed(x: field) -> field: x

protocol Named<n: nat> roles(P, public V)(claim: field @all, xs: [field; n] @P):
    first <- Rounds<n>(claim, xs)
    guard @V known(first, claim)

protocol Left<path: nat> roles(P, public V)(claim: field @all, xs: [field; path] @P):
    mut state = claim
    for i in 0..path:
        next <- Round<path>(state, xs[i])
        state := next

protocol held<n: nat> roles(P, public V)(claim: field @all, xs: [field; n] @P):
    () <- Named<n>(claim, xs)

protocol section<n: nat> roles(P, public V)(claim: field @all, xs: [field; n] @P):
    () <- Named<n>(claim, xs)

protocol past<n: nat> roles(P, public V)(claim: field @all, xs: [field; n] @P):
    () <- Named<n>(claim, xs)

protocol Nat<n: nat> roles(P, public V)(claim: field @all, xs: [field; n] @P):
    () <- Named<n>(claim, xs)

protocol Evidence<n: nat> roles(P, public V)(claim: field @all, xs: [field; n] @P):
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
  "`listed` has no typed code: its name is a word of the printed terms.",
  "`held` has no typed code: its name is a word of the printed terms.",
  "`section` has no typed code: its name is a word of the printed terms.",
  "`Evidence` has no typed code: its name is a word of the printed terms."]
-- Nothing printed has the name of a protocol alone.
#guard ["past", "Nat"].all fun name =>
  !(declared "SpokenRules" s!"theorem {name}.spoken " taken).isEmpty
#guard (declared "Rules" "noncomputable def Left.sound " taken).any
  (·.startsWith "noncomputable def Left.sound (path' : Nat) ")
#guard (linesOf "SpokenRules" taken).contains "        fun _ _ _ =>"

/-! ## Names that the printer keeps

The printed terms have names from Lean, from the libraries and from the unit. They are in lists of
the printer, so that nothing of a text is printed that has one of them. -/

/-- The words in the declarations of a printed module, but for its comments and strings. -/
def terms (one : Printed) : List String :=
  let lines := (one.source.splitOn "\n").filter (!·.startsWith "--")
  let bare := String.join (("\n".intercalate lines).splitOn "/-" |>.map fun piece =>
    (piece.splitOn "-/").getLastD "")
  let outside := (bare.splitOn "\"").zipIdx.filter (·.2 % 2 = 0)
  (wordsOf (fun letter => isLetter letter || letter = '.') (String.join (outside.map (·.1)))).filter
    (· ≠ "")

/-- The names at the head of these words that are no words of the text and that the printer does not
keep. What stands before a colon is bound there or names an argument. -/
def unkept [algebra : Algebra] (text : List Nat) (modules : List Printed) : List String :=
  let said := words (String.ofList (text.map Char.ofNat))
  let kept := algebra.termNames ++ openedSpaces ++ said ++ said.map (s!"{·}'")
  let heads := modules.flatMap fun one =>
    ((terms one).zip ((terms one).drop 2)).filterMap fun (head, after) =>
      if after = ":" then none else some ((head.splitOn ".").headD "")
  heads.eraseDups.filter fun head =>
    head ≠ "" && head.front.isAlpha && !isOwn algebra.ownNames head && !kept.contains head

-- Variables of proofs, fields of records, and what names of the text are made into are left.
#guard unkept (head ++ unruled ++ schemes) small = ["One", "expose", "key", "meaning", "kernel",
  "sizes", "type", "steps", "round", "round_le", "round_gives", "loop_step", "loop_gives",
  "rounds2_le", "rounds2_gives", "path", "indices", "at_output", "here_state", "at_state",
  "here_last", "at_last", "at_claim", "here_claim", "Same_value", "computes", "proof", "spoken"]

/-- What stands right behind the first name in the names of the declarations of a module, without
the numbers of steps and of checks. -/
def behind (one : Printed) : List String :=
  let said := terms one
  (said.zip (said.drop 2)).flatMap fun (before, name) =>
    if !["theorem", "def", "abbrev", "structure"].contains before then [] else
      ((name.splitOn ".").drop 1).take 1 |>.map fun part => (part.takeWhile (!·.isDigit)).toString

-- No protocol and no record has one of these names, and no function the last.
#guard small.all fun one => (behind one).all (ownWords ++ declaredParts ++ ["typed"]).contains

end

end QuodTests.Cli.Rules.Modules
