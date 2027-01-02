module

public meta import QuodTests.Cli.Rules.Modules

/-!
# The modules that are printed of a text over a unit with two types

The unit has numbers, which a coin is drawn from, and vectors over them, and a use of it gives two
numbers over which an author proves. So the printer writes a letter for each of the two types with
the classes of Lean between them, and it writes the product of a number and a vector as a multiple.
It reads which function stands under an operator, and between values of which types, from the record
of the unit and from what the unit declares.

Lean finds a type from a value of it alone. So a function has the letter of a type written where no
argument is of it, and each value that is drawn has its type.
-/

namespace QuodTests.Cli.Rules.TwoTypes

open Quod.Datum Quod.Frontend QuodTests.Frontend Quod.Cli.Rules
open QuodTests.Cli.Rules.Modules (place linesOf declared leftOut unkept)

public meta section

/-! ## The unit -/

def number : Ty := .primitive key% "number"
def vector : Ty := .primitive key% "vector"

/-- A third type stands in no operation between the two. -/
def vectors : Vocabulary where
  types := [⟨key% "tag", false⟩, ⟨key% "number", true⟩, ⟨key% "vector", false⟩]
  functions := [Units.function key% "number.of" [.nat] number,
    Units.function key% "number.add" [number, number] number,
    Units.function key% "vector.add" [vector, vector] vector,
    Units.function key% "vector.tag" [vector] (.primitive key% "tag"),
    Units.function key% "number.power" [number, number] number,
    Units.function key% "vector.scale" [number, vector] vector]
  operations := []
  kinds := []

def space : UnitData := ⟨⟨key% "space", 1⟩, vectors, vectors⟩

/-- Two of its functions stand under `+`, and the one under `^` has no term in the printer. -/
def spaceRecord : UnitRecord :=
  { Units.record space [(.plus, key% "number.add"), (.power, key% "number.power"),
      (.plus, key% "vector.add"), (.times, key% "vector.scale")] with
    settings := [key% "size", key% "dimension", key% "bytes"] }

/-- What the printer is told of it: a module `V` over a ring `K`. -/
local instance : Algebra where
  unit := space
  record := spaceRecord
  space := `Library.Space
  types := [{
      key := key% "number", letter := "K", name := "Number"
      atNumbers := fun number => apply "Residue" [number key% "size"] }, {
      key := key% "vector", letter := "V", name := "Vector"
      atNumbers := fun number => apply "Row" [number key% "size", number key% "dimension"] }]
  classes := [{ name := "Ring", given := "Field", letters := ["K"] },
    { name := "AddCommGroup", letters := ["V"] }, { name := "Module", letters := ["K", "V"] }]
  operations := "operations"
  lawful := "OfModule"
  ofNatural := some key% "number.of"
  numbers := [(key% "size", .prime), (key% "dimension", .positive)]
  counted := key% "size"
  carried number := [number key% "size", number key% "dimension"]
  instances := [`Library.Space.Module]
  primesModule := `Library.Primes
  primes := [(7, "Primes.seven")]
  words := {
    unit := "the space"
    lawful := "that of a module"
    any := "any module"
    given := "any field `K` and any vector space `V` over it"
    atNumbers := "the rows of residues of a prime" }

/-! ## The text -/

/-- What is printed of a text, and of one that is refused the reason in the place of a module. -/
def printed (text : List Nat) : List Printed :=
  match elaborateWith [space] text (spaceRecord :: Schemes.records) with
  | .ok made => modulesOf made place
  | .error refusal => [⟨"refused", "", [refusal.rule.message]⟩]

/-- The prover of `Blind` and that of `Alone` sample numbers of their own. The claim of the first is
a vector alone, and nothing reads its last coin. `Twice` calls and checks nothing. -/
def text : List Nat := characters% "module small
use space 1

def double(x: vector) -> vector: number::of(2) * x
def moved(x: vector, y: vector, a: number) -> vector: double(x) + a * y
def raised(a: number, b: number) -> number: a ^ b
def tagged(x: vector, y: vector) -> bool: vector::tag(x) == vector::tag(y)
def ring(x: vector) -> vector: x
def operations(x: vector) -> vector: x

protocol Blind roles(P, public V)(x: vector @all) -> (next: vector @all):
    own @P <- sample number
    said <- send own * x to V
    guard @V said == x
    r <- draw number from V to P
    s <- draw number from V to P
    return said + r * x

protocol Blinds<n: nat> roles(P, public V)(x: vector @all):
    mut state = x
    for i in 0..n:
        next <- Blind(state)
        state := next
    guard @V state == x

protocol Alone roles(P, public V)():
    own @P <- sample number
    said <- send own to V
    guard @V said + said == said

protocol Twice roles(P, public V)():
    () <- Alone()
    () <- Alone()

relation Same of Blinds: x + x == x
"

/-- A record of the text over the line and the unit at a size. -/
def scheme (size : List Nat) : List Nat :=
  characters% "
scheme Line of Blinds:
    relation = Same
    deployment = line(purpose = \"\\x07\", format = 0):
        line = transport 1 (slot = 64, hash = \"sha2-256.mgf1\")
        space = space 1 (size = " ++ size ++ characters% ", dimension = 3, bytes = 1)
    goal soundness <= (line::queries + n) * (2 / " ++ size ++ characters% ")
    goal completeness <= 0
"

def spaces : List Printed :=
  printed (text ++ scheme (characters% "7"))

#guard spaces.length = 12
#guard spaces.all fun one => (linesOf one.name spaces).all (·.length ≤ width)
#guard spaces.all fun one => !one.source.toList.any "‽⌂␣⏎".toList.contains
#guard spaces.all fun one => computedBy one.source = []

/-! ## Its functions -/

#guard (linesOf "Functions" spaces).contains
  "variable {K V : Type} [Ring K] [AddCommGroup V] [Module K V]"

-- The functions stand in the order of the operators, and the one of a natural behind them.
#guard declared "Functions" "def double.typed " spaces = [
  "def double.typed : Function primitives where",
  "  parameters := [.primitive key% \"vector\"]",
  "  result := .primitive key% \"vector\"",
  "  body :=",
  "    .compute (.natural 2) <|",
  "    .compute (.function (.at 4 rfl) [] (.at [0] rfl)) <|",
  "    .compute (.function (.at 3 rfl) [] (.at [0, 2] rfl)) <|",
  "    .result (.at 0 rfl)"]

-- No argument of `double` is a number.
#guard declared "Functions" "def double " spaces = ["def double (x : V) : V :=",
  "  ((2 : Nat) : K) • x"]
#guard declared "Functions" "def moved " spaces = [
  "def moved (x : V) (y : V) (a : K) : V :=", "  double (K := K) x + a • y"]

-- The printed terms have the functions of this unit by the name `operations`, and none has the name
-- `ring`.
#guard spaces.flatMap (·.missing) = ["`raised` has no typed code: the function `number.power`.",
  "`tagged` has no typed code: the function `vector.tag`.",
  "`operations` has no typed code: its name is a word of the printed terms."]

/-! ## Its protocols -/

-- A rule asks for every value that is sampled and for every coin.
#guard (declared "SpokenRules" "theorem Blind.spoken " spaces).take 4 = [
  "theorem Blind.spoken (claim : Vector I) (witness : Unit) {holds : Vector I → Unit → Prop}",
  "    (passes : ∀ own : Number I, Blind.check (V := Vector I) claim (own • claim) = true)",
  "    (ended : ∀ own coin _ : Number I, holds (own • claim + coin • claim) ())",
  "    : Blind.Spoken answers claim witness holds :="]
#guard declared "SpokenRules" "abbrev Blind.Passes " spaces = [
  "abbrev Blind.Passes {K V : Type} [Ring K] [AddCommGroup V] [Module K V] [DecidableEq K]",
  "    [DecidableEq V] (claim : V) (_ : Unit) (holds : V → Unit → Prop) : Prop :=",
  "  ∀ own : K, Blind.check claim (own • claim) = true ∧",
  "      ∀ coin : K, ∀ _ : K, holds (own • claim + coin • claim) ()"]

-- What calls it says which numbers are meant, for no argument is one.
#guard (declared "SpokenRules" "abbrev Blinds.Passes " spaces).any
  (·.contains "kept i state → Blind.Passes (K := K) state witness fun output _ => kept")

-- A protocol without vectors has the letter and the classes of the numbers alone.
#guard declared "SpokenRules" "abbrev Alone.Passes " spaces = [
  "abbrev Alone.Passes {K : Type} [Ring K] [DecidableEq K] (_ : Unit) (_ : Unit) : Prop :=",
  "  ∀ own : K, Alone.check own = true"]

-- The rule of `Twice` has no use of what the unit means. The check of `Alone` adds two numbers, so
-- `Alone` passes by the law of the unit, which is over both types, and so does `Twice`.
#guard leftOut spaces "Twice.spoken" "SpokenRules" = ["omit [Ring (Number I)] " ++
  "[AddCommGroup (Vector I)] [Module (Number I) (Vector I)] [OfModule I] in"]
#guard !(declared "SpokenRules" "theorem Twice.Passes.spoken " spaces).isEmpty
#guard leftOut spaces "Twice.Passes.spoken" "SpokenRules" = []
#guard declared "SpokenRules" "abbrev Twice.Passes " spaces = [
  "abbrev Twice.Passes {K : Type} [Ring K] [DecidableEq K] (claim : Unit) (witness : Unit) : " ++
    "Prop :=",
  "  Alone.Passes (K := K) claim witness ∧",
  "      Alone.Passes (K := K) claim witness"]

/-! ## Its records -/

-- An author proves over both numbers, each with what is asked of it, and the bytes are those of the
-- text.
#guard declared "Records" "structure Line.Says " spaces = [
  "structure Line.Says (size dimension : Nat) [Fact size.Prime] [NeZero dimension] (n : Nat)",
  "    (relation : Row size dimension → Unit → Prop) : Prop where",
  "  same : ∀ (claim : Row size dimension) (known : Unit),",
  "      Same (V := Row size dimension) n claim () = true ↔",
  "        relation claim known",
  "  /-- The text uses the unit at these numbers. -/",
  "  over : OverLine.overUnit Line.scheme 64 (Space.unitAt size dimension 1) = true :=",
  "      by decide +kernel"]
#guard declared "Stated" "noncomputable def Line.bound " spaces = [
  "noncomputable def Line.bound (n : Nat) (budget : Budget) : ENNReal :=",
  "  (budget key% \"line.queries\" + n) * ((2 : Nat) / (Primes.seven : Nat))"]

-- The library has no name for the dimension. The record has one, that of the setting in the text,
-- and the number is written out there alone.
#guard declared "Stated" "abbrev Line.dimension " spaces = [
  "abbrev Line.dimension : Nat :=",
  "  3"]
#guard (declared "Stated" "abbrev Line.size " spaces).isEmpty
#guard (" ".intercalate (linesOf "Published" spaces)).contains
  "(Space.carrier Primes.seven Line.dimension)"
#guard (" ".intercalate (linesOf "Published" spaces)).contains
  "One for which the library has no name has that of its setting in the text behind `R`"

-- The relation of `Line` is of vectors alone, and an author writes it over these.
#guard (" ".intercalate (linesOf "Published" spaces)).contains
  "over those whose values it has of any field `K` and any vector space `V` over it, as"

-- Where the library names no prime for the one of the text, nothing is published.
#guard (printed (text ++ scheme (characters% "11"))).map (·.missing.length) =
  [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]
#guard (printed (text ++ scheme (characters% "11"))).getLast?.map (·.missing.eraseDups) =
  some ["The library names no prime for the `size` of `Line`."]
#guard ["abbrev Line.size ", "abbrev Line.dimension "].all fun start =>
  (declared "Stated" start (printed (text ++ scheme (characters% "11")))).isEmpty

-- The printer keeps the names of this unit too. What is left is of no library.
#guard unkept (text ++ scheme (characters% "7")) spaces = ["Library", "One", "expose", "key",
  "meaning", "kernel", "sizes", "type", "steps", "blind", "blind_le", "blind_gives", "loop_step",
  "loop_gives", "alone1", "alone2", "alone1_le", "alone1_gives", "alone2_le", "alone2_gives",
  "path", "indices", "round", "here_claim", "at_output", "here_state", "at_state", "here_last",
  "at_claim", "at_last", "validAlone1", "validAlone2", "alone", "Same_value", "computes", "proof",
  "spoken"]

end

end QuodTests.Cli.Rules.TwoTypes
