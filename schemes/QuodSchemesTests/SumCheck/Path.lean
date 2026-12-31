module

import DemonstrandumTests.Support.KernelRfl
import QuodSchemesTests.SumCheck.Text
import QuodSchemesTests.Support.Path
import QuodTests.Support.SourceText
meta import QuodSchemesTests.SumCheck.Text
meta import QuodSchemesTests.Support.Bound
meta import QuodSchemesTests.Support.Path
meta import QuodSchemesTests.Support.RunPath

/-!
# Sum-check, the tree of products and a circuit from their text to their theorems

What `just path` decides without the native tool, at a text whose schemes have static naturals. Each
goal that the text states of a scheme has a theorem, which is over the static naturals of the scheme
and is taken at those that the command is given. The kernel decides this at the naturals that stand
here, one choice for each scheme. A theorem that has the naturals in another order is found where
they are equal, and one over another number of them is not found. One that is about one instance is
found where the scheme is at its naturals.

How the command reads static naturals from a word, up to which size it takes a scheme at them, and
what it refuses are compared with what it says, among them a size at which the record makes no
instance. The lines on the goals are compared as they are printed, and so are those of the text with
a smaller bound, with another relation and with another purpose. All this comes from compiled code,
as in the command.
-/

namespace QuodSchemesTests.SumCheck.Path

open Demonstrandum Quod.Datum Quod.Frontend QuodSchemes.SumCheck QuodSchemesTests.Support.Path
open QuodSchemesTests.Support.Bound (Magnitude magnitudeAt)

set_option maxRecDepth 100000

/-- The text of the schemes. -/
local macro "text%" : term =>
  `(file_characters% "../../QuodSchemes/SumCheck/sum_check.quod")

/-- The text with one passage changed. -/
local macro "changed% " old:str new:str : term =>
  `(changed_characters% "../../QuodSchemes/SumCheck/sum_check.quod" $old $new)

/-! ## The kernel finds the theorems

The schemes of the text are those of its data (`Text.schemes_text`), so no text is read here. The
kernel makes the instance and the prover of each at static naturals, and looks up the theorem of
each goal as the command does. -/

/-- Whether each goal of a scheme has a theorem, and the theorems, each with the naturals that it is
taken at. -/
def decided (made : Placed) : Bool × List (String × List (String × Nat)) :=
  (made.proved, made.goals.filterMap fun (_, found) => found.map fun one =>
    (one.name, one.arguments))

/-- What the command decides so of a scheme of the text. -/
def ofText (name : String) (naturals : List Nat) :
    Option (Bool × List (String × List (String × Nat))) :=
  ((placeIn text% name naturals).toOption.map (·.2.2)).map decided

theorem ofText_eq (name : String) (naturals : List Nat) :
    ofText name naturals = ((Text.schemes.find? (·.name = Key.ofName name)).bind fun made =>
      (place made naturals).toOption).map decided :=
  congrArg (·.map decided) (placeIn_eq Text.schemes_text name naturals)

/-- **Both goals of `Table` are proved**, here at four rows of two columns. -/
theorem table : ofText "Table" [2, 2] = some (true, [
    ("QuodSchemes.SumCheck.Published.Table.sound_goal", [("d", 2), ("n", 2)]),
    ("QuodSchemes.SumCheck.Published.Table.complete_goal", [("d", 2), ("n", 2)])]) :=
  (ofText_eq ..).trans (by kernel_rfl)

/-- **Both goals of `Tree`**, at four inputs. -/
theorem tree : ofText "Tree" [2] = some (true, [
    ("QuodSchemes.SumCheck.Published.Tree.sound_goal", [("n", 2)]),
    ("QuodSchemes.SumCheck.Published.Tree.complete_goal", [("n", 2)])]) :=
  (ofText_eq ..).trans (by kernel_rfl)

/-- **Both goals of `CircuitAt`**, at one layer of two gates. -/
theorem circuitAt : ofText "CircuitAt" [1, 1] = some (true, [
    ("QuodSchemes.SumCheck.Published.CircuitAt.sound_goal", [("w", 1), ("n", 1)]),
    ("QuodSchemes.SumCheck.Published.CircuitAt.complete_goal", [("w", 1), ("n", 1)])]) :=
  (ofText_eq ..).trans (by kernel_rfl)

/-- **Both goals of `Circuit`**, at one layer of two gates. -/
theorem circuit : ofText "Circuit" [1, 1] = some (true, [
    ("QuodSchemes.SumCheck.Published.Circuit.sound_goal", [("w", 1), ("n", 1)]),
    ("QuodSchemes.SumCheck.Published.Circuit.complete_goal", [("w", 1), ("n", 1)])]) :=
  (ofText_eq ..).trans (by kernel_rfl)

/-- So **each goal that the text states is published of the instance that the command makes**. -/
theorem published_of_text {name : String} {naturals : List Nat} {made : Placed}
    {theorems : List (String × List (String × Nat))}
    (takes : (placeIn text% name naturals).toOption.map (·.2.2) = some made)
    (proved : ofText name naturals = some (true, theorems)) :
    made.scheme.goals ≠ [] ∧ ∀ goal ∈ made.scheme.goals, GoalPublished QuodLibrary.catalogue
      made.whole made.prover made.scheme.relation goal := by
  rw [ofText, takes] at proved
  exact published_of_proved (congrArg Prod.fst (Option.some.inj proved))

example {made : Placed}
    (takes : (placeIn text% "Circuit" [1, 1]).toOption.map (·.2.2) = some made) :
    ∀ goal ∈ made.scheme.goals, GoalPublished QuodLibrary.catalogue made.whole made.prover
      made.scheme.relation goal :=
  (published_of_text takes circuit).2

/-- With an error that counts the queries alone, the goals of `Table` have no theorem. -/
example : (place { Text.schemes[0] with
      goals := Table.goals.map ({ · with error := .count key% "line.queries" }) }
        [2, 2]).toOption.map decided = some (false, []) := by kernel_rfl

/-! ## The naturals that a theorem is taken at

They are the static naturals of the scheme, in their order. The theorems here say the goals of
`Table` in other ways than the library does. -/

/-- The soundness over the two naturals in another order. -/
theorem exchanged (n d : Nat)
    (made : (Table.scheme.made [d, n] QuodLibrary.catalogue QuodLibrary.provers).isSome = true)
    (covered : QuodSchemes.OverLine.covers Table.scheme [d, n]
      (d / QuodLibrary.Arithmetic.Primes.p25519) Table.goals[0].error = true) (prover : Resolved) :
    GoalPublished QuodLibrary.catalogue
      ((Table.scheme.made [d, n] QuodLibrary.catalogue QuodLibrary.provers).get made).1 prover
      Table.relation Table.goals[0] :=
  Published.Table.sound_goal d n made covered prover

/-- The soundness with two rows, over the columns alone. -/
theorem inTwoRows (d : Nat)
    (made : (Table.scheme.made [d, 1] QuodLibrary.catalogue QuodLibrary.provers).isSome = true)
    (covered : QuodSchemes.OverLine.covers Table.scheme [d, 1]
      (d / QuodLibrary.Arithmetic.Primes.p25519) Table.goals[0].error = true) (prover : Resolved) :
    GoalPublished QuodLibrary.catalogue
      ((Table.scheme.made [d, 1] QuodLibrary.catalogue QuodLibrary.provers).get made).1 prover
      Table.relation Table.goals[0] :=
  Published.Table.sound_goal d 1 made covered prover

/-- The soundness with two columns and two rows, which is about one instance. -/
theorem atOne (prover : Resolved) :
    GoalPublished QuodLibrary.catalogue
      ((Table.scheme.made [2, 1] QuodLibrary.catalogue QuodLibrary.provers).get
        (by decide +kernel)).1 prover Table.relation Table.goals[0] :=
  Published.Table.sound_goal 2 1 _ (by decide +kernel) prover

/-- The completeness, with a premise over the prover. -/
theorem ofProver (d n : Nat)
    (made : (Table.scheme.made [d, n] QuodLibrary.catalogue QuodLibrary.provers).isSome = true)
    (prover : Resolved) (same : prover =
      ((Table.scheme.made [d, n] QuodLibrary.catalogue QuodLibrary.provers).get made).2) :
    GoalPublished QuodLibrary.catalogue
      ((Table.scheme.made [d, n] QuodLibrary.catalogue QuodLibrary.provers).get made).1 prover
      Table.relation Table.goals[1] :=
  same ▸ Published.Table.complete_goal d n made

/-- `Table` at static naturals. -/
meta def tableAt (naturals : List Nat) : Option Placed :=
  (place Text.schemes[0] naturals).toOption

/-- The theorems of a list that publish the goals of a scheme, each with the naturals that it is
taken at. -/
meta def takenOf (theorems : List Publishing) (made : Placed) :
    List (String × List (String × Nat)) :=
  (made.goals theorems).filterMap fun (_, found) => found.map fun one => (one.name, one.arguments)

/-- Those that publish the goals of `Table` at some naturals. -/
meta def takenAt (theorems : List Publishing) (naturals : List Nat) :
    Option (List (String × List (String × Nat))) :=
  (tableAt naturals).map (takenOf theorems)

-- A theorem that has the naturals in another order is found where they are equal, and is then about
-- this instance.
#guard [[2, 1], [2, 2]].map (takenAt [published_goal% exchanged]) =
  [some [], some [("QuodSchemesTests.SumCheck.Path.exchanged", [("n", 2), ("d", 2)])]]

-- A theorem over another number of naturals is not found.
#guard takenAt [published_goal% inTwoRows] [2, 1] = some []

-- A theorem about one instance is found at the naturals of this instance alone. Where two publish a
-- goal, the first of the list is taken.
#guard [[2, 1], [2, 2]].map (takenAt (published_goal% atOne :: published)) =
  [some [("QuodSchemesTests.SumCheck.Path.atOne", []),
      ("QuodSchemes.SumCheck.Published.Table.complete_goal", [("d", 2), ("n", 1)])],
    some [("QuodSchemes.SumCheck.Published.Table.sound_goal", [("d", 2), ("n", 2)]),
      ("QuodSchemes.SumCheck.Published.Table.complete_goal", [("d", 2), ("n", 2)])]]

-- A premise over the prover is decided of the prover of the scheme. With another program there it
-- does not hold.
#guard (tableAt [2, 1]).map (fun made =>
    [made, { made with prover := Table.relation }].map (takenOf [published_goal% ofProver])) =
  some [[("QuodSchemesTests.SumCheck.Path.ofProver", [("d", 2), ("n", 1)])], []]

-- A theorem is near to a goal with another bound where its premises hold, and is not where one of
-- them fails.
#guard (tableAt [2, 1]).map (fun made =>
    [made, { made with prover := Table.relation }].map fun one =>
      one.near { Table.goals[1] with error := Table.goals[0].error } [published_goal% ofProver]) =
  some [[("QuodSchemesTests.SumCheck.Path.ofProver", ["bound"])], []]

-- With one row there is no round, and the verifier draws no coin. The instance has the capacity for
-- none, and the theorems publish its goals too.
#guard [[2, 0], [2, 1]].map (fun naturals => (tableAt naturals).map fun made =>
    (made.whole.deployment.capacity, made.proved)) = [some (0, true), some (1, true)]

/-! ## How large a bound is -/

/-- How large the bounds of the goals of `Table` are at some naturals and a number of queries. -/
meta def magnitudesAt (naturals : List Nat) (queries : Nat) : List (Option Magnitude) :=
  Table.goals.map fun goal => magnitudeAt naturals (fun _ => queries) goal.error

-- With two columns the bound of soundness is above one from about half as many queries as the field
-- has elements.
#guard [0, 2 ^ 254 - 12, 2 ^ 254 - 11].map (magnitudesAt [2, 2]) =
  [[some (.power 2529), some .zero], [some (.power 0), some .zero], [some .aboveOne, some .zero]]

/-! ## The lines of the command -/

/-- What the command says of the goals of a scheme of a text at static naturals. -/
meta def goalsOf (text : List Nat) (name : String) (naturals : List Nat) : IO Unit := do
  match placeIn text name naturals with
  | .error why => throw (.userError why)
  | .ok (_, _, placed) => for line in (Support.RunPath.goalLines placed).1 do IO.println line

/-- The text itself. -/
meta def whole : List Nat := text%

/--
info: soundness: QuodSchemes.SumCheck.Published.Table.sound_goal at d = 2, n = 2
  bound: at most 2^-189.9 at `line::queries` = 2^64, at most 2^-173.9 at 2^80
completeness: QuodSchemes.SumCheck.Published.Table.complete_goal at d = 2, n = 2
  bound: 0
-/
#guard_msgs in
#eval goalsOf whole "Table" [2, 2]

/--
info: soundness: QuodSchemes.SumCheck.Published.Tree.sound_goal at n = 10
  bound: at most 2^-189.4 at `line::queries` = 2^64, at most 2^-173.4 at 2^80
completeness: QuodSchemes.SumCheck.Published.Tree.complete_goal at n = 10
  bound: 0
-/
#guard_msgs in
#eval goalsOf whole "Tree" [10]

/--
info: soundness: QuodSchemes.SumCheck.Published.CircuitAt.sound_goal at w = 3, n = 4
  bound: at most 2^-189.4 at `line::queries` = 2^64, at most 2^-173.4 at 2^80
completeness: QuodSchemes.SumCheck.Published.CircuitAt.complete_goal at w = 3, n = 4
  bound: 0
-/
#guard_msgs in
#eval goalsOf whole "CircuitAt" [3, 4]

/--
info: soundness: QuodSchemes.SumCheck.Published.Circuit.sound_goal at w = 3, n = 4
  bound: at most 2^-188.4 at `line::queries` = 2^64, at most 2^-172.4 at 2^80
completeness: QuodSchemes.SumCheck.Published.Circuit.complete_goal at w = 3, n = 4
  bound: 0
-/
#guard_msgs in
#eval goalsOf whole "Circuit" [3, 4]

/-! ## Another bound, another relation and another purpose

With another bound or relation the instance is that of the text. Where the bound of soundness is
another one, the command says that of the theorem that is near, and completeness has its theorem.
With another relation neither goal has one, and no theorem at every size is near. Nor is one with
another purpose, where the instance at the same naturals is another one. -/

/-- The text with a bound that counts no coin of the verifier beside the queries. -/
meta def smaller : List Nat := changed% "(line::queries + n) * (" "line::queries * ("

/-- The text with a relation that holds of every claim. -/
meta def every : List Nat :=
  changed% "relation Adds of Sum: total<d, 2 ^ n>(table) == sum" "relation Adds of Sum: true"

/-- The text with another purpose of the line of `Table`. -/
meta def elsewhere : List Nat := changed% "purpose = \"\\x06\"" "purpose = \"\\x0a\""

/--
info: soundness: no theorem of the library publishes this goal;
  QuodSchemes.SumCheck.Published.Table.sound_goal is about this instance with another bound
completeness: QuodSchemes.SumCheck.Published.Table.complete_goal at d = 2, n = 2
  bound: 0
-/
#guard_msgs (whitespace := lax) in
#eval goalsOf smaller "Table" [2, 2]

/--
info: soundness: no theorem of the library publishes this goal
completeness: no theorem of the library publishes this goal
soundness: no theorem of the library publishes this goal
completeness: no theorem of the library publishes this goal
-/
#guard_msgs in
#eval show IO Unit from do
  goalsOf every "Table" [2, 2]
  goalsOf elsewhere "Table" [2, 2]

/-! ## The static naturals of a word -/

/-- What the command reads as static naturals, or why it reads none. -/
meta def naturalsIn (word : String) : String :=
  match naturalsOf (word.toList.map (·.toNat)) with
  | .error why => why
  | .ok naturals => toString naturals

#guard ["-", "3", "2,255", "2, 255"].map naturalsIn = ["[]", "[3]", "[2, 255]", "[2, 255]"]
-- A number is one of a text. Elsewhere `02` and `2_5` are numbers of Lean.
#guard naturalsIn "2,02" = "1:3: text: a number is written without a zero in front"
#guard ["2_5", "2,,3", "2,", "", "x", "2 3"].all fun word =>
  naturalsIn word = "these are no numbers with a comma between two"

/-! ## The size up to which a scheme is taken

With no variable the table has one row, and there is no round. The claim, the witness and the
transcript have a part for each column then, and eight others together. -/

#guard [65528, 65529, 10 ^ 29].map (fun columns =>
    bounded (Table.scheme.checkedAt [columns, 0]) true) = [true, false, false]

-- The claim and the witness count only where the scheme is run on them.
#guard [true, false].map (bounded (Table.scheme.checkedAt [65529, 0])) = [false, true]

/-! ## What is refused -/

/-- What the command says of a text, where it is to run a scheme at some naturals. The claim is an
expression, and the witness is the one that there is. -/
meta def answer (claim : String) (naturals : List Nat := [2, 1]) (name : String := "Table")
    (text : List Nat := whole) : String :=
  match prepare text name naturals (.written (claim.toList.map (·.toNat)))
      (.written ("()".toList.map (·.toNat))) with
  | .error why => why
  | .ok made => s!"runs at {made.claim.data.size} and {made.witness.data.size} bytes"

/-- A table of two rows, `3 * 3 + 5 * 5`, whose rows are made by a definition of the text. -/
meta def squares (sum : Nat) : String :=
  s!"([repeated<2>(field::of(3)), repeated<2>(field::of(5))], field::of({sum}))"

/--
info: runs at 160 and 0 bytes
the relation Adds does not hold of the claim and the witness
the text has no scheme Tables; its schemes are Table, Tree, CircuitAt, Circuit
Table has the static naturals d, n
the claim, the witness and the transcript of Table have more than 65536 parts at these static
naturals, and this command runs none so large
the claim: 1:1: type: this has another type than what is to be given here; nor is it an expression
of the type `bytes`
the claim: 1:1: type: this has another type than what is to be given here; nor is it an expression
of the type `bytes`
-/
#guard_msgs (whitespace := lax) in
#eval show IO Unit from do
  IO.println (answer (squares 34))
  IO.println (answer (squares 35))
  -- A scheme that is not there, a natural too few, and more columns than the command runs.
  IO.println (answer (squares 34) (name := "Tables"))
  IO.println (answer (squares 34) [2])
  IO.println (answer (squares 34) [70000, 0])
  -- A table of another size, and a claim of another type.
  IO.println (answer (squares 34) [2, 2])
  IO.println (answer "3")

/-- The text with slots of one byte for `Table`, from which no element of the field is drawn. -/
meta def narrow : List Nat := changed%
"deployment = line(purpose = \"\\x06\", format = 0):
        line = transport 1 (slot = 64"
"deployment = line(purpose = \"\\x06\", format = 0):
        line = transport 1 (slot = 1"

-- **At a size at which the record makes no instance the command says why.** At one row the verifier
-- draws no coin, and there is an instance.
/--
info: Table has no instance: its line does not give every coin that its verifier draws at these
static naturals
runs at 96 and 0 bytes
-/
#guard_msgs (whitespace := lax) in
#eval show IO Unit from do
  IO.println (answer (squares 34) (text := narrow))
  IO.println (answer "([repeated<2>(field::of(3))], field::of(9))" [2, 0] (text := narrow))

end QuodSchemesTests.SumCheck.Path
