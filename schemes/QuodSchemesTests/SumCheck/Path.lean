module

import DemonstrandumTests.Support.KernelRfl
import QuodSchemesTests.SumCheck.Text
import QuodSchemesTests.Support.Path
import QuodTests.Support.SourceText
meta import QuodSchemesTests.Support.Bound
meta import QuodSchemesTests.Support.Path
meta import QuodSchemesTests.Support.RunPath

/-!
# Sum-check, the tree of products and a circuit from their text to their theorems

What `just path` decides without the native tool, at the text of the schemes. Each goal that the
text states of a scheme has a theorem, which is over the static naturals of the scheme and is taken
at those that the command is given. The kernel decides this at the naturals that stand here, one
choice for each scheme.

The lines of the command on the goals are compared as they are printed, and so are those of the text
with a smaller bound and with another relation. These come from compiled code, as in the command.
-/

namespace QuodSchemesTests.SumCheck.Path

open Demonstrandum Quod.Datum Quod.Frontend QuodSchemes.SumCheck QuodSchemesTests.Support.Path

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

/-! ## Another bound and another relation

The instance is that of the text. Where the bound of soundness is another one, the command says that
of the theorem that is near, and completeness has its theorem. With another relation neither goal
has one, and no theorem at every size is near. -/

/-- The text with a bound that counts no coin of the verifier beside the queries. -/
meta def smaller : List Nat := changed% "(line::queries + n) * (" "line::queries * ("

/-- The text with a relation that holds of every claim. -/
meta def every : List Nat :=
  changed% "relation Adds of Sum: total<d, 2 ^ n>(table) == sum" "relation Adds of Sum: true"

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
-/
#guard_msgs in
#eval goalsOf every "Table" [2, 2]

end QuodSchemesTests.SumCheck.Path
