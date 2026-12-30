module

import QuodSchemesTests.Support.Path
import QuodTests.Support.SourceText
meta import QuodSchemesTests.Support.Bound
meta import QuodSchemesTests.Support.Path
meta import QuodSchemesTests.Support.RunPath

/-!
# Sum-check and the tree of products from their text to their theorems

What `just path` decides without the native tool, at the text of the two schemes. Each goal that the
text states of a scheme has a theorem, which is over the static naturals of the scheme and is taken
at those that the command is given. The lines of the command on the goals are compared as they are
printed, and so are those of the text with a smaller bound and with another relation.
-/

namespace QuodSchemesTests.SumCheck.Path

open Demonstrandum Quod.Datum Quod.Frontend QuodSchemesTests.Support.Path

/-- The text of the schemes. -/
local macro "text%" : term =>
  `(file_characters% "../../QuodSchemes/SumCheck/sum_check.quod")

/-- The text with one passage changed. -/
local macro "changed% " old:str new:str : term =>
  `(changed_characters% "../../QuodSchemes/SumCheck/sum_check.quod" $old $new)

/-- What the command says of the goals of a scheme of a text at static naturals. -/
meta def goalsOf (text : List Nat) (name : String) (naturals : List Nat) : IO Unit := do
  match placeIn text name naturals with
  | .error why => throw (.userError why)
  | .ok (_, _, placed) => for line in (Support.RunPath.goalLines placed).1 do IO.println line

/-! ## Every goal has its theorem -/

set_option maxRecDepth 100000 in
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

/-! ## Another bound and another relation

The instance is that of the text. Where the bound of soundness is another one, the command says that
of the theorem that is near, and completeness has its theorem. With another relation neither goal
has one, and no theorem at every size is near. -/

set_option maxRecDepth 100000 in
/-- The text with a bound that counts no coin of the verifier beside the queries. -/
meta def smaller : List Nat := changed% "(line::queries + n) * (" "line::queries * ("

set_option maxRecDepth 100000 in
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
