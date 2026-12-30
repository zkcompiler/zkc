module

public meta import Lean.DeclarationRange
public meta import Lean.Elab.Command
public meta import Lean.Util.FoldConsts
public meta import QuodSchemesTests.Support.Path
public meta import QuodSchemesTests.Support.WriteData

/-!
# How many lines a published theorem rests on

`main` prints the table of `just count-lines`. It has a row for each theorem that publishes a goal,
of the list that `just path` looks through (`Path.published`): the lines of the text of its scheme,
and those of the declarations that the theorem rests on in the folders of the schemes.

A theorem rests on each constant that its statement or its proof names, with what is defined in one
block with it, and on what each of these names in turn. Lean records where a declaration stands,
from its comment to its end, and a line is counted once (`linesUnder`): the fields of a structure
stand in its lines, and what a command declares stands in those of the command. What leaves no name
in a term is not found, such as a macro. The text of a module and its imports are no declarations.

The lines of the modules that `just data` writes (`WriteData.writes`) are apart from those that are
written by hand. These modules are the data of a text, and of a text whose rules are printed the
modules of its rules too. No other line is sorted.
-/

namespace QuodSchemesTests.Support.CountLines

open Lean

public meta section

/-- The module that declares a constant. The one that is read is not among those that it imports. -/
def moduleOf (environment : Environment) (name : Name) : Name :=
  match environment.getModuleIdxFor? name with
  | some index => environment.header.moduleNames[index]!
  | none => environment.mainModule

/-- What a declaration names: in its type, in its value or its proof, and what is defined in one
block with it. The term of a recursion over several functions names none of the others. -/
def namedBy (info : ConstantInfo) : Array Name :=
  info.getUsedConstantsAsSet.toArray ++ info.all.toArray

/-- The declarations that some lead to, one after the other, with themselves, where `leads` gives
those that one leads to at once. -/
def reached (start : Array Name) (leads : ConstantInfo → CoreM (Array Name)) : CoreM NameSet := do
  let mut waiting := start
  let mut seen : NameSet := {}
  while !waiting.isEmpty do
    let name := waiting.back!
    waiting := waiting.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some info := (← getEnv).find? name | throwError "{name}: not in the environment"
    waiting := waiting ++ (← leads info)
  return seen

/-- Lines of modules, by their numbers. -/
abbrev Lines := Std.TreeMap Name (Std.TreeSet Nat) Name.cmp

/-- The lines of some declarations, by the module that has them. What Lean makes for a declaration,
such as a principle of recursion, has no place of its own and gives none. -/
def linesOf (names : NameSet) : CoreM Lines := do
  let environment ← getEnv
  names.foldlM (init := {}) fun found name => do
    let some place ← findDeclarationRanges? name | return found
    return found.alter (moduleOf environment name) fun lines =>
      (lines.getD {}).insertMany [place.range.pos.line : place.range.endPos.line + 1]

/-- **The lines of the declarations that a theorem rests on** (`namedBy`), by the module that has
them, for the modules under a root. In the environment of a module, a theorem of another one stands
as an axiom does. That is refused, since what its proof names would be left out in silence. -/
def linesUnder (root result : Name) : CoreM Lines := do
  let environment ← getEnv
  let under := fun (name : Name) => root.isPrefixOf (moduleOf environment name)
  let found ← reached #[result] fun info => do
    if info matches .axiomInfo _ && under info.name then
      throwError "{info.name}: its proof is not in the environment"
    return namedBy info
  linesOf (found.filter under)

/-- Numbers of lines, each after its name, and those of one name as one. -/
def byName (parts : List (String × Nat)) : String :=
  let sums : Std.TreeMap String Nat := parts.foldl (init := {}) fun sums (name, count) =>
    sums.alter name fun sum => sum.getD 0 + count
  ", ".intercalate (sums.toList.map fun (name, count) => s!"{name} {count}")

/-- What a row says of the lines of modules, for a scheme by the name of its folder: those by hand
in the folder, the same by the module, those by hand in other folders, by the folder, and those of
the modules that `just data` writes. -/
def cells (scheme : Name) (lines : List (Name × Nat)) : List String :=
  let (data, written) := lines.partition (WriteData.writes ·.1)
  let (own, others) := written.partition (scheme.isPrefixOf ·.1)
  let sum := fun (part : List (Name × Nat)) => toString (part.map (·.2)).sum
  let folder := fun (module : Name) =>
    toString (module.components.getD (scheme.components.length - 1) .anonymous)
  [sum own, byName (own.map fun (module, count) =>
      (toString (module.replacePrefix scheme .anonymous), count)),
    byName (others.map fun (module, count) => (folder module, count)), sum data]

-- Beside the text of sum-check its rules are printed, and beside that of the opened entry none.
#guard cells `QuodSchemes.SumCheck [(`QuodSchemes.SumCheck.Datum, 5),
    (`QuodSchemes.SumCheck.Rules, 6), (`QuodSchemes.SumCheck.Author.Given, 7),
    (`QuodSchemes.SumCheck.Author.Rounds.Step, 2), (`QuodSchemes.Record, 1),
    (`QuodSchemes.Record.OverLine, 3), (`QuodSchemes.OpenedEntry.Rules, 8)] =
  ["9", "Author.Given 7, Author.Rounds.Step 2", "OpenedEntry 8, Record 4", "11"]

/-- How many lines the text of a folder has. -/
def textLines (folder : System.FilePath) : IO Nat := do
  let texts := (← folder.readDir).filter (·.path.extension == some "quod")
  let [text] := texts.toList | throw (.userError s!"{folder}: one text is to stand there")
  return (← IO.FS.lines text.path).size

/-- The row of a theorem about a scheme, whose folder has two parts in its name. -/
def row (sources : System.FilePath) (result : Name) : CoreM String := do
  let parts := (moduleOf (← getEnv) result).components.take 2
  let scheme := parts.foldl (· ++ ·) .anonymous
  let lines ← linesUnder scheme.getRoot result
  let text ← textLines (parts.foldl (· / toString ·) sources)
  let said := cells scheme (lines.toList.map fun (module, found) => (module, found.size))
  return s!"| {" | ".intercalate (toString result :: toString text :: said)} |"

/-- Print the table. The word is the source folder of the schemes. -/
def main (words : List String) : IO UInt32 := do
  let [sources] := words
    | throw (.userError "the source folder of the schemes is needed, and nothing else")
  let environment ← importModules #[{ module := `QuodSchemesTests.Support.Path }] {}
  IO.println <| "| Theorem | Text | By hand in its folder | By module | " ++
    "By hand in other folders | Data |"
  IO.println "|---|---|---|---|---|---|"
  let rows : CoreM Unit := Path.published.forM fun one => do
    IO.println (← row sources one.name.toName)
  discard <| rows.toIO { fileName := "", fileMap := default } { env := environment }
  return 0

end

/-! ## An example -/

/-- A structure of four lines, in which its fields stand. -/
private structure Pair where
  left : Nat
  right : Nat

/-- Only a proof names it. It has
three lines. -/
private theorem named (pair : Pair) : pair.left = pair.left := rfl

/-- Nothing names it. -/
private theorem unnamed (pair : Pair) : pair.right = pair.right := rfl

/-- Two lines, and it rests on seven more. -/
private theorem counted (pair : Pair) : pair.left = pair.left := named pair

/-- info: [(`QuodSchemesTests.Support.CountLines, 9)] -/
#guard_msgs in
#eval show CoreM _ from do
  let found ← linesUnder `QuodSchemesTests ``counted
  return found.toList.map fun (module, lines) => (module, lines.size)

/--
error: QuodSchemesTests.Support.Path.published_with: its proof is not in the environment
-/
#guard_msgs in
#eval show CoreM Unit from do
  discard <| linesUnder `QuodSchemesTests ``Path.published_with

end QuodSchemesTests.Support.CountLines
