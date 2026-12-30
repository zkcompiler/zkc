module

public meta import DemonstrandumTests.Support.Published
public meta import QuodSchemesTests.Support.CountLines

/-!
# How many lines say what a published theorem says

`main` prints the table of `just count-lines-to-read`. It has a row for each published theorem: for
those at the digest of an instance, which a release lists, and for those that publish a goal as its
text writes it, which `just path` looks through.

A row counts what a reader of the statement is led to (`toRead`): the declarations that the
statement names, what each of these names in turn, and what is defined in one block with it. A
theorem that is named on the way is not counted and leads to nothing, since what a statement says is
the same whatever proves it.

The number is an upper bound: a declaration is counted where a definition names it, whether or not
the meaning hangs on it.
-/

namespace QuodSchemesTests.Support.CountLinesToRead

open Lean
open DemonstrandumTests.Support (packages)
open CountLines (byName linesOf moduleOf namedBy reached)

public meta section

/-- Whether a constant is of Lean or of another package. Those name nothing of this package. -/
def elsewhere (environment : Environment) (name : Name) : Bool :=
  packages.contains (moduleOf environment name).getRoot

/-- **The declarations that a reader of a statement is led to**, and the constants of Lean and of
other packages that these name. A definition of which no body is in the environment is refused,
since what it names would be left out in silence. -/
def toRead (statement : Expr) : CoreM NameSet := do
  let environment ← getEnv
  let found ← reached statement.getUsedConstants fun info => do
    if elsewhere environment info.name || wasOriginallyTheorem environment info.name then
      return #[]
    if info matches .axiomInfo _ then
      throwError "{info.name}: its body is not in the environment"
    return namedBy info
  return found.filter (!wasOriginallyTheorem environment ·)

/-- What a row says of the lines of modules, and of constants of other packages by their package:
the lines by hand, the same by the folder in a library, the lines of the modules that `just data`
writes, and how many constants each package has. -/
def cells (lines : List (Name × Nat)) (others : List Name) : List String :=
  let (data, written) := lines.partition (WriteData.writes ·.1)
  let sum := fun (part : List (Name × Nat)) => toString (part.map (·.2)).sum
  let folder := fun (module : Name) =>
    toString ((module.components.take 2).foldl (· ++ ·) .anonymous)
  [sum written, byName (written.map fun (module, count) => (folder module, count)), sum data,
    byName (others.map (toString ·, 1))]

-- The data of a unit is written by hand.
#guard cells [(`QuodLibrary.A.Datum, 2), (`QuodLibrary.A.Law, 3), (`QuodSchemes.SumCheck, 1),
    (`QuodSchemes.SumCheck.C.Said, 7), (`QuodSchemes.SumCheck.Datum, 5),
    (`QuodSchemes.SumCheck.Stated, 4)] [`Mathlib, `Init, `Mathlib] =
  ["13", "QuodLibrary.A 5, QuodSchemes.SumCheck 8", "9", "Init 1, Mathlib 2"]

/-- The row of a published theorem. Its form is what its statement says of an instance. -/
def row (result : Name) : CoreM String := do
  let environment ← getEnv
  let some stated := environment.find? result | throwError "{result}: not in the environment"
  let some form := stated.type.getForallBody.consumeMData.getAppFn.constName?
    | throwError "{result}: its statement has no form"
  let (others, own) := (← toRead stated.type).partition (elsewhere environment)
  let lines := (← linesOf own).toList.map fun (module, found) => (module, found.size)
  let said := cells lines (others.toList.map fun name => (moduleOf environment name).getRoot)
  return s!"| {" | ".intercalate (toString result :: form.getString! :: said)} |"

/-- The published theorems, in the order of their names. -/
def theorems : List String :=
  let atDigests := published_theorems% QuodSchemes at QuodLibrary.catalogue
  (atDigests.map (·.name) ++ Path.published.map (·.name)).mergeSort

#guard ["QuodSchemes.EqualLogarithm.Published.sound",
  "QuodSchemes.EqualLogarithm.Published.sound_goal"].all theorems.contains

/-- What the numbers of the table are. -/
def said : String := "
A row counts the declarations that the statement of the theorem names, and what these name in turn,
through types and the bodies of definitions and through the proof of no theorem. No theorem is
counted. Nor is the statement itself, or what leaves no name in a term, such as a notation.

It is an upper bound on the declarations to read: one is counted where a definition names it,
whether or not the meaning hangs on it, as with a procedure that decides an equality."

/-- Print the table, and under it what its numbers are. It takes no word. -/
def main (words : List String) : IO UInt32 := do
  unless words.isEmpty do throw (.userError "no word is taken")
  let environment ← importModules #[{ module := `QuodSchemesTests.Support.Path }] {}
  IO.println <| "| Theorem | Form | By hand | By folder | Data | " ++
    "Constants of Lean and of other packages |"
  IO.println "|---|---|---|---|---|---|"
  let rows : CoreM Unit := theorems.forM fun result => do IO.println (← row result.toName)
  discard <| rows.toIO { fileName := "", fileMap := default } { env := environment }
  IO.println said
  return 0

end

/-! ## An example -/

/-- Only a proof names it. -/
private def aside : Nat := 1

/-- A definition names it. -/
private theorem small : 1 < 2 := show aside < 2 by decide

/-- A type names it. It has
three lines. -/
private def two : Nat := 2

/-- The statement names it: two lines. -/
private def picked : Fin two := ⟨1, small⟩

mutual

/-- The statement names it: four lines. -/
private def even : Nat → Bool
  | 0 => true
  | count + 1 => odd count

/-- It is in one block with the one before,
which has five lines. -/
private def odd : Nat → Bool
  | 0 => false
  | count + 1 => even count

end

/-- Its statement leads to fourteen lines. -/
private theorem counted : picked.val = 1 ∧ even two = true :=
  ⟨rfl, show even (aside + 1) = true by decide⟩

/-- info: (["even", "odd", "picked", "two"], [(`QuodSchemesTests.Support.CountLinesToRead, 14)]) -/
#guard_msgs in
#eval show CoreM _ from do
  let environment ← getEnv
  let found := (← toRead (← getConstInfo ``counted).type).filter (!elsewhere environment ·)
  let placed ← found.toList.filterM fun name => return (← findDeclarationRanges? name).isSome
  return ((placed.map fun name => name.getString!).mergeSort,
    (← linesOf found).toList.map fun (module, lines) => (module, lines.size))

/-- error: Quod.Datum.Bytes.hex: its body is not in the environment -/
#guard_msgs in
#eval show CoreM Unit from do discard <| toRead (.const ``Quod.Datum.Bytes.hex [])

end QuodSchemesTests.Support.CountLinesToRead
