module

public meta import Quod.Cli.Write
public meta import QuodSchemesTests.Support.Units

/-!
# The command that writes the data of the schemes' texts

`just data` runs `main`. It reads each text below the folder of the schemes and below that of their
tests, beside the units and the records of the schemes' texts (`textUnits`, `textRecords`), and
writes the module of its data beside the text. It imports none of these modules, so it is built
where one of them is damaged or missing. `writes` says of a module whether the command writes it.
-/

namespace QuodSchemesTests.Support.WriteData

/-- The texts of schemes beside which the modules of their rules are written too, by the namespaces
of their data. -/
public meta def ruled : List Lean.Name :=
  [`QuodSchemes.SumCheck]

/-- The same of the texts of the tests. -/
public meta def ruledTests : List Lean.Name :=
  [`QuodSchemesTests.Support.RandomMultiple]

/-- **Whether the command writes this module**: the data of a text of a scheme or of a test, or what
is printed beside a text of the two lists. -/
public meta def writes (module : Lean.Name) : Bool :=
  let sheets := Quod.Cli.Rules.codeSheets ++ Quod.Cli.Rules.ruleSheets ++
    Quod.Cli.Rules.recordSheets
  [`QuodSchemes, `QuodSchemesTests].contains module.getRoot &&
    (module.getString! == "Datum" ||
      (ruled ++ ruledTests).any fun space => sheets.any (module == space ++ ·.name))

/-- Write the module of data beside each text of a scheme and of a test, and beside those of the two
lists the modules of their rules. The arguments are the folder of the schemes and that of their
tests. -/
public meta def main (arguments : List String) : IO UInt32 := do
  let [schemes, tests] := arguments
    | throw (IO.userError "two arguments are needed: the folders of the schemes and of their tests")
  Quod.Cli.writeAll textUnits textRecords `QuodSchemes schemes ruled
  Quod.Cli.writeAll textUnits textRecords `QuodSchemesTests tests ruledTests
  return 0

end QuodSchemesTests.Support.WriteData
