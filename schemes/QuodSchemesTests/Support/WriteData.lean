module

public meta import Quod.Cli.Write
public meta import QuodSchemesTests.Support.Units

/-!
# The command that writes the data of the schemes' texts

`just data` runs `main`. It reads each text below the folder of the schemes and below that of their
tests, beside the units and the records of the schemes' texts (`textUnits`, `textRecords`), and
writes the module of its data beside the text. It imports none of these modules, so it is built
where one of them is damaged or missing.
-/

namespace QuodSchemesTests.Support.WriteData

/-- The texts beside which the modules of their rules are written too, by the namespaces of their
data. -/
public meta def ruled : List Lean.Name :=
  []

/-- Write the module of data beside each text of a scheme and of a test, and beside those of `ruled`
the modules of their rules. The arguments are the folder of the schemes and that of their tests. -/
public meta def main (arguments : List String) : IO UInt32 := do
  let [schemes, tests] := arguments
    | throw (IO.userError "two arguments are needed: the folders of the schemes and of their tests")
  Quod.Cli.writeAll textUnits textRecords `QuodSchemes schemes ruled
  Quod.Cli.writeAll textUnits textRecords `QuodSchemesTests tests
  return 0

end QuodSchemesTests.Support.WriteData
