module

public meta import Quod.Cli.Write
public meta import QuodTests.Frontend.Schemes
public meta import QuodTests.Frontend.Units

/-!
# The command that writes the data of the texts

`just data` runs `main`, which Lean looks for outside every namespace. It reads each text and writes
the module of its data beside it. It imports none of these modules, so it is built where one of them
is damaged or missing.
-/

/-- Write the module of data beside each text, for a folder with the sources of the tests. -/
public meta def main (arguments : List String) : IO UInt32 := do
  let [folder] := arguments | throw (IO.userError "one argument is needed: the folder of the tests")
  Quod.Cli.writeData QuodTests.Frontend.Units.units QuodTests.Frontend.Schemes.records
    `QuodTests.Cli.Linear (System.FilePath.mk folder / "Cli" / "Linear" / "linear.quod")
  return 0
