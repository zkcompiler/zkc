module

public meta import Quod.Cli.Write
public meta import QuodTests.Frontend.Schemes
public meta import QuodTests.Frontend.Units

/-!
# The command that writes the data of the texts

`just data` runs `main`. It reads each text below the folder of these tests and writes the module of
its data beside it. It imports none of these modules, so it is built where one of them is damaged or
missing.
-/

namespace QuodTests.Cli.WriteData

open QuodTests.Frontend

/-- Write the module of data beside each text of the tests, whose folder is the one argument. -/
public meta def main (arguments : List String) : IO UInt32 := do
  let [folder] := arguments | throw (IO.userError "one argument is needed: the folder of the tests")
  Quod.Cli.writeAll Units.units (Units.records ++ Schemes.records) `QuodTests folder
  return 0

end QuodTests.Cli.WriteData
