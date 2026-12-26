module

public meta import Quod.Cli.Write
public meta import QuodLibrary.Catalogue.Datum
public meta import QuodSchemesTests.Support.Units

/-!
# The command that writes the data of the schemes' texts

`just data` runs `main`. It reads each text below the folder of the schemes beside the units that it
can use and the records of the library, and writes the module of its data beside the text. It
imports none of these modules, so it is built where one of them is damaged or missing.
-/

namespace QuodSchemesTests.Support.WriteData

/-- Write the module of data beside each text of a scheme. The folder of the schemes is the one
argument. -/
public meta def main (arguments : List String) : IO UInt32 := do
  let [folder] := arguments | throw (IO.userError "one argument is needed: the schemes' folder")
  Quod.Cli.writeAll textUnits QuodLibrary.records `QuodSchemes folder
  return 0

end QuodSchemesTests.Support.WriteData
