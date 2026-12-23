module

public meta import QuodSchemesTests.Support.ReaderCases

/-!
# The command that writes the cases of the native reader

`just cases` runs `main`, which Lean looks for outside every namespace. So it stands alone here,
and no module imports this one: a file with a `main` of its own can import the cases.
-/

/-- Write the files of cases to the folder that is given. -/
public meta def main (arguments : List String) : IO UInt32 := do
  let [folder] := arguments | throw (IO.userError "one argument is needed: the folder of the cases")
  QuodSchemesTests.Support.ReaderCases.writeCases folder
  return 0
