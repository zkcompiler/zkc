module

public meta import QuodSchemesTests.Support.ReaderCases
public meta import QuodSchemesTests.Support.Releases

/-!
# The command that writes the releases

`just releases` runs `main`. For each release (`QuodSchemesTests.Support.Releases`) it writes a
folder with two files:

* `theorems.txt`: a line for each theorem, `sound NAME INSTANCE` or `complete NAME INSTANCE
  PROVER`, with the digests that its statement names;
* `items.txt`: every sequence of bytes that is hashed for those digests, each once, in hexadecimal,
  in the order in which the theorems lead to them.

`scripts/check_digests.py` checks the folders with no build.
-/

namespace QuodSchemesTests.Support.WriteReleases

/-- Write the releases to the folder that is given. -/
public meta def main (arguments : List String) : IO UInt32 := do
  let [folder] := arguments
    | throw (IO.userError "one argument is needed: the folder of the releases")
  let files ← IO.ofExcept (Releases.releases.mapM (·.files Releases.published))
  IO.ofExcept (Releases.everyTheorem Releases.published files)
  for (release, theorems, items) in Releases.releases.zip files do
    let here := System.FilePath.mk folder / release.name
    IO.FS.createDirAll here
    ReaderCases.writeLines (here / "theorems.txt") theorems
    ReaderCases.writeLines (here / "items.txt") items
  return 0

end QuodSchemesTests.Support.WriteReleases
