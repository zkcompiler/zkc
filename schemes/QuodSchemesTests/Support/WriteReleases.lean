module

public meta import QuodSchemesTests.Support.ReleaseFiles
public meta import QuodTests.Support.NativeCommand

/-!
# The command that writes the releases

`just releases` runs `main`. For each release (`QuodSchemesTests.Support.Releases`) it writes two
files to a folder:

* `theorems.txt`: a line for each theorem, `sound NAME INSTANCE` or `complete NAME INSTANCE
  PROVER`, with the digests that its statement names;
* `items.txt`: every sequence of bytes that those digests lead to, each once, in hexadecimal, in the
  order in which the theorems lead to them.

`scripts/check_digests.py` checks the two with no build. The third file of a release,
`examples.txt`, is one of the cases of the native side (`QuodSchemesTests.Support.ReleaseCases`).
-/

namespace QuodSchemesTests.Support.WriteReleases

open QuodTests.NativeCommand (writeLines)

/-- Write the releases to the folder that is given. -/
public meta def main (arguments : List String) : IO UInt32 := do
  let [folder] := arguments
    | throw (IO.userError "one argument is needed: the folder of the releases")
  let files ← IO.ofExcept (Releases.releases.mapM (·.files Releases.published))
  IO.ofExcept (Releases.everyTheorem Releases.published files)
  for (release, theorems, items) in Releases.releases.zip files do
    let here := System.FilePath.mk folder / release.name
    IO.FS.createDirAll here
    writeLines (here / "theorems.txt") theorems
    writeLines (here / "items.txt") items
  return 0

end QuodSchemesTests.Support.WriteReleases
