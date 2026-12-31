module

public meta import QuodSchemesTests.Support.InterfaceCases
public meta import QuodSchemesTests.Support.ReaderCases
public meta import QuodSchemesTests.Support.ReleaseCases
public meta import QuodSchemesTests.Support.RunDigests
public meta import QuodSchemesTests.Support.RunFields
public meta import QuodSchemesTests.Support.RunGroups
public meta import QuodSchemesTests.Support.RunHandles
public meta import QuodSchemesTests.Support.RunHashes
public meta import QuodSchemesTests.Support.RunSchemes
public meta import QuodSchemesTests.Support.RunScopes
public meta import QuodSchemesTests.Support.Sources
public meta import QuodTests.Support.NativeCommand

/-!
# The command that writes the cases of the native side

`just cases` runs `main`. Beside the files of the reader (`QuodSchemesTests.Support.ReaderCases`) it
writes the runs, whose lines are described in `QuodSchemesTests.Support.RunCases`:

* `runs.txt`: the functions of the core, the forms of the language, the forms in one another, and
  handles with static values;
* `hashes.txt`: operations that a hash computes, and the functions of the line's unit;
* `outputs.txt`: long outputs of the functions of a hash that are known, and what they give of a
  long input, each by the front of its SHA-256;
* `schemes.txt`: the prover and the verifier of a scheme that commits to a message;
* `fields.txt`: the functions of the arithmetic unit, and a scheme over two fields;
* `groups.txt`: the functions of a group of residues, the reader of its elements, and a scheme over
  two such groups;
* `digests.txt`: the digests of a tree and of a flat hash, their two functions and their format.

`QuodSchemesTests.Support.ReleaseCases` writes what the native command is tried on: deployments, a
release, and claims with proofs at its instances and at those of the [releases](../../../releases),
the examples of each release among them. `QuodSchemesTests.Support.InterfaceCases` writes programs
that may ask one thing or another.

It also writes which modules it rests on itself (`QuodSchemesTests.Support.Sources`), which are
those that the index of the cases is of.
-/

namespace QuodSchemesTests.Support.WriteNativeCases

open QuodTests.NativeCommand (writeLines)

/-- The runs of the programs that use the tests' own unit. -/
public meta def formLines : Except String (List String) := do
  let programs := RunFunctions.all ++ RunForms.all ++ RunScopes.all
  let lines ← programs.mapM (·.lines DemonstrandumTests.Kinds.counting RunFunctions.deployment)
  return RunCases.deploymentLines "forms" RunFunctions.deployment ++ lines.flatten ++
    (← RunHandles.lines)

/-- Write the files of cases to the first folder that is given, the runs of each file in a task, the
examples of each release to its folder in the second, and the modules that this command rests on to
the file that is given, a line for each. -/
public meta def main (arguments : List String) : IO UInt32 := do
  let [folder, releases, modules] := arguments
    | throw (IO.userError
        "three arguments are needed: the folders of the cases and of the releases, and the file of \
        the modules")
  let runs := [("runs.txt", Task.spawn fun _ => formLines),
    ("hashes.txt", Task.spawn fun _ => RunHashes.lines),
    ("outputs.txt", Task.spawn fun _ => .ok RunHashes.outputs),
    ("schemes.txt", Task.spawn fun _ => RunSchemes.OpenedEntry.lines),
    ("fields.txt", Task.spawn fun _ => RunFields.lines),
    ("groups.txt", Task.spawn fun _ => RunGroups.lines),
    ("digests.txt", Task.spawn fun _ => RunDigests.lines)]
  ReaderCases.writeCases folder
  ReleaseCases.write folder releases
  InterfaceCases.write folder
  for (name, lines) in runs do
    writeLines (System.FilePath.mk folder / name) (← IO.ofExcept lines.get)
  writeLines modules ((← Sources.under decl_name%).map toString).toList
  return 0

end QuodSchemesTests.Support.WriteNativeCases
