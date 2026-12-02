import Lake.Load.Workspace
import Zkc.Tools.Audit

/-!
Shared Lake library-coverage check for `zkc-audit` and `zkc-formal-audit`.

Kept separate from `Zkc.Tools.Audit` so lightweight consumers (`AuditWritten`, `InteractiveChecks`)
do not pull `Lake` into their import closure.
-/

set_option autoImplicit false

namespace Zkc.Tools.Audit

/-- Compare the audit's inventory of `.lean` source files under `roots` with the modules Lake
selects when building each library target as a whole. Preserves `Lean.searchPathRef` across
`Lake.loadWorkspaceRoot`, which overwrites it. -/
def checkLibraryCoverage (directory : System.FilePath) (roots : Array Lean.Name)
    (label : String := "package") : IO Bool := do
  let directory ← IO.FS.realPath directory
  let savedSearchPath ← Lean.searchPathRef.get
  try
    let lean ← Lake.LeanInstall.get (← Lean.findSysroot)
    let lakeEnv ← (Lake.Env.compute (.ofLean lean) lean none).toIO IO.userError
    let some workspace ← (Lake.loadWorkspaceRoot { lakeEnv, wsDir := directory }).toBaseIO
      | throw (IO.userError s!"could not load the Lake package at {directory}")
    let mut owners : Std.HashMap System.FilePath (Array Lean.Name) := {}
    for library in workspace.root.leanLibs do
      let sourceDir ← IO.FS.realPath library.srcDir
      for sourceModule in ← library.getModuleArray do
        let path := Lean.modToFilePath sourceDir sourceModule.name "lean"
        let targets := owners.getD path #[]
        unless targets.contains library.name do
          owners := owners.insert path (targets.push library.name)
    let mut files : Array Lean.Name := #[]
    let mut seen : Std.HashSet Lean.Name := {}
    for root in roots do
      for name in ← libraryFiles directory root do
        unless seen.contains name do
          seen := seen.insert name
          files := files.push name
    let mut missing := 0
    let mut shared := 0
    for name in files do
      let path := Lean.modToFilePath directory name "lean"
      match owners.getD path #[] with
      | #[] =>
        IO.eprintln s!"No Lean library selects {path}"
        missing := missing + 1
      | #[_] => pure ()
      | targets =>
        IO.eprintln s!"Multiple Lean libraries select {path}: {", ".intercalate (targets.toList.map toString)}"
        shared := shared + 1
    IO.println s!"library coverage: {files.size} {label} modules, {workspace.root.leanLibs.size} library targets, {missing} unselected, {shared} with multiple owners"
    return missing == 0 && shared == 0
  finally
    Lean.searchPathRef.set savedSearchPath

end Zkc.Tools.Audit
