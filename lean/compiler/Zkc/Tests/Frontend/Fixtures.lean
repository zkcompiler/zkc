import Std.Sync.Mutex
import Zkc.Frontend.Driver.Checks
import Zkc.Tools.Frontend.Generate
import Zkc.Tests.Frontend.SyntaxHarness

/-!
# Shared thread-safe frontend test fixtures

Eliminates redundant parsing and checking of the 50,000-line generated program, the 525
conformance blocks, and `libraries/` + `examples/` sources across concurrent frontend suites.
All fixtures are computed lazily on first demand so filtered (`--filter`) and `--list` runs pay
zero setup overhead for unused artifacts.

Lock hierarchy is strictly acyclic (`generatedInstanced → generatedNamed → generatedParsed →
libraryLoader`; `conformanceBlocks` and `libraryLoader`/`programLoader` are leaves), preventing
any deadlock under parallel execution.
-/

namespace Zkc.Tests.Frontend

open Zkc.Frontend
open Zkc.Frontend.Syntax

/-- Thread-safe compute-once lazy fixture. -/
structure LazyFixture (α : Type) where
  cell : Std.Mutex (Option α)
  compute : IO α

def LazyFixture.new {α : Type} (compute : IO α) : IO (LazyFixture α) :=
  return { cell := ← Std.Mutex.new none, compute }

def LazyFixture.get {α : Type} (fixture : LazyFixture α) : IO α := do
  if let some cached ← fixture.cell.atomically MonadState.get then
    return cached
  fixture.cell.atomically do
    if let some cached ← MonadState.get then
      return cached
    let val ← fixture.compute
    set (some val)
    return val

/-- Thread-safe module loader caching parsed `SourceInput`s under a double-checked mutex.
File I/O and parsing happen outside the lock so concurrent workers do not serialize on disk reads. -/
def sharedLoader (directories : Array System.FilePath) :
    IO (Array String → IO (Option SourceInput)) := do
  let cache ← Std.Mutex.new ({} : Std.HashMap String (Option SourceInput))
  return fun names => do
    let key := pathText names
    if let some cached ← cache.atomically (do return (← get)[key]?) then
      return cached
    let mut found : Option SourceInput := none
    for directory in directories do
      let file := (names.foldl (· / ·) directory).addExtension "zkc"
      if ← file.pathExists then
        let source ← IO.FS.readBinFile file
        found := some { name := file.toString, parsed := parse file.toString source }
        break
    cache.atomically do
      if (← get)[key]?.isNone then
        modify (·.insert key found)
    return found

/-- A loader of library modules from directories, which parses each file once. -/
def cachedLoader (directories : Array System.FilePath) :
    IO (Array String → IO (Option SourceInput)) :=
  sharedLoader directories

/-- The two examples with a specification-only algorithm after `by` fail name resolution. -/
def expectedAlgorithmLine (stem : String) : Option Nat :=
  match stem with
  | "spot_check" => some 39
  | "mldsa_signature" => some 43
  | _ => none

def expectedNameRefusal (path : System.FilePath) (refusals : Array Refusal) : Bool :=
  match expectedAlgorithmLine (path.fileStem.getD ""), refusals with
  | some line, #[r] =>
    r.span.file == path.toString && r.span.startLine.toNat == line && r.rule == "SX6" &&
      r.message == "the function after `by` must be an executable def"
  | _, _ => false

/-- One conformance test block parsed once per file with canonical module names `"{id}.{index}"`. -/
structure ParsedBlock where
  fileName : String
  isLayerA : Bool
  block : Block
  names : Array String
  files : Array (Except SyntaxError SourceFile)

/-- Parse result of all modules in the block, failing on the first syntax error (matches `parseBlock`). -/
def ParsedBlock.allParsed (pb : ParsedBlock) : Except SyntaxError (Array SourceFile) :=
  pb.files.mapM id

/-- Per-file `SourceInput` array preserving individual parse errors for `assemble`. -/
def ParsedBlock.inputs (pb : ParsedBlock) : Array SourceInput :=
  (List.range pb.files.size).toArray.map fun index =>
    { name := pb.names[index]!, parsed := pb.files[index]! }

/-- Read and parse every conformance test block under `repository.conformance` once. -/
def loadConformanceBlocks (repository : Repository) : IO (Array ParsedBlock) := do
  let mut out : Array ParsedBlock := #[]
  for path in ← sortedFiles repository.conformance "txt" do
    let fileName := path.fileName.getD ""
    let isLayerA := fileName.startsWith "layer-a-"
    for block in readBlocks (← IO.FS.readFile path) do
      let names := (List.range block.files.size).toArray.map fun i => s!"{block.id}.{i}"
      let files := block.files.mapIdx fun i text => parseString names[i]! text
      out := out.push { fileName, isLayerA, block, names, files }
  return out

/-- Shared lazy fixtures constructed once per `zkc-frontend-tests` invocation. -/
structure SharedFixtures where
  repository : Repository
  libraryLoader : Array String → IO (Option SourceInput)
  programLoader : Array String → IO (Option SourceInput)
  conformanceBlocks : LazyFixture (Array ParsedBlock)
  generatedParsed : LazyFixture (String × Except SyntaxError SourceFile)
  generatedNamed : LazyFixture (NameCheck × String × Except SyntaxError SourceFile)
  generatedInstanced : LazyFixture (InstanceCheck × NameCheck)

/-- Allocate empty lazy fixture cells for `repository` (zero work performed until `.get`). -/
def SharedFixtures.new (repository : Repository) : IO SharedFixtures := do
  let libraryLoader ← sharedLoader #[repository.libraries]
  let programLoader ← sharedLoader #[repository.libraries, repository.examples, repository.examples / "support"]
  let conformanceBlocks ← LazyFixture.new (loadConformanceBlocks repository)
  let generatedParsed ← LazyFixture.new do
    let text := Zkc.Tools.Frontend.Generate.program 50000
    return (text, parseString "generated" text)
  let generatedNamed ← LazyFixture.new do
    let (text, parsed) ← generatedParsed.get
    let input : SourceInput := { name := "generated", parsed }
    let check ← checkNames #[input] fun names => (libraryLoader names : IO _)
    return (check, text, parsed)
  let generatedInstanced ← LazyFixture.new do
    let (nameCheck, _, _) ← generatedNamed.get
    let check := checkInstances nameCheck #["generated"]
    return (check, nameCheck)
  return {
    repository, libraryLoader, programLoader,
    conformanceBlocks, generatedParsed, generatedNamed, generatedInstanced
  }

end Zkc.Tests.Frontend
