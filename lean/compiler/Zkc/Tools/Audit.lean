import Std.Sync.Mutex
import Zkc.Tools.Audit.CompilerHelpers

/-!
# The audit of the libraries

A library is audited in an environment that imports it from the built `.olean` files, at the
level that keeps every declaration and every proof, private ones included. A library proper is
imported by its root module. A library of tests has no module that imports all of its modules:
it is imported by the modules of its files that are built. For every constant declared in a
module of a library:

- the axioms it depends on are permitted by the policy of its package; in
  particular no proof uses `sorryAx`. The constants that the audited ones use are visited once
  for the whole run (`dependencies`), and a forbidden axiom is traced back to every audited
  constant that reaches it;
- it carries no `@[extern]` or arbitrary `@[implemented_by]`. Lean's recursive implementations
  retain their existing exception. Constructor-index native implementations are recognized by
  their complete logical and native bodies (`CompilerHelpers`), not their names alone. The
  numbers of recursive implementations and recognized constructor indices are reported for each
  library, separately from `partial` definitions (the recursive ones, including `where` helpers).
  Their execution relies on the pinned compiler/runtime; kernel replay checks the logical
  definitions, not the native code;
- the kernel accepts it (`replay`). Reading a constant from a built file says nothing of
  whether the kernel checked it: a theorem elaborated under `set_option debug.skipKernelTC` is
  stored with whatever proof the elaborator built. So the declarations of the libraries are
  replayed through the kernel (`Lean.Kernel.Environment.replay`), module after module in the
  order of their imports, together with every module that they import, directly or not, that is
  not of Lean's libraries (`leanLibraries`): the replay starts from an environment that imports
  only modules of Lean's libraries, so that a library is checked relative to Lean's libraries
  alone, and a tool that a library of tests imports is replayed with it. The kernel does
  not check unsafe declarations, and the replay skips them and the code of `partial`
  definitions, as Lean's own replay does. A library can be left out of the replay, with the
  reason (`Library.withoutReplay`), as the controls below are; a replayed module that imports a
  module of a library left out is a finding.

The rules on imports hold for a library proper and are read from the headers of the modules: a
module of the library imports only modules of the library itself and of the prefixes that the
library allows (`imports`), and no module of the library imports a module of the tests or of the
tools (the prefixes that the policy names: `Zkc.Tests` and `Zkc.Tools`, and those of the
policy's own package). Every `.lean` file under the directory of a library proper is a
module that its root module imports, directly or not. Every `.lean` file under the directory of
a library of tests is a module of the environment that the audit loads, so that no file of the
tests is left unbuilt and unaudited.

The rule of layers holds for a library that lists its modules for any dialect (`generic`) and
its modules about one dialect or about the vocabulary (`concrete`): a module for any dialect
imports no module about one dialect or about the vocabulary, directly or through other modules.
A violation is found with the shortest path of imports from the module to one such module; a
module that the lists name and the audit's environment does not have is a finding too, and so is
a module that both lists name. A library may name other pairs of lists of modules that the
same rule keeps apart, each with what they are (`apart`). The core
gives the two lists of the audit (`coreGeneric`, `coreConcrete`).

`run` audits the libraries, accepts the generated-helper fixture, then checks the negative
controls (`controls`): modules under `Zkc.Tools.Audit.Controls` that the audit must refuse,
each audited alone and by one rule. The exit code is 0 only when the libraries and generated
fixture pass and every negative control is refused by its rule; every finding is one line that
names the constant or the module and the rule.
-/

set_option autoImplicit false

namespace Zkc.Tools.Audit

open Lean

/-- The kinds of library. -/
inductive Kind where
  /-- A library proper: its root module imports every module of the library. -/
  | library
  /-- A library of tests: its modules are the files under its directory. -/
  | tests
  deriving BEq, Inhabited

/-- Modules of a library that are kept apart: no module of `above` imports, directly or not, a
module of `below`. `because` says what the two are, for the report. -/
structure Apart where
  above : Array Name
  below : Array Name
  because : String

/-- A library to audit. -/
structure Library where
  /-- The name of the library in the report. -/
  name : String
  /-- The root module: a module of the library is the root or a module under it. -/
  root : Name
  kind : Kind := .library
  /-- For a library proper, the prefixes of the modules outside the library that its modules may
  import; `none` when they may import any module that is not of the tests or of the tools. -/
  imports : Option (Array Name) := none
  /-- The directory that holds the root's file and the directory of its modules, when the files
  are checked against the modules that the audit reads. -/
  directory : Option System.FilePath := none
  /-- Why the declarations of the library are not replayed through the kernel, when they are
  not. A replayed module that imports a module of the library is then a finding. -/
  withoutReplay : Option String := none
  /-- The modules for any dialect, which the rule of layers holds of. -/
  generic : Array Name := #[]
  /-- The modules about one dialect or about the vocabulary, which no module for any dialect
  imports, directly or not. -/
  concrete : Array Name := #[]
  /-- Other modules that the rule of layers keeps apart. -/
  apart : Array Apart := #[]

/-- Whether a module is of a library. -/
def Library.contains (library : Library) (module : Name) : Bool :=
  library.root.isPrefixOf module

/-- What the modules under a prefix are. -/
inductive Part where
  | library
  | tests
  | tools
  deriving DecidableEq

/-- The prefixes of the modules of the compiler package, each with what its modules are. -/
def compilerParts : Array (Name × Part) :=
  #[(`Zkc.Tests, .tests), (`Zkc.Tools, .tools), (`Zkc, .library)]

/-- The prefixes outside the core that a module of the core may import: Lean's prelude and its
standard library. -/
def coreImports : Array Name := #[`Init, `Std]

/-- The prefixes outside the vocabulary that a module of the vocabulary may import: those of the
core, and the core. -/
def vocabularyImports : Array Name := coreImports.push `Zkc.Core

/-- The modules of the core for any dialect: every declaration of each is for any dialect and
any semantics, and none imports, directly or not, a module of `coreConcrete`. They are the
processes, the program for any dialect (names, contexts, terms and the term in steps, the program
by names for any operations, refusals, elaboration, erasure and places), the meanings for any
dialect (the fold, the term in steps, requirements, places and the validity of values), the
evidence layer, the value form, and the analysis with its soundness (the count of every loop that
a run reaches, of the term and of the term in steps, included). Every module of the core whose
declarations are for any dialect is listed: none is left out. -/
def coreGeneric : Array Name := #[
  `Zkc.Core.Evidence.BlockReadback, `Zkc.Core.Evidence.Claim, `Zkc.Core.Evidence.OperationSite,
  `Zkc.Core.Evidence.Relation, `Zkc.Core.Evidence.Stepped,
  `Zkc.Core.Evidence.StraightLineReadback, `Zkc.Core.Evidence.Subject,
  `Zkc.Core.Evidence.Summary, `Zkc.Core.Facts.Body.AnalysisSound,
  `Zkc.Core.Facts.Body.AttemptSound, `Zkc.Core.Facts.Body.BlockSound,
  `Zkc.Core.Facts.Body.BoundsOwnership, `Zkc.Core.Facts.Body.CasesSound,
  `Zkc.Core.Facts.Body.ChooseSound, `Zkc.Core.Facts.Body.ComparisonSound,
  `Zkc.Core.Facts.Body.EnteringSound, `Zkc.Core.Facts.Body.GuardSound,
  `Zkc.Core.Facts.Body.InvariantsSound, `Zkc.Core.Facts.Body.LoopSound,
  `Zkc.Core.Facts.Body.OperationSound, `Zkc.Core.Facts.Body.Skeleton,
  `Zkc.Core.Facts.Body.SkeletonLaws, `Zkc.Core.Facts.Body.Statements,
  `Zkc.Core.Facts.Body.StepSound, `Zkc.Core.Facts.Body.Traversal, `Zkc.Core.Facts.Body.ValueLaws,
  `Zkc.Core.Facts.Body.Verdicts, `Zkc.Core.Facts.Body.Walk, `Zkc.Core.Facts.Body.WalkSound,
  `Zkc.Core.Facts.Contracts.AnnotationLaws, `Zkc.Core.Facts.Contracts.Annotations,
  `Zkc.Core.Facts.Contracts.Elaboration, `Zkc.Core.Facts.Contracts.Expressions,
  `Zkc.Core.Facts.Contracts.TypeLaws, `Zkc.Core.Facts.Contracts.Typing,
  `Zkc.Core.Facts.Domains.Interface, `Zkc.Core.Facts.Domains.MeasurementLaws,
  `Zkc.Core.Facts.Domains.Product, `Zkc.Core.Facts.Domains.Rules,
  `Zkc.Core.Facts.Domains.UnaryMeasurements, `Zkc.Core.Facts.Knowledge.BufferedFacts,
  `Zkc.Core.Facts.Knowledge.BufferedFactsLaws, `Zkc.Core.Facts.Knowledge.Carried,
  `Zkc.Core.Facts.Knowledge.Decisions, `Zkc.Core.Facts.Knowledge.Forms,
  `Zkc.Core.Facts.Knowledge.Inference, `Zkc.Core.Facts.Knowledge.Join,
  `Zkc.Core.Facts.Knowledge.Known, `Zkc.Core.Facts.Knowledge.KnownLaws,
  `Zkc.Core.Facts.Knowledge.Learning, `Zkc.Core.Facts.Knowledge.Loop,
  `Zkc.Core.Facts.Knowledge.Meaning, `Zkc.Core.Facts.Knowledge.Offsets,
  `Zkc.Core.Facts.Knowledge.Soundness, `Zkc.Core.Facts.Knowledge.Transfer, `Zkc.Core.Facts.Loops,
  `Zkc.Core.Facts.OpFacts, `Zkc.Core.Facts.Range, `Zkc.Core.Facts.SteppedLoops,
  `Zkc.Core.Meaning.Assertions, `Zkc.Core.Meaning.Fold, `Zkc.Core.Meaning.Place,
  `Zkc.Core.Meaning.Requirement, `Zkc.Core.Meaning.Stepped, `Zkc.Core.Meaning.ValidValues,
  `Zkc.Core.Process.Channel, `Zkc.Core.Process.Each, `Zkc.Core.Process.Follows,
  `Zkc.Core.Process.Paths, `Zkc.Core.Process.Process, `Zkc.Core.Process.Same,
  `Zkc.Core.Program.Annotations, `Zkc.Core.Program.BitTree, `Zkc.Core.Program.Conditions,
  `Zkc.Core.Program.Context, `Zkc.Core.Program.ContextLemmas, `Zkc.Core.Program.Elaborate,
  `Zkc.Core.Program.Erase, `Zkc.Core.Program.Identity, `Zkc.Core.Program.Library,
  `Zkc.Core.Program.LineTag, `Zkc.Core.Program.Linear, `Zkc.Core.Program.Lists,
  `Zkc.Core.Program.ListsLemmas, `Zkc.Core.Program.NatMap, `Zkc.Core.Program.OccurrenceLemmas,
  `Zkc.Core.Program.Place, `Zkc.Core.Program.Refusal, `Zkc.Core.Program.Requirement,
  `Zkc.Core.Program.RequirementLemmas, `Zkc.Core.Program.Sites, `Zkc.Core.Program.Stepped,
  `Zkc.Core.Program.Syntax, `Zkc.Core.Program.Term, `Zkc.Core.Value.Expressions]

/-- The modules of the core about one dialect or about the vocabulary from which the others
follow: the vocabulary, the types and records over it, the operations of the three dialects by
names and the program by names of them, the dialects, the rules of the function dialect and
projection, the events and the semantics of the three dialects, what the function dialect tells
the analysis, and the declaration of a scheme, which deploys a protocol. Every other module of
the core about one dialect or about the vocabulary imports one of them, directly or not, so that
the rule of layers reaches it. -/
def coreConcrete : Array Name := #[
  `Zkc.Core.Program.Vocabulary, `Zkc.Core.Program.Located, `Zkc.Core.Program.Record,
  `Zkc.Core.Program.Shape, `Zkc.Core.Program.NamedProgram, `Zkc.Core.Program.Dialects,
  `Zkc.Core.Program.LocalRules, `Zkc.Core.Program.Project,
  `Zkc.Core.Meaning.Events, `Zkc.Core.Meaning.Local, `Zkc.Core.Meaning.Protocol,
  `Zkc.Core.Meaning.Role,
  `Zkc.Core.Facts.Local,
  `Zkc.Core.Scheme.Declaration]

/-- The first components of the modules of Lean's own libraries: the only modules that the replay
through the kernel takes as built. -/
def leanLibraries : Array Name := #[`Init, `Std, `Lean, `Lake]

/-- Whether a module is of Lean's own libraries. -/
def isOfLean (module : Name) : Bool :=
  leanLibraries.contains module.getRoot

/-- The axioms that a constant of a library may depend on. -/
def allowedAxioms : Array Name := #[``propext, ``Quot.sound]

/-- A package may import pinned libraries as prebuilt dependencies of kernel replay.
Their constants still participate in the transitive axiom audit. -/
structure Policy where
  axioms : Array Name := allowedAxioms
  packages : Array Name := #[]
  /-- The prefixes of the modules of the repository's packages that an audit under this policy
  can meet, each with what its modules are. The two rules below read this one table. -/
  parts : Array (Name × Part) := compilerParts

/-- The roots of the repository's modules. A library taken as built imports no module under
them. -/
def Policy.project (policy : Policy) : Array Name :=
  policy.parts.foldl (init := #[]) fun roots (under, _) =>
    if roots.contains under.getRoot then roots else roots.push under.getRoot

/-- The prefixes of the modules of tests and of tools, which no module of a library imports. -/
def Policy.testsAndTools (policy : Policy) : Array Name :=
  (policy.parts.filter (·.2 != .library)).map (·.1)

/-- The kinds of finding. -/
inductive Rule where
  | axiom_
  | extern
  | implementedBy
  | kernel
  | importOfTestsOrTools
  | importOutside
  | fileNotImported
  | fileNotLoaded
  | moduleMissing
  | layers
  deriving BEq, Inhabited

/-- What a rule requires, as a phrase. -/
def Rule.describe : Rule → String
  | .axiom_ => "no axiom outside the package policy"
  | .extern => "no `@[extern]`"
  | .implementedBy => "no unrecognized `@[implemented_by]`"
  | .kernel => "the kernel accepts every declaration when it is replayed"
  | .importOfTestsOrTools => "no import of a module of the tests or of the tools"
  | .importOutside => "imports only of the library and of the prefixes that it allows"
  | .fileNotImported => "every file of a library is imported by its root"
  | .fileNotLoaded => "every file of a library of tests is in the audit's environment"
  | .moduleMissing => "a library has a file"
  | .layers =>
    "a module imports, directly or not, no module that its library keeps it apart from (for any dialect: none about one dialect or about the vocabulary)"

/-- One finding: the constant or the module it is about, its rule, and the line it prints. -/
structure Finding where
  subject : Name
  rule : Rule
  line : String
  deriving Inhabited

/-- What an audit found, and what it did for each library. -/
structure Report where
  findings : Array Finding := #[]
  /-- For each library: its partial definitions, native implementation categories, what was
  replayed through the kernel and what was taken as built. -/
  lines : Array String := #[]
  /-- The constants declared in the audited modules, and the constants that they reach. -/
  declarations : Nat := 0
  /-- Structurally recognized constructor-index native replacements, counted separately from
  recursive implementations. These rely on the pinned compiler/runtime for execution. -/
  constructorIndices : Nat := 0
  reached : Nat := 0
  /-- The axioms that the audited constants reach. -/
  axioms : Array Name := #[]

/-- The report with one more finding. -/
def Report.add (report : Report) (subject : Name) (rule : Rule) (line : String) : Report :=
  { report with findings := report.findings.push { subject, rule, line } }

/-- Whether a constant is the code that Lean makes for a `partial` definition: the unsafe
recursive definition beside an opaque constant. A definition by well-founded recursion has such
code too, beside a definition that is not opaque. -/
def isPartialDefinition (env : Environment) (info : ConstantInfo) : Bool :=
  match info.isPartial, Compiler.isUnsafeRecName? info.name with
  | true, some base => (env.find? base matches some (.opaqueInfo _))
  | _, _ => false

/-- The modules of an environment that are of a library, each with its index, in the order of
the environment: a module comes after the modules it imports. -/
def modulesOf (env : Environment) (library : Library) : Array (Nat × Name) :=
  (env.header.moduleNames.zipIdx.filter fun (module, _) => library.contains module).map
    fun (module, index) => (index, module)

/-- The modules that some modules import, directly or not, and the modules themselves. -/
def importClosure (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let indices : Std.HashMap Name Nat := env.header.moduleNames.zipIdx.foldl
    (fun indices (module, index) => indices.insert module index) {}
  let mut found : NameSet := roots.foldl (·.insert ·) {}
  let mut stack := roots
  while true do
    let some module := stack.back? | break
    stack := stack.pop
    let some index := indices[module]? | continue
    for imported in env.header.moduleData[index]!.imports do
      unless found.contains imported.module do
        found := found.insert imported.module
        stack := stack.push imported.module
  return found

/-- A shortest path of imports from a module to one of some modules, the module first and the one
that it reaches last, when it imports one of them, directly or not. -/
def importPath (env : Environment) (start : Name) (targets : Array Name) :
    Option (Array Name) := Id.run do
  let indices : Std.HashMap Name Nat := env.header.moduleNames.zipIdx.foldl
    (fun indices (module, index) => indices.insert module index) {}
  -- each module reached, with the module that imports it on a shortest path
  let mut reachedFrom : Std.HashMap Name Name := {}
  let mut queue := #[start]
  let mut position := 0
  while position < queue.size do
    let module := queue[position]!
    position := position + 1
    let some index := indices[module]? | continue
    for imported in env.header.moduleData[index]!.imports do
      let target := imported.module
      if target == start || reachedFrom.contains target then continue
      reachedFrom := reachedFrom.insert target module
      if targets.contains target then
        let mut path := #[target]
        let mut current := target
        while current != start do
          let some importer := reachedFrom[current]? | break
          path := path.push importer
          current := importer
        return some path.reverse
      queue := queue.push target
  return none

/-- The constants that a constant uses directly, aligned with `Lean.Kernel.Environment.replay`
and `Lean.collectAxioms`. -/
def usedConstants (info : ConstantInfo) : NameSet :=
  let base := info.getUsedConstantsAsSet
  let base := match info with
    | .inductInfo value => value.all.foldl (fun (acc : NameSet) n => acc.insert n) base
    | _ => base
  base.erase info.name

/-- Every constant that the given ones reach, each visited once: the axioms among them, and for
each constant the constants that use it. Walks every module copy of duplicate declarations so
a later module's clean proof cannot shadow an earlier module's forbidden axiom. -/
def dependencies (env : Environment) (starts : Array Name) :
    Array Name × Std.HashMap Name (Array Name) × Nat := Id.run do
  let mut duplicated : Std.HashSet Name := {}
  for (data, modIdx) in env.header.moduleData.zipIdx do
    for name in data.constNames do
      if (env.getModuleIdxFor? name).map (·.toNat) != some modIdx then
        duplicated := duplicated.insert name
  let mut dupInfos : Std.HashMap Name (Array ConstantInfo) := {}
  unless duplicated.isEmpty do
    for data in env.header.moduleData do
      for name in data.constNames, info in data.constants do
        if duplicated.contains name then
          dupInfos := dupInfos.alter name fun
            | some prev => some (prev.push info)
            | none => some #[info]
  let mut visited : Std.HashSet Name := {}
  let mut users : Std.HashMap Name (Array Name) := {}
  let mut axioms : Array Name := #[]
  let mut axiomSet : Std.HashSet Name := {}
  let mut stack : Array Name := Array.mkEmpty starts.size
  for start in starts do
    unless visited.contains start do
      visited := visited.insert start
      stack := stack.push start
  while true do
    let some name := stack.back? | break
    stack := stack.pop
    let infos : Array ConstantInfo :=
      match dupInfos[name]? with
      | some arr => arr
      | none => match env.find? name with | some info => #[info] | none => #[]
    let mut seenUsed : Std.HashSet Name := {}
    for info in infos do
      if info matches .axiomInfo _ then
        unless axiomSet.contains name do
          axiomSet := axiomSet.insert name
          axioms := axioms.push name
      for used in usedConstants info do
        unless seenUsed.contains used do
          seenUsed := seenUsed.insert used
          users := users.alter used fun
            | some found => some (found.push name)
            | none => some #[name]
          unless visited.contains used do
            visited := visited.insert used
            stack := stack.push used
  return (axioms, users, visited.size)

/-- The constants that reach an axiom: the axiom itself and every constant that uses one that
reaches it. -/
def reaching (users : Std.HashMap Name (Array Name)) (axiom_ : Name) : Std.HashSet Name := Id.run do
  let mut found : Std.HashSet Name := ({} : Std.HashSet Name).insert axiom_
  let mut stack := #[axiom_]
  while true do
    let some name := stack.back? | break
    stack := stack.pop
    for user in users.getD name #[] do
      unless found.contains user do
        found := found.insert user
        stack := stack.push user
  return found

/-- The `.lean` files under a directory, each as the name of its module relative to `base`. -/
partial def leanFiles (base directory : System.FilePath) : IO (Array Name) := do
  let mut found := #[]
  for entry in (← directory.readDir).qsort (·.fileName < ·.fileName) do
    if ← entry.path.isDir then
      found := found ++ (← leanFiles base entry.path)
    else if entry.path.extension == some "lean" then
      let relative := (entry.path.withExtension "").toString.drop (base.toString.length + 1)
      found := found.push ((relative.toString.splitOn "/").foldl Name.mkStr .anonymous)
  return found

/-- The modules of the `.lean` files of a library under a directory: the file of its root, and
the files under the directory of its root. -/
def libraryFiles (directory : System.FilePath) (root : Name) : IO (Array Name) := do
  let rootFile := (root.components.foldl (fun path part => path / part.toString) directory).addExtension "lean"
  let rootDirectory := rootFile.withExtension ""
  let mut files := #[]
  if ← rootFile.pathExists then files := files.push root
  if ← rootDirectory.isDir then files := files ++ (← leanFiles directory rootDirectory)
  return files

/-- A duration in milliseconds, in seconds. -/
def seconds (milliseconds : Nat) : String :=
  s!"{milliseconds / 1000}.{(milliseconds % 1000) / 100} s"

/-- Cache of prebuilt base environments (Lean and pinned upstream libraries) across replay calls
within one audit run. -/
abbrev BaseEnvCache := IO.Ref (Std.HashMap (Array Name) Environment)

/-- Load a prebuilt base environment, reusing a cached instance when the sorted base module list
matches. -/
def loadBaseEnv (cache? : Option BaseEnvCache) (base : Array Name) : IO Environment := do
  let key := base.qsort (·.toString < ·.toString)
  if let some cache := cache? then
    if let some env := (← cache.get)[key]? then
      return env
  let env ← importModules (base.map fun module => { module }) {} (loadExts := false)
    (level := .private)
  if let some cache := cache? then
    cache.modify (·.insert key env)
  return env

/-- Bounded worker count for parallel replay of independent pure-theorem components.
Overridable via `ZKC_AUDIT_JOBS`. -/
def replayWorkerCount : IO Nat := do
  if let some raw ← IO.getEnv "ZKC_AUDIT_JOBS" then
    if let some n := raw.trimAscii.toString.toNat? then
      if n > 0 then return n
  let cores := (System.Platform.Internal.getHardwareConcurrency ()).toNat
  return min 16 (max 1 cores)

/-- Strip leading lambda binders to inspect the proof term head in O(depth). -/
private def stripLambdas : Expr → Expr
  | .lam _ _ body _ => stripLambdas body
  | expr => expr

/-- Fast O(1)-header priority weight for longest-processing-time-first Phase 2 dispatch.
Prioritizes `decide +kernel` proofs first, then test/auxiliary `Eq.refl` proofs (`kernel_rfl` /
`kernel_ok.eq`), then general algebraic proofs. -/
private def declReplayWeight (name : Name) (info : ConstantInfo) (used : NameSet)
    (isTestMod : Bool) : Nat :=
  let isKernelDecide :=
    used.contains ``of_decide_eq_true || used.contains `Lean.ofReduceBool
  if isKernelDecide then
    100000 + 100 * used.size
  else
    match info with
    | .thmInfo value =>
      let body := stripLambdas value.value
      let isAuxEq := match name with
        | .str _ "eq" => true
        | .str _ s => s.startsWith "_proof_" || s.startsWith "_aux"
        | _ => false
      if body.isAppOf ``Eq.refl && (isTestMod || isAuxEq) then
        50000 + 100 * used.size
      else
        10 + used.size + value.type.approxDepth.toNat + value.value.approxDepth.toNat
    | _ => 10 + used.size

private abbrev ReplayFailure := Nat × Name × String

private def pickEarlierFailure (a b : Option ReplayFailure) : Option ReplayFailure :=
  match a, b with
  | none, x => x
  | x, none => x
  | some x, some y => if x.1 ≤ y.1 then some x else some y

/-- Dispatch independent replay items across up to `workers` dedicated OS threads, reducing
failures to the earliest failing module index while joining every worker thread. -/
private def runParallelReplay {α : Type} (workers : Nat) (items : Array α)
    (runItem : α → IO (Option ReplayFailure)) : IO (Option ReplayFailure) := do
  if items.isEmpty then
    return none
  if items.size <= 1 || workers <= 1 then
    let mut earliest : Option ReplayFailure := none
    for item in items do
      earliest := pickEarlierFailure earliest (← runItem item)
    return earliest
  let nextIdx ← Std.Mutex.new (0 : Nat)
  let workerCount := min workers items.size
  let mut tasks : Array (Task (Except IO.Error (Option ReplayFailure))) :=
    Array.mkEmpty workerCount
  for _ in [:workerCount] do
    let task ← IO.asTask (prio := .dedicated) do
      let mut localFailure : Option ReplayFailure := none
      while true do
        let idx? ← nextIdx.atomically do
          let i ← get
          if i < items.size then
            set (i + 1)
            pure (some i)
          else
            pure none
        let some idx := idx? | break
        if h : idx < items.size then
          localFailure := pickEarlierFailure localFailure (← runItem items[idx])
      return localFailure
    tasks := tasks.push task
  let mut earliest : Option ReplayFailure := none
  let mut firstError : Option IO.Error := none
  for task in tasks do
    match ← IO.wait task with
    | .ok res => earliest := pickEarlierFailure earliest res
    | .error err => if firstError.isNone then firstError := some err
  if let some err := firstError then
    throw err
  return earliest

/-- Independently verify a duplicate theorem declaration whose proof differs from the already
replayed copy in `kernel`, under a fresh temporary name. -/
private def checkDuplicateTheorem (kernel : Kernel.Environment) (val : TheoremVal) :
    IO (Option String) := do
  if val.value.getUsedConstantsAsSet.contains val.name then
    return some s!"duplicate declaration '{val.name}' references itself"
  let mut checkName := val.name ++ `_zkc_audit_dup_check
  let mut suffix : Nat := 0
  while (kernel.find? checkName).isSome do
    suffix := suffix + 1
    checkName := val.name ++ Name.mkSimple s!"_zkc_audit_dup_check_{suffix}"
  let decl := Declaration.thmDecl { val with name := checkName, all := [checkName] }
  match kernel.addDeclCore 0 0 decl none with
  | .ok _ => return none
  | .error ex =>
    let msg ← (ex.toMessageData {}).toString
    return some s!"while replaying duplicate declaration '{val.name}': {msg.replace "\n" " "}"

/-- The replay through the kernel of the declarations of the libraries that are not left out of
it, together with every module that they import, directly or not, that is not of Lean's
libraries: preserving strict module import order on an environment that imports only the modules
of Lean's libraries (and pinned upstream packages) that the replayed modules import. A module of a
library left out of the replay is not replayed, and a replayed module that imports one is a
finding, after which nothing is replayed: the environment of the replay would hold what that
module imports.

Declarations on the dependency spine (every non-theorem declaration, every duplicate declaration,
and every theorem transitively used by one) together with every pure theorem transitively consumed
by a different module (`sharedPure`) are replayed sequentially module-by-module into a persistent
`Kernel.Environment` (Phase 1), verifying differing duplicate theorem copies independently and
capturing a snapshot after each module. Remaining pure theorems are strictly module-local:
intra-module multi-user hubs replay per-module in parallel (Phase 2a), and remaining single-sink
leaf components (plus any cycles) replay concurrently in LPT order against their own module's
snapshot (Phase 2b). Every checked declaration is verified by `Lean.Kernel.Environment.replay`
(or `addDeclCore` for proof-divergent duplicates) with zero trusted project `.olean`s.

Returns the finding of the earliest module whose declarations the kernel refuses, and what was
replayed and what was taken as built, as lines. -/
def replay (env : Environment) (libraries : Array Library)
    (packages project : Array Name) (baseCache? : Option BaseEnvCache := none) :
    IO (Option Finding × Array String) := do
  let replayed := libraries.filter (·.withoutReplay.isNone)
  if replayed.isEmpty then return (none, #[])
  let leftOut (module : Name) : Option Library :=
    libraries.find? fun library => library.withoutReplay.isSome && library.contains module
  let moduleNames := env.header.moduleNames
  let closure := importClosure env
    (moduleNames.filter fun module => replayed.any (·.contains module))
  let packageImports := moduleNames.filter fun m => closure.contains m && packages.contains m.getRoot
  let upstream := if packageImports.isEmpty then ({} : NameSet) else importClosure env packageImports
  -- Importing even one pinned module loads its entire dependency graph into the
  -- starting kernel environment. Reject a back edge before importing that base.
  if let some localModule := moduleNames.find? (fun m =>
      upstream.contains m && (project.contains m.getRoot || libraries.any (·.contains m))) then
    return (some { subject := localModule, rule := .kernel,
                   line := s!"a prebuilt library imports project module {localModule}" }, #[])
  let built (m : Name) := isOfLean m || upstream.contains m
  let modules := (moduleNames.zipIdx.filter fun (module, _) =>
      closure.contains module && !built module && (leftOut module).isNone).map
    fun (module, index) => (index, module)
  let mut base : Array Name := #[]
  for (index, module) in modules do
    for imported in env.header.moduleData[index]!.imports do
      let target := imported.module
      if let some library := leftOut target then
        return (some { subject := module, rule := .kernel
                       line := s!"{module}: imports {target}, of {library.root}, which is not replayed through the kernel, so no declaration is replayed" },
          #["the replay through the kernel did not start"])
      if built target && !base.contains target then base := base.push target
  let start ← IO.monoMsNow
  let showTimes := (← IO.getEnv "ZKC_TIMES").isSome && modules.size > 5
  let environment ← loadBaseEnv baseCache? base
  -- Partition checked declarations into:
  -- 1. `spine`: every non-theorem, every duplicate name (including base-shadowing names), and
  --    every theorem transitively used by one;
  -- 2. `sharedPure`: every pure theorem transitively consumed by a different module (exact
  --    cycle-safe backward closure from cross-module edges, ensuring strict module locality);
  -- 3. remaining strictly module-local pure theorems, split into Phase 2a (intra-module multi-user
  --    hubs, parallel per module) and Phase 2b (single-leaf in-trees & cycles, global LPT pool).
  let mut constPos : Std.HashMap Name Nat := {}
  let mut constInfo : Std.HashMap Name ConstantInfo := {}
  let mut constUsed : Std.HashMap Name NameSet := {}
  let mut duplicateNames : Std.HashSet Name := {}
  let mut checkedPerModule : Array Nat := Array.mkEmpty modules.size
  let mut skipped := 0
  for ((index, _), pos) in modules.zipIdx do
    let data := env.header.moduleData[index]!
    let mut checked := 0
    for name in data.constNames, info in data.constants do
      if info.isUnsafe || info.isPartial then
        skipped := skipped + 1
      else
        checked := checked + 1
        let used := usedConstants info
        if constPos.contains name || (environment.find? name).isSome then
          duplicateNames := duplicateNames.insert name
        if constPos.contains name then
          constUsed := constUsed.alter name fun
            | some prev => some (used.foldl (·.insert ·) prev)
            | none => some used
        else
          constPos := constPos.insert name pos
          constInfo := constInfo.insert name info
          constUsed := constUsed.insert name used
    checkedPerModule := checkedPerModule.push checked
  let mut spine : Std.HashSet Name := {}
  let mut spineStack : Array Name := #[]
  for (name, info) in constInfo do
    if !(info matches .thmInfo _) || duplicateNames.contains name then
      spine := spine.insert name
      spineStack := spineStack.push name
  while true do
    let some name := spineStack.back? | break
    spineStack := spineStack.pop
    for used in constUsed.getD name {} do
      if constPos.contains used && !spine.contains used then
        spine := spine.insert used
        spineStack := spineStack.push used
  -- Compute `sharedPure` as the exact backward closure of all pure theorems consumed from a
  -- different module. Cycle-safe and strictly downward-closed: every remaining edge in
  -- `pureSet \ sharedPure` has both endpoints in the exact same module `pos`.
  let mut pureNames : Array Name := #[]
  let mut pureSet : Std.HashSet Name := {}
  for (name, _) in constInfo do
    unless spine.contains name do
      pureNames := pureNames.push name
      pureSet := pureSet.insert name
  let mut sharedPure : Std.HashSet Name := {}
  let mut sharedStack : Array Name := #[]
  for user in pureNames do
    let uPos := constPos[user]!
    for used in constUsed.getD user {} do
      if used != user && pureSet.contains used && constPos[used]! != uPos then
        unless sharedPure.contains used do
          sharedPure := sharedPure.insert used
          sharedStack := sharedStack.push used
  while true do
    let some curr := sharedStack.back? | break
    sharedStack := sharedStack.pop
    for used in constUsed.getD curr {} do
      if pureSet.contains used && !sharedPure.contains used then
        sharedPure := sharedPure.insert used
        sharedStack := sharedStack.push used
  -- Phase 1: replay `spine` (plus proof-divergent duplicate theorem verification) and `sharedPure`
  -- interleaved module-by-module in topological order, capturing a snapshot after each module.
  -- On failure at `p1`, stop Phase 1 and still run Phase 2 for modules `pos < p1` so the earliest
  -- failing module in import order is always reported.
  let mut kernel := environment.toKernelEnv
  let mut snapshots : Array Kernel.Environment := Array.mkEmpty modules.size
  let mut spineMs : Nat := 0
  let mut sharedMs : Nat := 0
  let mut phase1ModTimes : Array (Nat × Name × Nat × Nat) := #[]
  let mut phase1Failure : Option ReplayFailure := none
  for ((index, module), pos) in modules.zipIdx do
    let data := env.header.moduleData[index]!
    let mut spineConsts : Std.HashMap Name ConstantInfo := {}
    let mut sharedConsts : Std.HashMap Name ConstantInfo := {}
    let mut seenInMod : Std.HashMap Name ConstantInfo := {}
    let mut dupThms : Array TheoremVal := #[]
    let mut intraDupError : Option String := none
    for name in data.constNames, info in data.constants do
      if !info.isUnsafe && !info.isPartial then
        if let some prev := seenInMod[name]? then
          match prev, info with
          | .thmInfo prevVal, .thmInfo val =>
            if val.value != prevVal.value || val.type != prevVal.type ||
               val.levelParams != prevVal.levelParams || val.all != prevVal.all then
              dupThms := dupThms.push val
          | _, _ =>
            intraDupError := some s!"duplicate non-theorem declaration '{name}' within module"
            break
        else
          seenInMod := seenInMod.insert name info
          if let .thmInfo val := info then
            if let some (.thmInfo existing) := kernel.find? name then
              if val.value != existing.value || val.type != existing.type ||
                 val.levelParams != existing.levelParams || val.all != existing.all then
                dupThms := dupThms.push val
          if spine.contains name || duplicateNames.contains name then
            spineConsts := spineConsts.insert name info
          else if sharedPure.contains name then
            sharedConsts := sharedConsts.insert name info
    if let some message := intraDupError then
      phase1Failure := some (pos, module, message)
      break
    let mut modSpineMs := 0
    if !spineConsts.isEmpty || !dupThms.isEmpty then
      let ts ← IO.monoMsNow
      let mut ok := true
      unless spineConsts.isEmpty do
        try
          kernel ← kernel.replay spineConsts
        catch error =>
          let message := (toString error).replace "\n" " "
          phase1Failure := some (pos, module, message)
          ok := false
      if !ok then break
      for val in dupThms do
        if let some message ← checkDuplicateTheorem kernel val then
          phase1Failure := some (pos, module, message)
          ok := false
          break
      if !ok then break
      modSpineMs := (← IO.monoMsNow) - ts
      spineMs := spineMs + modSpineMs
    let mut modSharedMs := 0
    unless sharedConsts.isEmpty do
      let ts ← IO.monoMsNow
      let mut ok := true
      try
        kernel ← kernel.replay sharedConsts
      catch error =>
        let message := (toString error).replace "\n" " "
        phase1Failure := some (pos, module, message)
        ok := false
      if !ok then break
      modSharedMs := (← IO.monoMsNow) - ts
      sharedMs := sharedMs + modSharedMs
    if showTimes && (modSpineMs + modSharedMs) >= 100 then
      phase1ModTimes := phase1ModTimes.push (modSpineMs + modSharedMs, module, spineConsts.size, sharedConsts.size)
    snapshots := snapshots.push kernel
  -- Phase 2: strictly module-local pure theorems for all modules strictly before `phase1Failure`.
  let phase2Limit := match phase1Failure with
    | some (p1, _, _) => p1
    | none => modules.size
  let isTestModPos : Array Bool := modules.map fun (_, mod) =>
    replayed.any fun lib => lib.kind == .tests && lib.contains mod
  let mut pureByPos : Array (Array Name) := Array.replicate phase2Limit #[]
  for name in pureNames do
    unless sharedPure.contains name do
      let pos := constPos[name]!
      if pos < phase2Limit then
        pureByPos := pureByPos.modify pos (·.push name)
  -- Phase 2a: within each module `pos`, collect downward closure of intra-module multi-user hubs
  -- (`localUsers ≥ 2`). Remaining `leaves` have out-degree ≤ 1 on any DAG so distinct leaf
  -- theorems never merge into one serial component, while undirected DFS over all `leaves`
  -- guarantees adversarial cycles inside `leaves` are still replayed and rejected.
  let mut phase2aGroups : Array (Nat × Nat × Std.HashMap Name ConstantInfo) := #[]
  let mut phase2bComponents : Array (Nat × Nat × Nat × Std.HashMap Name ConstantInfo) := #[]
  for pos in [:phase2Limit] do
    let modPure := pureByPos[pos]!
    if modPure.isEmpty then continue
    let mut modSet : Std.HashSet Name := {}
    for name in modPure do modSet := modSet.insert name
    let mut localUserCount : Std.HashMap Name Nat := {}
    for user in modPure do
      for used in constUsed.getD user {} do
        if used != user && modSet.contains used then
          localUserCount := localUserCount.alter used fun
            | some c => some (c + 1)
            | none => some 1
    let mut internalSet : Std.HashSet Name := {}
    let mut internalStack : Array Name := #[]
    for name in modPure do
      if localUserCount.getD name 0 >= 2 then
        internalSet := internalSet.insert name
        internalStack := internalStack.push name
    while true do
      let some curr := internalStack.back? | break
      internalStack := internalStack.pop
      for used in constUsed.getD curr {} do
        if modSet.contains used && !internalSet.contains used then
          internalSet := internalSet.insert used
          internalStack := internalStack.push used
    let isTestMod := isTestModPos.getD pos false
    unless internalSet.isEmpty do
      let mut consts : Std.HashMap Name ConstantInfo := {}
      let mut weight := 0
      for name in modPure do
        if internalSet.contains name then
          let info := constInfo[name]!
          let used := constUsed.getD name {}
          consts := consts.insert name info
          weight := weight + declReplayWeight name info used isTestMod
      phase2aGroups := phase2aGroups.push (weight, pos, consts)
    let leaves := modPure.filter (!internalSet.contains ·)
    let mut leafSet : Std.HashSet Name := {}
    for name in leaves do leafSet := leafSet.insert name
    let mut leafAdj : Std.HashMap Name (Array Name) := {}
    for user in leaves do
      for used in constUsed.getD user {} do
        if used != user && leafSet.contains used then
          leafAdj := leafAdj.alter user fun
            | some prev => some (prev.push used)
            | none => some #[used]
          leafAdj := leafAdj.alter used fun
            | some prev => some (prev.push user)
            | none => some #[user]
    let mut visited : Std.HashSet Name := {}
    let mut accountedLeaves := 0
    for startName in leaves do
      if visited.contains startName then continue
      visited := visited.insert startName
      let mut stack := #[startName]
      let mut consts : Std.HashMap Name ConstantInfo := {}
      let mut weight := 0
      let mut declCount := 0
      while true do
        let some curr := stack.back? | break
        stack := stack.pop
        declCount := declCount + 1
        let info := constInfo[curr]!
        let used := constUsed.getD curr {}
        weight := weight + declReplayWeight curr info used isTestMod
        consts := consts.insert curr info
        for neighbor in leafAdj.getD curr #[] do
          unless visited.contains neighbor do
            visited := visited.insert neighbor
            stack := stack.push neighbor
      accountedLeaves := accountedLeaves + declCount
      phase2bComponents := phase2bComponents.push (weight, declCount, pos, consts)
    if internalSet.size + accountedLeaves != modPure.size then
      throw (IO.userError s!"audit internal error: Phase 2 partition dropped declarations in {modules[pos]!.2}")
  phase2aGroups := phase2aGroups.qsort (·.1 > ·.1)
  let workers ← replayWorkerCount
  let phase2aStart ← IO.monoMsNow
  let modSnapshotsMutex ← Std.Mutex.new (Array.replicate phase2Limit (none : Option Kernel.Environment))
  let phase2aFailure ← runParallelReplay workers phase2aGroups fun (_, pos, consts) => do
    try
      let k ← (snapshots[pos]?.getD kernel).replay consts
      modSnapshotsMutex.atomically do modify (·.set! pos (some k))
      return none
    catch error =>
      let (_, module) := modules[pos]!
      let message := (toString error).replace "\n" " "
      return some (pos, module, message)
  let phase2aMs := (← IO.monoMsNow) - phase2aStart
  let mut earliestFailure := pickEarlierFailure phase1Failure phase2aFailure
  let phase2bLimit := match earliestFailure with
    | some (p, _, _) => p
    | none => phase2Limit
  let modSnapshots ← modSnapshotsMutex.atomically get
  let active2b := (phase2bComponents.filter fun (_, _, pos, _) => pos < phase2bLimit).qsort (·.1 > ·.1)
  let phase2bStart ← IO.monoMsNow
  let compTimes ← Std.Mutex.new (#[] : Array (Nat × Nat × Name))
  let phase2bFailure ← runParallelReplay workers active2b fun (_, declCount, pos, consts) => do
    let ts ← if showTimes then IO.monoMsNow else pure 0
    let baseKernel := (modSnapshots.getD pos none).getD (snapshots[pos]?.getD kernel)
    try
      let _ ← baseKernel.replay consts
      if showTimes then
        let dt := (← IO.monoMsNow) - ts
        if dt >= 250 then
          compTimes.atomically do modify (·.push (dt, declCount, modules[pos]!.2))
      return none
    catch error =>
      let (_, module) := modules[pos]!
      let message := (toString error).replace "\n" " "
      return some (pos, module, message)
  let phase2bMs := (← IO.monoMsNow) - phase2bStart
  earliestFailure := pickEarlierFailure earliestFailure phase2bFailure
  if showTimes then
    let maxCompDecls := active2b.foldl (fun acc c => max acc c.2.1) 0
    let phase2aDecls := phase2aGroups.foldl (fun acc g => acc + g.2.2.size) 0
    IO.eprintln s!"audit replay timing: spine {spineMs} ms ({spine.size} decls), sharedPure {sharedMs} ms ({sharedPure.size} decls), phase2a {phase2aMs} ms ({phase2aGroups.size} mods / {phase2aDecls} decls), phase2b {phase2bMs} ms ({active2b.size} components, maxSize={maxCompDecls}, workers={min workers active2b.size})"
    for (dt, mod, sc, shc) in (phase1ModTimes.qsort (·.1 > ·.1)).extract 0 5 do
      IO.eprintln s!"  phase1: {dt} ms | spine={sc} shared={shc} | {mod}"
    let slowComps ← compTimes.atomically get
    for (dt, cnt, mod) in (slowComps.qsort (·.1 > ·.1)).extract 0 5 do
      IO.eprintln s!"  phase2b: {dt} ms | size={cnt} | {mod}"
  if let some (_, module, message) := earliestFailure then
    return (some { subject := module, rule := .kernel
                   line := s!"{module}: the kernel refuses a declaration when it is replayed: {message}; the modules after it are not replayed" },
      #[s!"the replay through the kernel stopped at {module}"])
  -- the declarations and the modules replayed: of each library, and of each prefix of the modules
  -- that the libraries import
  let mut groups : Array (String × Nat × Nat) := replayed.map (·.name, 0, 0)
  for ((_, module), checked) in modules.zip checkedPerModule do
    let group := match replayed.find? (·.contains module) with
      | some library => library.name
      | none => s!"the modules under {module.getPrefix} that they import"
    groups := match groups.findIdx? (·.1 == group) with
      | some position => groups.modify position fun (label, declarations, count) =>
        (label, declarations + checked, count + 1)
      | none => groups.push (group, checked, 1)
  let fromLean := environment.header.moduleNames.foldl (init := #[]) fun roots module =>
    if roots.contains module.getRoot then roots else roots.push module.getRoot
  let counts := groups.map fun (label, declarations, count) =>
    s!"  {label}: {declarations} declarations of {count} module{if count == 1 then "" else "s"}"
  return (none,
    #[s!"replayed through the kernel, preserving module import order, in {seconds ((← IO.monoMsNow) - start)}:"] ++
    counts ++
    #[s!"  not replayed: {skipped} unsafe declarations and code of `partial` definitions, which the kernel does not check",
      s!"  taken as built: libraries {", ".intercalate (fromLean.toList.map toString)}"])

/-- The audit of libraries in an environment that imports them. -/
def audit (env : Environment) (libraries : Array Library) (policy : Policy := {})
    (baseCache? : Option BaseEnvCache := none) :
    IO Report := do
  let mut report : Report := {}
  let moduleNames := env.header.moduleNames
  -- the constants of the audited modules, and their libraries
  let mut audited : Std.HashSet Name := {}
  let mut constants : Array Name := #[]
  for library in libraries do
    let mut partials := 0
    let mut recursiveImplementations := 0
    let mut constructorIndices := 0
    for (index, _) in modulesOf env library do
      let data := env.header.moduleData[index]!
      for info in data.constants do
        let name := info.name
        audited := audited.insert name
        constants := constants.push name
        if let some base := Compiler.isUnsafeRecName? name then
          let validUnsafeRec : Option Bool :=
            match info, env.find? base with
            | .defnInfo impl, some (.opaqueInfo op) =>
              if impl.safety == .partial && impl.hints == .opaque && !isExtern env name &&
                 (Compiler.getImplementedBy? env name).isNone && !op.isUnsafe &&
                 impl.levelParams == op.levelParams && impl.type == op.type then
                some true
              else none
            | .defnInfo impl, some (.defnInfo d) =>
              if impl.safety == .partial && impl.hints == .opaque && !isExtern env name &&
                 (Compiler.getImplementedBy? env name).isNone && d.safety == .safe &&
                 impl.levelParams == d.levelParams && impl.type == d.type then
                some false
              else none
            | _, _ => none
          match validUnsafeRec with
          | some true => partials := partials + 1
          | some false => recursiveImplementations := recursiveImplementations + 1
          | none =>
            report := report.add name .implementedBy
              s!"{name}: unrecognized `_unsafe_rec` implementation"
        if isExtern env name then
          report := report.add name .extern s!"{name}: carries `@[extern]`"
        if let some implementation := Compiler.getImplementedBy? env name then
          -- Only structurally verified generated constructor-index implementations are allowed
          -- under `@[implemented_by]`; compiler-generated `_unsafe_rec` definitions do not use
          -- `@[implemented_by]` in Lean 4.36 and are validated structurally above.
          if ← isConstructorIndexImplementation env name implementation then
            constructorIndices := constructorIndices + 1
          else
            report := report.add name .implementedBy
              s!"{name}: carries `@[implemented_by {implementation}]`"
    report := { report with
      constructorIndices := report.constructorIndices + constructorIndices
      lines := report.lines.push s!"{library.name}: {partials} partial definitions; {recursiveImplementations} recursive native implementations; {constructorIndices} recognized constructor-index native implementations" }
    if let some reason := library.withoutReplay then
      report := { report with lines := report.lines.push s!"{library.name}: not replayed through the kernel: {reason}" }
  -- the kernel
  let (finding, lines) ← replay env libraries policy.packages policy.project baseCache?
  if let some finding := finding then report := { report with findings := report.findings.push finding }
  report := { report with lines := report.lines ++ lines }
  -- the axioms
  let (axioms, users, reached) := dependencies env constants
  report := { report with declarations := constants.size, reached, axioms }
  for axiom_ in axioms do
    if policy.axioms.contains axiom_ then continue
    for name in (reaching users axiom_).toArray.qsort (·.toString < ·.toString) do
      unless audited.contains name do continue
      let line := if name == axiom_ then
          s!"{name}: is outside the package axiom policy"
        else s!"{name}: depends on the axiom {axiom_}, which is outside the package policy"
      report := report.add name .axiom_ line
  -- the imports of a library proper
  for library in libraries do
    unless library.kind == .library do continue
    for (index, module) in modulesOf env library do
      for imported in env.header.moduleData[index]!.imports do
        let target := imported.module
        if library.contains target then continue
        if policy.testsAndTools.any (·.isPrefixOf target) then
          report := report.add module .importOfTestsOrTools
            s!"{module}: imports {target}, a module of the tests or of the tools"
        else if let some allowed := library.imports then
          unless allowed.any (·.isPrefixOf target) do
            report := report.add module .importOutside
              s!"{module}: imports {target}, which is not of {library.root} or of {", ".intercalate (allowed.toList.map toString)}"
  -- the layers: no module for any dialect imports, directly or not, a module about one dialect or
  -- about the vocabulary; every module of the lists is in the environment, and in one list only
  for library in libraries do
    for (kind, listed) in #[("for any dialect", library.generic),
        ("about one dialect or about the vocabulary", library.concrete)] do
      for module in listed do
        unless moduleNames.contains module do
          report := report.add module .layers
            s!"{module}: the rule of layers lists it as a module {kind}, and the audit's environment does not have it"
    for module in library.generic do
      if library.concrete.contains module then
        report := report.add module .layers
          s!"{module}: the rule of layers lists it both as a module for any dialect and as a module about one dialect or about the vocabulary"
        continue
      let some path := importPath env module library.concrete | continue
      report := report.add module .layers
        s!"{module}: a module for any dialect, imports {path.back!}, a module about one dialect or about the vocabulary, by {" → ".intercalate (path.toList.map toString)}"
    for separation in library.apart do
      for module in separation.above ++ separation.below do
        unless moduleNames.contains module do
          report := report.add module .layers
            s!"{module}: the rule of layers lists it among modules kept apart ({separation.because}), and the audit's environment does not have it"
      for module in separation.above do
        let some path := importPath env module separation.below | continue
        report := report.add module .layers
          s!"{module}: imports {path.back!}, by {" → ".intercalate (path.toList.map toString)}; kept apart: {separation.because}"
  -- the files of each library: imported by the root of a library proper, in the environment for
  -- a library of tests
  for library in libraries do
    let some directory := library.directory | continue
    let files ← libraryFiles directory library.root
    if files.isEmpty then
      report := report.add library.root .moduleMissing
        s!"{library.root}: no file of the library is under {directory}"
    match library.kind with
    | .library =>
      let imported := importClosure env #[library.root]
      for module in files do
        unless imported.contains module do
          report := report.add module .fileNotImported
            s!"{module}: its file is under {directory} and {library.root} does not import it"
    | .tests =>
      for module in files do
        unless moduleNames.contains module do
          report := report.add module .fileNotLoaded
            s!"{module}: its file is under {directory} and the audit's environment does not have it"
  return report

/-- A control: a module that the audit must refuse, by one rule. -/
structure Control where
  /-- What the control is, in the report. -/
  description : String
  /-- The control, audited as a library. -/
  library : Library
  /-- The rule that must refuse it. -/
  rule : Rule
  /-- Whether a finding by the rule is the one that refuses the control. -/
  isRefusal : Finding → Bool

/-- Whether the audit of the controls refuses a control by its rule. -/
def Control.refusedIn (control : Control) (report : Report) : Bool :=
  report.findings.any fun finding => finding.rule == control.rule && control.isRefusal finding

/-- Why a control is not replayed: it is a control of another rule. -/
def anotherRule : Option String := some "a control of another rule"

/-- Whether a finding is the kernel's refusal of the theorem of `False` that it never checked
(`Controls/Unchecked.lean`). -/
def refusesUnchecked (finding : Finding) : Bool :=
  finding.subject == `Zkc.Tools.Audit.Controls.Unchecked &&
    (finding.line.splitOn "'Zkc.Tools.Audit.Controls.unchecked'").length > 1

/-- The controls, whose files are in the directory of the compiler's package. A control that is
refused by its rule may be refused by others as well. -/
def controls (directory : System.FilePath) : Array Control := #[
  { description := "a theorem proved from an axiom"
    library := { name := "axiom", root := `Zkc.Tools.Audit.Controls.Axiom
                 imports := some coreImports, withoutReplay := anotherRule }
    rule := .axiom_
    -- the module system may keep the theorem under a private name
    isRefusal := fun finding => finding.subject matches .str _ "fromAxiom" },
  { description := "an `@[extern]` definition"
    library := { name := "extern", root := `Zkc.Tools.Audit.Controls.Extern
                 imports := some coreImports, withoutReplay := anotherRule }
    rule := .extern
    isRefusal := fun finding => finding.subject == `Zkc.Tools.Audit.Controls.externalAdd },
  { description := "an `@[implemented_by]` definition"
    library := { name := "implemented by", root := `Zkc.Tools.Audit.Controls.ImplementedBy
                 imports := some coreImports, withoutReplay := anotherRule }
    rule := .implementedBy
    isRefusal := fun finding => finding.subject == `Zkc.Tools.Audit.Controls.slowSucc },
  { description := "a private `@[extern]` definition"
    library := { name := "private extern", root := `Zkc.Tools.Audit.Controls.Extern
                 imports := some coreImports, withoutReplay := anotherRule }
    rule := .extern
    isRefusal := fun finding => finding.subject matches .str _ "privateExternalAdd" },
  { description := "a private `@[implemented_by]` definition"
    library := { name := "private implemented by", root := `Zkc.Tools.Audit.Controls.ImplementedBy
                 imports := some coreImports, withoutReplay := anotherRule }
    rule := .implementedBy
    isRefusal := fun finding => finding.subject matches .str _ "privateSlowSucc" },
  { description := "a counterfeit `@[implemented_by <name>._unsafe_rec]` definition"
    library := { name := "spoofed unsafe rec implemented by", root := `Zkc.Tools.Audit.Controls.ImplementedBy
                 imports := some coreImports, withoutReplay := anotherRule }
    rule := .implementedBy
    isRefusal := fun finding => finding.subject == `Zkc.Tools.Audit.Controls.spoofUnsafeRec },
  { description := "a bare counterfeit `<name>._unsafe_rec` implementation"
    library := { name := "bare counterfeit unsafe rec", root := `Zkc.Tools.Audit.Controls.ImplementedBy
                 imports := some coreImports, withoutReplay := anotherRule }
    rule := .implementedBy
    isRefusal := fun finding => finding.subject == `Zkc.Tools.Audit.Controls.hijack._unsafe_rec },
  { description := "a counterfeit constructor index: WrongLogic"
    library := { name := "counterfeit constructor index", root := `Zkc.Tools.Audit.Controls.ConstructorIndex
                 imports := some coreImports, withoutReplay := anotherRule }
    rule := .implementedBy
    isRefusal := fun finding => finding.subject == `Zkc.Tools.Audit.Controls.WrongLogic.ctorIdx },
  { description := "a counterfeit constructor index: WrongNative"
    library := { name := "counterfeit constructor index", root := `Zkc.Tools.Audit.Controls.ConstructorIndex
                 imports := some coreImports, withoutReplay := anotherRule }
    rule := .implementedBy
    isRefusal := fun finding => finding.subject == `Zkc.Tools.Audit.Controls.WrongNative.ctorIdx },
  { description := "a counterfeit constructor index: WrongTarget"
    library := { name := "counterfeit constructor index", root := `Zkc.Tools.Audit.Controls.ConstructorIndex
                 imports := some coreImports, withoutReplay := anotherRule }
    rule := .implementedBy
    isRefusal := fun finding => finding.subject == `Zkc.Tools.Audit.Controls.WrongTarget.ctorIdx },
  { description := "a theorem of `False` that the kernel never checked"
    library := { name := "unchecked", root := `Zkc.Tools.Audit.Controls.Unchecked }
    rule := .kernel
    isRefusal := refusesUnchecked },
  { description := "a theorem that uses a theorem of another module that the kernel never checked"
    -- a library of tests, whose imports are not ruled: it imports the control above
    library := { name := "uses unchecked", root := `Zkc.Tools.Audit.Controls.UsesUnchecked
                 kind := .tests }
    rule := .kernel
    -- its replay goes through the module that it imports
    isRefusal := refusesUnchecked },
  { description := "an earlier unchecked Phase 2 theorem behind a later unchecked Phase 1 definition"
    library := { name := "phase2 before phase1", root := `Zkc.Tools.Audit.Controls.Phase2BeforePhase1
                 kind := .tests }
    rule := .kernel
    isRefusal := refusesUnchecked },
  { description := "a duplicate theorem whose earlier copy depends on a forbidden axiom"
    library := { name := "duplicate axiom", root := `Zkc.Tools.Audit.Controls.DupAxiom
                 kind := .tests, withoutReplay := anotherRule }
    rule := .axiom_
    isRefusal := fun finding => finding.subject == `Zkc.Tools.Audit.Controls.usesDupAxiom },
  { description := "a duplicate theorem whose later copy was never checked by the kernel"
    library := { name := "duplicate unchecked", root := `Zkc.Tools.Audit.Controls.DupUnchecked
                 kind := .tests }
    rule := .kernel
    isRefusal := fun finding =>
      finding.subject == `Zkc.Tools.Audit.Controls.DupUncheckedB &&
      (finding.line.splitOn "dupUncheckedThm").length > 1 },
  { description := "an import of a module of the tests"
    library := { name := "import of the tests", root := `Zkc.Tools.Audit.Controls.Import
                 imports := some coreImports, withoutReplay := anotherRule }
    rule := .importOfTestsOrTools
    isRefusal := fun finding => finding.subject == `Zkc.Tools.Audit.Controls.Import },
  { description := "an import of Lean under the core's rule"
    library := { name := "import of Lean", root := `Zkc.Tools.Audit.Controls.ImportOutside
                 imports := some coreImports, withoutReplay := anotherRule }
    rule := .importOutside
    isRefusal := fun finding => finding.subject == `Zkc.Tools.Audit.Controls.ImportOutside },
  { description := "a file that the root does not import"
    library := { name := "unreached", root := `Zkc.Tools.Audit.Controls.Unreached
                 imports := some coreImports, directory, withoutReplay := anotherRule }
    rule := .fileNotImported
    isRefusal := fun finding => finding.subject == `Zkc.Tools.Audit.Controls.Unreached.Apart },
  { description := "a file of a library of tests that the audit does not load"
    library := { name := "unloaded", root := `Zkc.Tools.Audit.Controls.Unreached, kind := .tests
                 directory, withoutReplay := anotherRule }
    rule := .fileNotLoaded
    isRefusal := fun finding => finding.subject == `Zkc.Tools.Audit.Controls.Unreached.Apart },
  { description := "a library without a file"
    library := { name := "absent", root := `Zkc.Tools.Audit.Controls.Absent
                 directory, withoutReplay := anotherRule }
    rule := .moduleMissing
    isRefusal := fun finding => finding.subject == `Zkc.Tools.Audit.Controls.Absent },
  { description := "a module for any dialect that imports the vocabulary through another module"
    library := { name := "layers", root := `Zkc.Tools.Audit.Controls.Layers
                 generic := #[`Zkc.Tools.Audit.Controls.Layers]
                 concrete := #[`Zkc.Core.Program.Vocabulary], withoutReplay := anotherRule }
    rule := .layers
    -- the path of imports goes through the module that the control imports
    isRefusal := fun finding => finding.subject == `Zkc.Tools.Audit.Controls.Layers &&
      (finding.line.splitOn "Zkc.Core.Program.Located").length > 1 }]

/-- Whether a module is built: the search path has its object. A module root belongs to one
package of the repository, so Lean finds every module of a workspace by its name. -/
def built (module : Name) : IO Bool := do
  -- the search path gives where the object of a module would be, whether or not it is there
  match ← (← searchPathRef.get).findWithExt "olean" module with
  | some file => file.pathExists
  | none => return false

/-- The modules that the audit imports for a library: the root of a library proper, and the
modules of the files of a library of tests that are built. -/
def modulesToLoad (library : Library) : IO (Array Name) := do
  match library.kind, library.directory with
  | .library, _ => return #[library.root]
  | .tests, some directory => (← libraryFiles directory library.root).filterM built
  | .tests, none => return #[]

/-- The directory of the package of the running executable, which Lake builds as
`<package>/.lake/build/bin/<name>`. -/
def packageDirectory : IO System.FilePath := do
  let path ← IO.appPath
  match path.parent >>= (·.parent) >>= (·.parent) >>= (·.parent) with
  | some directory =>
    unless ← (directory / "lakefile.toml").pathExists do
      throw (IO.userError s!"{path} is not in the build directory of a package")
    return directory
  | none => throw (IO.userError s!"{path} is not in the build directory of a package")

/-- An audit profile combining a set of libraries, a package policy, and profile-specific
negative controls. Multiple profiles share one loaded environment and base-environment cache
under `runProfiles`. -/
structure Profile where
  name : String
  libraries : System.FilePath → Array Library
  policy : Policy := {}
  additionalControls : Array Control := #[]
  includeSharedControls : Bool := true

/-- Audits one or more profiles whose files are in the package of the running executable, sharing
a single loaded environment and base-environment cache, checks the generated-helper fixture once,
and verifies every profile's negative controls under that profile's policy. Exits 0 only when
every profile has zero findings, the generated fixture passes, and every control is refused. -/
def runProfiles (profiles : Array Profile)
    (compilerDirectory : System.FilePath → System.FilePath := id) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let directory ← packageDirectory
  let resolved := profiles.map fun p => (p, p.libraries directory)
  let mut modules : Array Import := #[]
  let mut seenModules : Std.HashSet Name := {}
  for (_, libs) in resolved do
    for library in libs do
      for module in ← modulesToLoad library do
        unless seenModules.contains module do
          seenModules := seenModules.insert module
          modules := modules.push { module }
  let env ← importModules modules {} (loadExts := false) (level := .private)
  let baseCache ← IO.mkRef ({} : Std.HashMap (Array Name) Environment)
  let mut allFindings := 0
  let mut totalLibraries := 0
  for (profile, libs) in resolved do
    if profiles.size > 1 then
      IO.println s!"=== audit profile: {profile.name} ==="
    let report ← audit env libs profile.policy (some baseCache)
    for finding in report.findings do IO.println finding.line
    for line in report.lines do IO.println line
    IO.println s!"{report.declarations} declarations, which reach {report.reached} constants and the axioms {", ".intercalate (report.axioms.toList.map toString)}"
    allFindings := allFindings + report.findings.size
    totalLibraries := totalLibraries + libs.size
  -- the controls: load all built control roots once across every profile
  let sharedControls := controls (compilerDirectory directory)
  let profileControls := profiles.map fun p =>
    (p, (if p.includeSharedControls then sharedControls else #[]) ++ p.additionalControls)
  let mut controlModules : Array Import := #[]
  let mut seenControlMods : Std.HashSet Name := {}
  for (_, ctrls) in profileControls do
    for control in ctrls do
      let module := control.library.root
      if (← built module) && !seenControlMods.contains module then
        seenControlMods := seenControlMods.insert module
        controlModules := controlModules.push { module }
  unless seenControlMods.contains `Zkc.Tools.Audit.Controls.Generated do
    controlModules := controlModules.push { module := `Zkc.Tools.Audit.Controls.Generated }
  let controlEnv ← importModules controlModules {} (loadExts := false) (level := .private)
  let generated ← audit controlEnv #[{
    name := "generated helpers", root := `Zkc.Tools.Audit.Controls.Generated,
    imports := some coreImports }] (baseCache? := some baseCache)
  let generatedAccepted := generated.findings.isEmpty && generated.constructorIndices == 8
  IO.println s!"control, generated helpers (public, private, empty, indexed, mutual, nested, polymorphic): {if generatedAccepted then "accepted" else "NOT accepted"}; {generated.constructorIndices} recognized constructor indices"
  for finding in generated.findings do IO.println finding.line
  let mut totalControls := 0
  let mut refused := 0
  for (profile, ctrls) in profileControls do
    for control in ctrls do
      -- each control is audited alone under its profile's policy
      let found := control.refusedIn (← audit controlEnv #[control.library] profile.policy (some baseCache))
      totalControls := totalControls + 1
      if found then refused := refused + 1
      IO.println s!"control, {control.description}: {if found then "refused" else "NOT refused"} by the rule: {control.rule.describe}"
  IO.println s!"audit: {allFindings} findings in {totalLibraries} libraries; {refused} of the {totalControls} controls are refused"
  return if allFindings == 0 && generatedAccepted && refused == totalControls then 0 else 1

/-- Audits libraries whose files are in the package of the running executable, and the
controls, whose files are in the compiler's package (`compilerDirectory`, from the directory of
the running executable's package); prints the findings, what was done for each library, the
counts and the controls. The exit code is 0 only when the libraries and generated-helper
fixture pass and the audit refuses every negative control by its rule. -/
def run (libraries : System.FilePath → Array Library)
    (compilerDirectory : System.FilePath → System.FilePath := id) (policy : Policy := {})
    (additionalControls : Array Control := #[]) : IO UInt32 :=
  runProfiles #[{ name := "default", libraries, policy, additionalControls }] compilerDirectory

end Zkc.Tools.Audit
