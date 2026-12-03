import Zkc.Frontend
import Zkc.Tools.Frontend.Bench

/-!
# The commands of `zkc-check`

`names` resolves the files and their imports. `resolutions` lists the resolved paths,
`instances` reports instantiated declarations, and `types` checks bodies and emits packages.
`bench` measures those compiler phases. Library directories are searched in command-line order.
-/

namespace Zkc.Tools.Frontend.Names

open Zkc.Frontend
open Zkc.Frontend.Syntax

/-- Reads and parses one source file. -/
def readInput (path : String) : IO SourceInput := do
  let source ← IO.FS.readBinFile path
  return { name := path, parsed := parse path source }

/-- The loader of library modules: the first directory that has the file of the path. -/
def libraryLoader (directories : Array System.FilePath) (names : Array String) :
    IO (Option SourceInput) := do
  for directory in directories do
    let file := (names.foldl (· / ·) directory).addExtension "zkc"
    if ← file.pathExists then
      return some (← readInput file.toString)
  return none

structure Options where
  libraries : Array System.FilePath := #[]
  goals : Array String := #[]
  output : Option System.FilePath := none
  repetitions : Nat := 5
  files : Array String := #[]
  /-- `instances` prints every instance with what it holds. -/
  contents : Bool := false
  /-- `bench` emits structured JSON instead of prose. -/
  json : Bool := false

/-- `[--library <dir>]… [--repeat <n>] [--json] <files>…` -/
def readOptions : List String → Options → Except String Options
  | "--library" :: [], _ => .error "--library requires a directory"
  | "--library" :: directory :: rest, options =>
    if directory.startsWith "-" then .error s!"--library requires a directory, got `{directory}`"
    else readOptions rest { options with libraries := options.libraries.push directory }
  | "--goal" :: [], _ => .error "--goal requires a selector"
  | "--goal" :: goal :: rest, options =>
    if goal.startsWith "-" then .error "--goal requires a selector"
    else readOptions rest { options with goals := options.goals.push goal }
  | "--output" :: [], _ => .error "--output requires one directory"
  | "--output" :: directory :: rest, options =>
    if options.output.isSome || directory.startsWith "-" then .error "--output requires one directory"
    else readOptions rest { options with output := some directory }
  | "--contents" :: rest, options => readOptions rest { options with contents := true }
  | "--json" :: rest, options => readOptions rest { options with json := true }
  | "--repeat" :: [], _ => .error "--repeat requires a number"
  | "--repeat" :: count :: rest, options =>
    if count.startsWith "-" then .error s!"--repeat takes a number, not `{count}`"
    else
      match count.toNat? with
      | some n => readOptions rest { options with repetitions := n }
      | none => .error s!"--repeat takes a number, not `{count}`"
  | file :: rest, options =>
    if file.startsWith "-" then .error s!"unknown option `{file}`"
    else readOptions rest { options with files := options.files.push file }
  | [], options => .ok options

/-- The counts that `names` prints for a program it accepts. -/
def summary (check : NameCheck) (givenCount : Nat) : String :=
  let program := check.program
  let library := (program.files.filter (·.fromLibrary)).size
  s!"accept: {program.files.size} files ({givenCount} given, {library} from the library), {program.declarations.size} declarations, {program.imports.size} imports, {check.resolutions.size} resolved paths"

/-- `names [--library <dir>]… <files>…`: the refusals, one per line, or the summary. The exit
code is 1 when a name is refused. -/
def names (options : Options) : IO UInt32 := do
  let inputs ← options.files.mapM readInput
  let check ← checkNames inputs (libraryLoader options.libraries)
  if check.refusals.isEmpty then
    IO.println (summary check inputs.size)
    return 0
  for refusal in check.refusals do
    IO.println s!"{refusal.span.file}: {refusal.render}"
  return 1

/-- The line and column of a byte of a source, the column in characters. -/
def place (source : ByteArray) (byte : Nat) : Nat × Nat := Id.run do
  let mut line := 1
  let mut column := 1
  for index in [0:min byte source.size] do
    let b := source[index]!
    if b == 10 then
      line := line + 1
      column := 1
    else if b &&& 0xC0 != 0x80 then column := column + 1
  return (line, column)

/-- The names and `::` that start at a byte: the text of a path without its static arguments. -/
def pathTextAt (source : ByteArray) (byte : Nat) : String := Id.run do
  let mut bytes := ByteArray.empty
  for index in [byte:source.size] do
    let b := source[index]!
    let isName := (b >= 48 && b <= 57) || (b >= 65 && b <= 90) || (b >= 97 && b <= 122) ||
      b == 95 || b == 58 || b >= 0x80
    if !isName then break
    bytes := bytes.push b
  return (String.fromUTF8? bytes).getD "?"

/-- The checks left incomplete, one per line with their chains: a budget of the compiler ran out
in each. -/
def printIncomplete (incomplete : Array Diagnostic) : IO Unit :=
  for diagnostic in incomplete do
    IO.println s!"{diagnostic.span.file}: {diagnostic.render Renderer.plain}"

/-- The first word of a summary: `refuse` when something is refused, `incomplete` when nothing
is and a check is incomplete (a budget of the compiler ran out: SP10), `accept` otherwise. -/
def verdict (refused : Bool) (incomplete : Array Diagnostic) : String :=
  if refused then "refuse" else if incomplete.isEmpty then "accept" else "incomplete"

/-- The exit code of a verdict: 0 to accept, 1 to refuse, 3 for an incomplete check. -/
def exitCode (refused : Bool) (incomplete : Array Diagnostic) : UInt32 :=
  if refused then 1 else if incomplete.isEmpty then 0 else 3

/-- `resolutions [--library <dir>]… <files>…`: every entry of the table of each given file, in
the order of the text: the place, the path, and its steps. -/
def resolutions (options : Options) : IO UInt32 := do
  let inputs ← options.files.mapM readInput
  let check ← checkNames inputs (libraryLoader options.libraries)
  for refusal in check.refusals do
    IO.println s!"{refusal.span.file}: {refusal.render}"
  for index in [0:check.program.files.size] do
    let file := check.program.files[index]!
    unless options.files.contains file.name do continue
    let source ← IO.FS.readBinFile file.name
    let table := (check.resolutions.files[index]?).getD {}
    let entries := (table.toArray.qsort fun a b => a.1 < b.1)
    for (byte, resolution) in entries do
      let (line, column) := place source byte.toNat
      IO.println s!"{file.name}:{line}:{column} {pathTextAt source byte.toNat} = {renderResolution check.program resolution}"
  return if check.refusals.isEmpty then 0 else 1

/-- `instances [--library <dir>]… <files>…`: the refusals of names, or those of instances with
their chains, or a summary: the instances by kind and the default instances of each declaration
that has some. The exit code is 1 when something is refused. -/
def instances (options : Options) : IO UInt32 := do
  let inputs ← options.files.mapM readInput
  let check ← checkNames inputs (libraryLoader options.libraries)
  unless check.refusals.isEmpty do
    for refusal in check.refusals do IO.println s!"{refusal.span.file}: {refusal.render}"
    return 1
  let result := checkInstances check (inputs.map (·.name))
  for text in result.state.reports do IO.println s!"report: {text}"
  unless result.refusals.isEmpty do
    for refusal in result.refusals do IO.println s!"{refusal.span.file}: {refusal.render}"
    return 1
  printIncomplete result.incomplete
  let counts := result.countsByKind.toList.map fun (kind, count) => s!"{count} {kind}"
  IO.println s!"{verdict false result.incomplete}: {result.state.results.instanceCount} instances ({", ".intercalate counts}) from signature and default checks"
  if options.contents then
    for id in result.state.table.requestedIds do
      let entry := result.state.table.entryAt! id
      let description := match ((Static.describeInstance entry.key.declaration
          entry.key.arguments).run result.context result.state).1 with
        | .ok text => text
        | .error _ => "?"
      let content := match entry.state with
        | .done (.data content) => Instances.renderContent result.state content
        | .exhausted exhaustion => s!"nothing: it is not checked, {exhaustion.describe}"
        | _ => "failed"
      IO.println s!"instance {description} holds {content}"
  let program := check.program
  for entry in result.state.defaults do
    let name := program.nameOf entry.declaration
    match entry.none?, entry.first with
    | some reason, _ => IO.println s!"no default instance of `{name}`: {reason}"
    | none, some first => IO.println s!"default instances of `{name}`: {entry.count}, the first `{first}`"
    | none, none => IO.println s!"default instances of `{name}`: none holds its `where`"
  return exitCode false result.incomplete


/-- Type the source bodies and report admission of their emitted packages. -/
def types (options : Options) : IO UInt32 := do
  let inputs ← options.files.mapM readInput
  let check ← checkNames inputs (libraryLoader options.libraries)
  unless check.refusals.isEmpty do
    for refusal in check.refusals do IO.println s!"{refusal.span.file}: {refusal.render}"
    return 1
  let instances := checkInstances check (inputs.map (·.name))
  let result := checkTyping instances (inputs.map (·.name))
  for refusal in result.refusals do IO.println s!"{refusal.span.file}: {refusal.render}"
  printIncomplete result.incomplete
  let mut admitted := 0
  let mut waiting := 0
  let mut typedOnly := 0
  let mut failed := 0
  let mut exhausted := 0
  for report in result.packages do
    match report.outcome with
    | .admitted package =>
      admitted := admitted + 1
      IO.println s!"package {report.description}: admitted, {package.admitted.program.headers.fns.length} functions"
    | .refused source errors =>
      failed := failed + 1
      IO.println s!"package {report.description}: refused by the core: {source.describeRefusals errors}"
    | .waiting reason =>
      waiting := waiting + 1
      IO.println s!"package {report.description}: waiting for {reason}"
    | .typedOnly reason =>
      typedOnly := typedOnly + 1
      IO.println s!"package {report.description}: typed, not emitted: {reason}"
    | .defect message =>
      failed := failed + 1
      IO.println s!"package {report.description}: not emitted: {message}"
    | .exhausted exhaustion =>
      exhausted := exhausted + 1
      IO.println s!"package {report.description}: not checked: {exhaustion.describe}"
  IO.println s!"packages: {admitted} admitted, {waiting} waiting, {typedOnly} typed only, {failed} failed, {exhausted} incomplete"
  for report in result.schemes do
    IO.println s!"scheme {report.name}: {report.outcome.describe}"
  -- the sites of every protocol typed: from a core site to its event, part, name and place (EV3)
  let bodies := result.state.results.bodies.entries.toList.mergeSort (fun a b => a.key ≤ b.key)
  for entry in bodies do
    let .done (.protocol code) := entry.state | continue
    unless code.sites.isEmpty do
      IO.println s!"sites of {code.name}:"
    for number in [0:code.sites.size] do
      let site := code.sites[number]!
      let place := s!"{site.place.file}:{site.place.startLine}:{site.place.startColumn}"
      let iteration := if site.iteration.isEmpty then ""
        else s!", iteration {".".intercalate (site.iteration.toList.map toString)}"
      IO.println s!"  {number}: event {site.event}, {site.part}{(site.name.map (s!", {·}")).getD ""}{iteration}, {place}"
    unless code.specificationArguments.isEmpty do
      IO.println s!"specification arguments of {code.name}:"
    for argument in code.specificationArguments do
      IO.println s!"  site {argument.site}, port {argument.port}: `{argument.text}`, a `{argument.type}`"
  -- the obligations that the laws typed leave (SP10)
  for obligation in result.state.results.obligations do
    IO.println s!"obligation: the law `{obligation.law}` of `{obligation.module}` ({obligation.place.file}:{obligation.place.startLine})"
  return exitCode (!result.refusals.isEmpty || failed > 0) result.incomplete

/-- Measure each frontend compiler phase end-to-end up to package admission, threading the compiler
`Session` linearly (`refcount == 1`) through every iteration so previous phase snapshots never
trigger copy-on-write duplication or retain dead heap across runs. -/
def bench (options : Options) : IO UInt32 := do
  let machineDesc ← Bench.machine
  let toolchain := s!"Lean {Lean.versionString}"
  let mut maxPeakKiB ← Bench.statusField "VmHWM"
  let mut parseMeasure : Bench.Measure := {}
  let mut loadMeasure : Bench.Measure := {}
  let mut assembleMeasure : Bench.Measure := {}
  let mut resolveMeasure : Bench.Measure := {}
  let mut instanceMeasure : Bench.Measure := {}
  let mut typeMeasure : Bench.Measure := {}
  let mut emitMeasure : Bench.Measure := {}
  let mut totalMeasure : Bench.Measure := {}

  let mut givenLines : Nat := 0
  let mut libraryFiles : Nat := 0
  let mut libraryLines : Nat := 0
  let mut progFiles : Nat := 0
  let mut progDecls : Nat := 0
  let mut progImports : Nat := 0
  let mut resolvedPaths : Nat := 0
  let mut rootInstanceCount : Nat := 0
  let mut bodiesCount : Nat := 0
  let mut typedCount : Nat := 0
  let mut defaultsCount : Nat := 0
  let mut rowsCount : Nat := 0
  let mut typeRefusalCount : Nat := 0
  let mut packagesCount : Nat := 0
  let mut admittedCount : Nat := 0
  let mut failedCount : Nat := 0
  let mut finalRefusals : Array Refusal := #[]
  let mut finalIncomplete : Array Diagnostic := #[]
  let mut finalPkgErrors : Array String := #[]

  let totalRuns := options.repetitions + 1
  for iter in [0:totalRuns] do
    let isCold := iter == 0
    let isLast := iter + 1 == totalRuns
    let iterStartKiB ← Bench.statusField "VmRSS"
    let iterStartNanos ← IO.monoNanosNow

    -- 1. Read and parse given input files (counting lines from the same bytes).
    let parseStartKiB ← Bench.statusField "VmRSS"
    Bench.resetPeak
    let t0 ← IO.monoNanosNow
    let mut inputs : Array SourceInput := Array.mkEmpty options.files.size
    let mut iterGivenLines : Nat := 0
    for path in options.files do
      let source ← IO.FS.readBinFile path
      if isCold then
        iterGivenLines := iterGivenLines + Bench.countLines source
      inputs := inputs.push { name := path, parsed := parse path source }
    let parseNanos := (← IO.monoNanosNow) - t0
    let parsePeakKiB ← Bench.statusField "VmHWM"
    parseMeasure := parseMeasure.record isCold parseNanos parseStartKiB parsePeakKiB
    maxPeakKiB := max maxPeakKiB parsePeakKiB
    if isCold then givenLines := iterGivenLines

    -- 2. Load library modules (instrumented per call) and assemble the program.
    let asmStartKiB ← Bench.statusField "VmRSS"
    Bench.resetPeak
    let loadNanosRef ← IO.mkRef (0 : Nat)
    let libFilesRef ← IO.mkRef (0 : Nat)
    let libLinesRef ← IO.mkRef (0 : Nat)
    let load (names : Array String) : IO (Option SourceInput) := do
      let lt0 ← IO.monoNanosNow
      let mut found : Option (String × ByteArray) := none
      for directory in options.libraries do
        let file := (names.foldl (· / ·) directory).addExtension "zkc"
        if ← file.pathExists then
          let bytes ← IO.FS.readBinFile file.toString
          found := some (file.toString, bytes)
          break
      let result := found.map fun (p, bytes) => ({ name := p, parsed := parse p bytes } : SourceInput)
      let dt := (← IO.monoNanosNow) - lt0
      loadNanosRef.modify (· + dt)
      if let some (_, bytes) := found then
        libFilesRef.modify (· + 1)
        libLinesRef.modify (· + Bench.countLines bytes)
      return result
    let t1 ← IO.monoNanosNow
    let assembly ← assemble inputs load
    let iterProgFiles := assembly.program.files.size
    let iterProgDecls := assembly.program.declarations.size
    let iterProgImports := assembly.program.imports.size
    let assembled := ({ Driver.Session.start with inputNames := inputs.map (·.name) } : Driver.Session).run
      (Driver.assemble assembly)
    let totalAsmNanos := (← IO.monoNanosNow) - t1
    let asmPeakKiB ← Bench.statusField "VmHWM"
    let loadNanos ← loadNanosRef.get
    let assembleNanos := totalAsmNanos - loadNanos
    loadMeasure := loadMeasure.record isCold loadNanos asmStartKiB asmPeakKiB
    assembleMeasure := assembleMeasure.record isCold assembleNanos asmStartKiB asmPeakKiB
    maxPeakKiB := max maxPeakKiB asmPeakKiB
    if isLast then
      libraryFiles ← libFilesRef.get
      libraryLines ← libLinesRef.get
      progFiles := iterProgFiles
      progDecls := iterProgDecls
      progImports := iterProgImports

    -- 3. Resolve names (consumes `assembled` linearly).
    let resolveStartKiB ← Bench.statusField "VmRSS"
    Bench.resetPeak
    let t2 ← IO.monoNanosNow
    let named := assembled.run Driver.resolve
    let resolveNanos := (← IO.monoNanosNow) - t2
    let resolvePeakKiB ← Bench.statusField "VmHWM"
    resolveMeasure := resolveMeasure.record isCold resolveNanos resolveStartKiB resolvePeakKiB
    maxPeakKiB := max maxPeakKiB resolvePeakKiB
    if isLast then
      resolvedPaths := named.state.env.modules.resolutions.size

    -- 4. Instantiate roots (consumes `named` linearly; capture root instance count before typing).
    let instStartKiB ← Bench.statusField "VmRSS"
    Bench.resetPeak
    let t3 ← IO.monoNanosNow
    let instances := checkRoots (NameCheck.mk named)
    let iterRootInstances := instances.state.results.instanceCount
    let instNanos := (← IO.monoNanosNow) - t3
    let instPeakKiB ← Bench.statusField "VmHWM"
    instanceMeasure := instanceMeasure.record isCold instNanos instStartKiB instPeakKiB
    maxPeakKiB := max maxPeakKiB instPeakKiB
    if isLast then
      rootInstanceCount := iterRootInstances

    -- 5. Type reached bodies and default instances (consumes `instances` linearly).
    let typeStartKiB ← Bench.statusField "VmRSS"
    Bench.resetPeak
    let t4 ← IO.monoNanosNow
    let bodies := typeBodiesOf instances
    let typeNanos := (← IO.monoNanosNow) - t4
    let typePeakKiB ← Bench.statusField "VmHWM"
    typeMeasure := typeMeasure.record isCold typeNanos typeStartKiB typePeakKiB
    maxPeakKiB := max maxPeakKiB typePeakKiB

    -- 6. Emit and admit packages (consumes `bodies` linearly).
    let emitStartKiB ← Bench.statusField "VmRSS"
    Bench.resetPeak
    let t5 ← IO.monoNanosNow
    let checked := TypingCheck.mk (bodies.session.run Driver.packages)
    let emitNanos := (← IO.monoNanosNow) - t5
    let emitPeakKiB ← Bench.statusField "VmHWM"
    emitMeasure := emitMeasure.record isCold emitNanos emitStartKiB emitPeakKiB
    maxPeakKiB := max maxPeakKiB emitPeakKiB

    let iterTotalNanos := (← IO.monoNanosNow) - iterStartNanos
    totalMeasure := totalMeasure.record isCold iterTotalNanos iterStartKiB maxPeakKiB

    if isLast then
      let typed := checked.state
      bodiesCount := typed.results.bodies.entries.size
      typedCount := typed.results.finished.size
      defaultsCount := typed.results.defaults.foldl (· + ·.count) 0
      rowsCount := typed.results.rows.size
      typeRefusalCount := (checked.session.refusalsOf #["types", "defaults", "default bodies"]).size
      finalRefusals := checked.session.refusalsOf
        #["assemble", "names", "instances", "types", "defaults", "default bodies", "packages"]
      finalIncomplete := checked.incomplete
      packagesCount := checked.packages.size
      let mut adm := 0
      let mut fl := 0
      let mut pkgErrs : Array String := #[]
      for report in checked.packages do
        match report.outcome with
        | .admitted _ => adm := adm + 1
        | .refused source errors =>
          fl := fl + 1
          pkgErrs := pkgErrs.push s!"package {report.description}: refused by the core: {source.describeRefusals errors}"
        | .defect message =>
          fl := fl + 1
          pkgErrs := pkgErrs.push s!"package {report.description}: not emitted: {message}"
        | _ => pure ()
      admittedCount := adm
      failedCount := fl
      finalPkgErrors := pkgErrs

  for refusal in finalRefusals do
    IO.eprintln s!"{refusal.span.file}: {refusal.render}"
  for msg in finalPkgErrors do
    IO.eprintln msg
  for diagnostic in finalIncomplete do
    IO.eprintln s!"{diagnostic.span.file}: {diagnostic.render Renderer.plain}"

  let totalWarmMinJson := if totalMeasure.warm.isEmpty then "null"
    else Bench.milliseconds (Bench.minValue totalMeasure.warm)
  let totalWarmMedJson := if totalMeasure.warm.isEmpty then "null"
    else Bench.milliseconds (Bench.median totalMeasure.warm)

  if options.json then
    let phases := [
      Bench.measureJson "read and parse" parseMeasure,
      Bench.measureJson "load libraries" loadMeasure,
      Bench.measureJson "assemble" assembleMeasure,
      Bench.measureJson "resolve" resolveMeasure,
      Bench.measureJson "instantiate" instanceMeasure,
      Bench.measureJson "type" typeMeasure,
      Bench.measureJson "emit and admit" emitMeasure]
    let filesJson := "[" ++ ", ".intercalate (options.files.toList.map Bench.jsonEscape) ++ "]"
    IO.println s!"\{\"machine\": {Bench.jsonEscape machineDesc}, \"toolchain\": {Bench.jsonEscape toolchain}, \"files\": {filesJson}, \"lines\": {givenLines}, \"libraryFiles\": {libraryFiles}, \"libraryLines\": {libraryLines}, \"repetitions\": {options.repetitions}, \"program\": \{\"files\": {progFiles}, \"declarations\": {progDecls}, \"imports\": {progImports}}, \"resolvedPaths\": {resolvedPaths}, \"instances\": {rootInstanceCount}, \"bodies\": {bodiesCount}, \"typed\": {typedCount}, \"defaults\": {defaultsCount}, \"packages\": {packagesCount}, \"admitted\": {admittedCount}, \"refusals\": {finalRefusals.size}, \"failed\": {failedCount}, \"incomplete\": {finalIncomplete.size}, \"totalColdMs\": {Bench.milliseconds totalMeasure.cold}, \"totalWarmMinMs\": {totalWarmMinJson}, \"totalWarmMedianMs\": {totalWarmMedJson}, \"phases\": [{", ".intercalate phases}], \"processPeakKiB\": {maxPeakKiB}, \"processPeakMiB\": {Bench.mebibytes maxPeakKiB}}"
  else
    IO.println s!"machine: {machineDesc}"
    IO.println s!"toolchain: {toolchain}"
    IO.println s!"files: {options.files.size} given ({givenLines} lines), {libraryFiles} from library ({libraryLines} lines)"
    IO.println s!"program: {progFiles} files, {progDecls} declarations, {progImports} imports, {resolvedPaths} resolved paths"
    IO.println s!"instances: {rootInstanceCount} root, {bodiesCount} bodies ({typedCount} typed, {defaultsCount} defaults, {rowsCount} rows), packages: {packagesCount} ({admittedCount} admitted, {failedCount} failed), refusals: {finalRefusals.size} ({typeRefusalCount} typing), incomplete: {finalIncomplete.size}"
    IO.println Bench.reportTableHeader
    IO.println (Bench.reportTableRow "read and parse" parseMeasure)
    IO.println (Bench.reportTableRow "load libraries" loadMeasure)
    IO.println (Bench.reportTableRow "assemble" assembleMeasure)
    IO.println (Bench.reportTableRow "resolve" resolveMeasure)
    IO.println (Bench.reportTableRow "instantiate" instanceMeasure)
    IO.println (Bench.reportTableRow "type" typeMeasure)
    IO.println (Bench.reportTableRow "emit and admit" emitMeasure)
    IO.println (Bench.reportTableRow "total" totalMeasure)
    IO.println s!"process peak resident {Bench.mebibytes maxPeakKiB} MiB"
  return exitCode (!finalRefusals.isEmpty || failedCount > 0) finalIncomplete

end Zkc.Tools.Frontend.Names
