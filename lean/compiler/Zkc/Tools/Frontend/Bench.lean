import Zkc.Frontend
import Zkc.Tools.TestRunner

/-!
# `zkc-syntax bench`

Time and peak memory of reading, lexing, parsing and formatting one file. Each phase runs once
cold, in the order of the pipeline, then `repetitions` more times warm; the times reported are the
cold one and the minimum and median of the warm ones. The peak resident memory of a phase is
read from `/proc/self/status` (`VmHWM`) after the peak was reset to the current resident size
through `/proc/self/clear_refs`, taking the maximum across both the cold and warm runs; the
overall process peak tracks the maximum across all phases.
-/

namespace Zkc.Tools.Frontend.Bench

open Zkc.Frontend.Syntax

inductive Phase where
  | lex
  | parse
  | all
  deriving BEq

/-- A field of `/proc/self/status`, in kibibytes; 0 where the file is not available. -/
def statusField (field : String) : IO Nat := do
  try
    let text ← IO.FS.readFile "/proc/self/status"
    for line in text.splitOn "\n" do
      if line.startsWith (field ++ ":") then
        let digits := (line.toList.drop (field.length + 1)).filter Char.isDigit
        return (String.ofList digits).toNat!
    return 0
  catch _ => return 0

def resetPeak : IO Unit := do
  try IO.FS.writeFile "/proc/self/clear_refs" "5" catch _ => pure ()

def trimSpaces (text : String) : String :=
  let isSpace (c : Char) := c == ' ' || c == '\t'
  String.ofList ((text.toList.dropWhile isSpace).reverse.dropWhile isSpace).reverse

/-- RFC 8259 JSON string escaping, shared with `Zkc.Tools.TestRunner`. -/
abbrev jsonEscape : String → String := Zkc.Tools.TestRunner.jsonEscape

/-- The model of the processor and the number of logical processors, from `/proc/cpuinfo`. -/
def machine : IO String := do
  try
    let text ← IO.FS.readFile "/proc/cpuinfo"
    let lines := text.splitOn "\n"
    let models := lines.filter (·.startsWith "model name")
    let model := match models.head? with
      | some line => trimSpaces (((line.splitOn ":").drop 1).foldl (· ++ ·) "")
      | none => "unknown processor"
    let memory ← try
        let info ← IO.FS.readFile "/proc/meminfo"
        let total := (info.splitOn "\n").find? (·.startsWith "MemTotal:")
        pure (match total with
          | some line =>
            let kib := (String.ofList ((line.toList.filter Char.isDigit))).toNat!
            s!", {kib / 1048576} GiB of memory"
          | none => "")
      catch _ => pure ""
    return s!"{model}, {models.length} logical processors{memory}"
  catch _ => return "unknown machine"

def milliseconds (nanos : Nat) : String :=
  let hundredths := nanos / 10000
  s!"{hundredths / 100}.{if hundredths % 100 < 10 then "0" else ""}{hundredths % 100}"

def mebibytes (kib : Nat) : String :=
  let tenths := kib * 10 / 1024
  s!"{tenths / 10}.{tenths % 10}"

/-- Exact median of a non-empty array of nanoseconds (averages the two middle elements when even). -/
def median (values : Array Nat) : Nat :=
  let sorted := values.qsort (· < ·)
  let n := sorted.size
  if n == 0 then 0
  else if n % 2 == 1 then sorted[n / 2]!
  else (sorted[n / 2 - 1]! + sorted[n / 2]!) / 2

def minValue (values : Array Nat) : Nat :=
  if values.isEmpty then 0 else values.foldl min values[0]!

structure Measure where
  cold : Nat := 0
  warm : Array Nat := #[]
  startKiB : Nat := 0
  peakKiB : Nat := 0

/-- Record one sample (cold when `isCold`, warm otherwise) into an accumulated `Measure`. -/
def Measure.record (m : Measure) (isCold : Bool) (nanos startKiB peakKiB : Nat) : Measure :=
  if isCold then
    { cold := nanos, warm := m.warm, startKiB, peakKiB }
  else
    { m with warm := m.warm.push nanos, peakKiB := max m.peakKiB peakKiB }

/-- Runs `action` once cold, then `repetitions` times warm, taking the maximum `VmHWM` observed
across both the cold and warm runs. -/
def measure {α : Type} (repetitions : Nat) (action : Nat → IO α) (use : α → IO Unit) :
    IO (α × Measure) := do
  let startKiB ← statusField "VmRSS"
  resetPeak
  let begin ← IO.monoNanosNow
  let result ← action 0
  let cold := (← IO.monoNanosNow) - begin
  use result
  let coldPeak ← statusField "VmHWM"
  let mut warm := #[]
  for i in [0:repetitions] do
    let begin ← IO.monoNanosNow
    let again ← action (i + 1)
    warm := warm.push ((← IO.monoNanosNow) - begin)
    use again
  let warmPeak ← statusField "VmHWM"
  let peakKiB := max coldPeak warmPeak
  return (result, { cold, warm, startKiB, peakKiB })

def padRight (text : String) (width : Nat) : String :=
  if text.length >= width then text
  else text ++ String.ofList (List.replicate (width - text.length) ' ')

def padLeft (text : String) (width : Nat) : String :=
  if text.length >= width then text
  else String.ofList (List.replicate (width - text.length) ' ') ++ text

def report (name : String) (m : Measure) : String :=
  let warm := if m.warm.isEmpty then "-" else
    s!"{milliseconds (minValue m.warm)} / {milliseconds (median m.warm)}"
  s!"{name}: cold {milliseconds m.cold} ms, warm min / median {warm} ms, peak resident {mebibytes m.peakKiB} MiB (resident at start {mebibytes m.startKiB} MiB)"

def reportTableHeader : String :=
  s!"{padRight "phase" 16}  {padLeft "cold (ms)" 10}  {padLeft "warm min" 10}  {padLeft "warm med" 10}  {padLeft "peak (MiB)" 10}"

def reportTableRow (name : String) (m : Measure) : String :=
  let warmMin := if m.warm.isEmpty then "-" else milliseconds (minValue m.warm)
  let warmMed := if m.warm.isEmpty then "-" else milliseconds (median m.warm)
  s!"{padRight name 16}  {padLeft (milliseconds m.cold) 10}  {padLeft warmMin 10}  {padLeft warmMed 10}  {padLeft (mebibytes m.peakKiB) 10}"

def measureJson (name : String) (m : Measure) : String :=
  let warmMin := if m.warm.isEmpty then "null" else milliseconds (minValue m.warm)
  let warmMedian := if m.warm.isEmpty then "null" else milliseconds (median m.warm)
  s!"\{\"name\": {jsonEscape name}, \"coldMs\": {milliseconds m.cold}, \"warmMinMs\": {warmMin}, \"warmMedianMs\": {warmMedian}, \"startKiB\": {m.startKiB}, \"peakKiB\": {m.peakKiB}}"

def countLines (source : ByteArray) : Nat :=
  source.foldl (fun count b => if b == 10 then count + 1 else count) 0

private def renderBenchJson (machineDesc toolchain path : String) (bytes lineCount repetitions : Nat)
    (extraFields : List String) (phaseJsons : Array String) (maxPeakKiB : Nat) : String :=
  let extras := if extraFields.isEmpty then "" else ", " ++ ", ".intercalate extraFields
  s!"\{\"machine\": {jsonEscape machineDesc}, \"toolchain\": {jsonEscape toolchain}, \"file\": {jsonEscape path}, \"bytes\": {bytes}, \"lines\": {lineCount}, \"repetitions\": {repetitions}{extras}, \"phases\": [{", ".intercalate phaseJsons.toList}], \"processPeakKiB\": {maxPeakKiB}, \"processPeakMiB\": {mebibytes maxPeakKiB}}"

def run (path : String) (phase : Phase) (repetitions : Nat) (json : Bool := false) : IO UInt32 := do
  let machineDesc ← machine
  let toolchain := s!"Lean {Lean.versionString}"
  let mut maxPeakKiB ← statusField "VmHWM"
  let mut phaseJsons : Array String := #[]
  let (source, readMeasure) ← measure repetitions (fun _ => IO.FS.readBinFile path)
    (fun _ => pure ())
  maxPeakKiB := max maxPeakKiB readMeasure.peakKiB
  phaseJsons := phaseJsons.push (measureJson "read" readMeasure)
  let lineCount := countLines source
  unless json do
    IO.println s!"machine: {machineDesc}"
    IO.println s!"toolchain: {toolchain}"
    IO.println s!"file: {path}, {source.size} bytes, {lineCount} lines"
    IO.println s!"runs: one cold run, then {repetitions} warm runs of each phase"
    IO.println (report "read" readMeasure)
  -- the file name differs between runs so that no run reuses another's result
  let (lexed, lexMeasure) ← measure repetitions (fun i => pure (lex s!"{path}#{i}" source))
    (fun result => match result with
      | .ok value => if value.tokens.size == 0 then IO.eprintln "no tokens" else pure ()
      | .error _ => pure ())
  maxPeakKiB := max maxPeakKiB lexMeasure.peakKiB
  phaseJsons := phaseJsons.push (measureJson "lex" lexMeasure)
  match lexed with
  | .error error =>
    IO.eprintln s!"{path}: {error.render}"
    return 1
  | .ok tokens =>
    unless json do
      IO.println s!"tokens: {tokens.tokens.size}, comments: {tokens.comments.size}"
      IO.println (report "lex" lexMeasure)
    if phase == .lex then
      if json then
        IO.println <| renderBenchJson machineDesc toolchain path source.size lineCount repetitions
          [s!"\"tokens\": {tokens.tokens.size}", s!"\"comments\": {tokens.comments.size}"]
          phaseJsons maxPeakKiB
      else
        IO.println s!"process peak resident {mebibytes maxPeakKiB} MiB"
      return 0
    let (parsed, parseMeasure) ← measure repetitions (fun i => pure (parseLexed s!"{path}#{i}" tokens))
      (fun result => match result with
        | .ok value => if value.tree.items.size == 0 then IO.eprintln "no items" else pure ()
        | .error _ => pure ())
    maxPeakKiB := max maxPeakKiB parseMeasure.peakKiB
    phaseJsons := phaseJsons.push (measureJson "parse" parseMeasure)
    match parsed with
    | .error error =>
      IO.eprintln s!"{path}: {error.render}"
      return 1
    | .ok tree =>
      unless json do
        IO.println s!"items: {tree.tree.items.size}"
        IO.println (report "parse" parseMeasure)
      if phase == .parse then
        if json then
          IO.println <| renderBenchJson machineDesc toolchain path source.size lineCount repetitions
            [s!"\"tokens\": {tokens.tokens.size}", s!"\"comments\": {tokens.comments.size}",
             s!"\"items\": {tree.tree.items.size}"]
            phaseJsons maxPeakKiB
        else
          IO.println s!"process peak resident {mebibytes maxPeakKiB} MiB"
        return 0
      -- the input depends on the run, so that no run reuses another's result
      let (text, formatMeasure) ← measure repetitions
        (fun i => pure (formatSourceFile (if i == 999999999 then default else tree)))
        (fun text => if text.isEmpty then IO.eprintln "empty" else pure ())
      maxPeakKiB := max maxPeakKiB formatMeasure.peakKiB
      phaseJsons := phaseJsons.push (measureJson "format" formatMeasure)
      if json then
        IO.println <| renderBenchJson machineDesc toolchain path source.size lineCount repetitions
          [s!"\"tokens\": {tokens.tokens.size}", s!"\"comments\": {tokens.comments.size}",
           s!"\"items\": {tree.tree.items.size}", s!"\"canonicalBytes\": {text.utf8ByteSize}"]
          phaseJsons maxPeakKiB
      else
        IO.println s!"canonical text: {text.utf8ByteSize} bytes"
        IO.println (report "format" formatMeasure)
        IO.println s!"process peak resident {mebibytes maxPeakKiB} MiB"
      return 0

end Zkc.Tools.Frontend.Bench
