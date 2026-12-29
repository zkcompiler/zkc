module

public meta import Demonstrandum.Statement.Published.Verdict
public meta import DemonstrandumTests.Support.Published
public meta import Quod.Codec.Instance
public meta import QuodSchemesTests.Support.Path

/-!
# The commands from a text to a verdict and to an instance, with its theorems

`main` runs two commands, by its first word. Both take the file of a text, a scheme of it and its
static naturals, and say the digests of the instance and of its prover and, for each goal, the
theorem that publishes it. `QuodSchemesTests.Support.Path` says what the instance is and what is
proved of it.

* `just path` takes a claim and a witness too. `erat prove` makes a proof, and `erat verify` and the
  instance in Lean each say whether it is accepted. Lean is waited for up to a time (`inTime`).
* `just instance` writes what the native tool reads of the instance to a folder, and runs nothing.

Each ends with one of four results (`Result`). What a command says is written out before it ends,
and where that fails, so does the command.

What the native tool reads is the items of the instance (`Quod.Datum.Instance.items`) and what is
hashed for its prover. `just path` writes them with the claim and the witness to a new folder for
temporary files, which is removed when the command ends. The witness is removed before the proof is
verified.
-/

namespace QuodSchemesTests.Support.RunPath

open Quod.Datum Quod.Datum.Bytes Quod.Frontend
open DemonstrandumTests.Support (shownDigest)
open QuodSchemesTests.Support.Path

public meta section

/-- How a command ends. -/
inductive Result where
  /-- Every goal of the scheme has a theorem. Of `just path`: and the proof is accepted. -/
  | proved
  /-- No theorem publishes some goal at the static naturals, or the scheme has none. Of `just path`:
  and the proof is accepted. -/
  | incomplete (why : String)
  /-- There is nothing to run or to write: the reason is in the words, in the text, in a claim and a
  witness that are no values of their types or that the relation does not hold of, or in a folder
  that is there. -/
  | refused (why : String)
  /-- Anything else: a file is not read or not written, what is said is not written, the native tool
  gives no proof that it accepts of a claim and a witness that the relation holds of, its verdict on
  the proof is not that of the instance in Lean, or Lean is not done in time. -/
  | failed (why : String)

/-- The code of the exit. No two results share one, and none of them is 1, the code of a program of
Lean that ends with an error and of a build that fails. -/
def Result.code : Result → UInt8
  | .proved => 10
  | .incomplete _ => 11
  | .refused _ => 12
  | .failed _ => 13

/-- What is said of a scheme that is proved, with what its theorems do not say
(`Demonstrandum.Statement.Published`). -/
def provedSaid : String :=
"proved: every goal that the text states of the scheme is a theorem about this instance

Where the text states no goal of a property, soundness or completeness, the property is not claimed.
The theorems are about the instance, and none is about one claim. In them the hash of the line and
that of each commitment are random functions, each for itself: that the function which runs serves
as all of them is an assumption. A player is bounded by its queries, and nothing is said of time.
The digest stands for the instance as far as SHA-256 has no collision."

/-- When a goal is proved, as each command says it. -/
def goalsSaid : String :=
"A scheme is proved where the goals that its text states are, and a goal is proved where a theorem
of the library publishes it, which is that it states `GoalPublished` of it at these static naturals.
The premises of a theorem at every size are decided at the naturals that it is taken at, which are
these or count them from another start, and are said with its name. A theorem that says the goal in
other words is not looked for."

/-- How many seconds Lean is waited for where the caller does not say it. -/
def waited : Nat := 600

/-- How `just path` is called, and how a claim and a witness are written. -/
def usage : String :=
s!"just path FILE SCHEME NATURALS CLAIM WITNESS [SECONDS]

FILE      a text
SCHEME    a scheme of the text
NATURALS  its static naturals, as a text has them, with a comma between two, or - where it has none
CLAIM     an expression over the declarations of the text, of the type of the claim, or @FILE, a
          file with the canonical bytes of the claim
WITNESS   the same, of the type of the witness
SECONDS   how long Lean is waited for, {waited} where it is not given

A path that is not absolute starts at the root of the repository. An expression is one word of the
shell. A value is written so, by its type:

  nat, bool     3, true
  bytes         '\"\\x02a b\"': a space and a character of ASCII that is shown are themselves, but
                for `\"` and `\\`, and each other byte is `\\x` with two hexadecimal digits in
                small letters
  (t, u)        '(3, true)'
  [t; n]        '[1, 2]', with an item or more
  index<n>, and a type of a unit: no literal is such a value. Where no definition and no function in
                use gives it, it is written as its canonical bytes, an expression of the type
                `bytes`, and so is a value that holds one. A number below n is its digits to the
                base 128, the lowest first, each but the last with its high bit set: '\"\\x07\"'
                is 7, and '\"\\xc8\\x01\"' is 200. An element of the arithmetic is its
                number in the bytes of an element, the lowest first.

The words of a command can be read by others on the same computer, so a witness that is written in
one is to be no secret.

A scheme is run where the types of its claim, its witness and its transcript have no more than
{most} parts together at the static naturals, a sequence with one for each item. Lean is slow at
such a size. The command waits SECONDS until it has read the claim and the witness and asked whether
the relation holds of them, and as long again for its verdict. It fails where Lean is not done.

The line `accepted:` has the limit that the native tool was given. By itself it has one of 1 MiB, so
for a larger claim it is to be given one again.

The code of the exit is 0 where the scheme is proved, 1 where it is incomplete, 2 where nothing is
run, and 3 where the command failed. {goalsSaid}"

/-- How `just instance` is called. -/
def usageOfInstance : String :=
s!"just instance FILE SCHEME NATURALS FOLDER

FILE      a text
SCHEME    a scheme of the text
NATURALS  its static naturals, as a text has them, with a comma between two, or - where it has none
FOLDER    a folder that is not there, in one that is

It writes to the folder what the native tool reads of the instance, which `erat prove`,
`erat verify` and `erat show` take as `--release FOLDER`, with the digests of the instance and of
its prover that are said here. It runs nothing, so it takes no claim.

An instance is made where the type of its transcript has no more than {most} parts at the static
naturals, a sequence with one for each item. The claim and the witness can be larger.

The code of the exit is 0 where the scheme is proved, 1 where it is incomplete, 2 where nothing is
written, and 3 where the command failed. {goalsSaid}"

def characters (text : String) : List Nat := text.toList.map (·.toNat)

/-- The bytes of a file. Only a regular file is read, or a link to one: another may have no end, or
be a pipe that nothing writes to. -/
def bytesOf (file : System.FilePath) : IO ByteArray := do
  unless (← file.metadata).type == .file do throw (.userError s!"{file} is no regular file")
  IO.FS.readBinFile file

/-- Run the native tool on words. It is done with the code 0, and with the code 1 it rejects. Any
other end is a failure of this command. -/
def native (tool : String) (words : List String) : ExceptT Result IO Bool := do
  let ended ← (IO.Process.output { cmd := tool, args := words.toArray } : IO _)
  if ended.exitCode ≤ 1 then return ended.exitCode == 0
  let said := (ended.stdout ++ ended.stderr).trimAscii
  throw (.failed s!"`erat {words.headD ""}` ended with the code {ended.exitCode}: {said}")

/-- Write what the native tool reads of an instance and of its prover to a folder. -/
def writeItems (folder : System.FilePath) (placed : Placed) : ExceptT Result IO Unit := do
  let some own := placed.whole.items QuodLibrary.records
    | throw (.failed "the library does not have a unit of the instance")
  let items := (own ++ placed.prover.inputs).eraseDups
  IO.FS.writeFile (folder / "items.txt")
    (String.join (items.map fun item => hex ⟨item.toArray⟩ ++ "\n"))

/-- The limit that the native tool is given, for each string and each natural of a run: room for the
claim and the witness, each twice, and for 1,024 bytes a part of the largest transcript. It is above
the limit of 1 MiB that the tool has by itself. -/
def limit (made : Prepared) : Nat := 2 ^ 10 * most + 2 * (made.claim.size + made.witness.size)

/-- What a function gives, where it is done within some seconds. It runs in a thread of its own. One
that is not done in time runs on, and ends with this program (`main`). -/
def inTime {α : Type} (seconds : Nat) (value : Unit → α) : IO (Option α) := do
  let task := Task.spawn value .dedicated
  let last := (← IO.monoMsNow) + 1000 * seconds
  while !(← IO.hasFinished task) do
    if last ≤ (← IO.monoMsNow) then return none
    IO.sleep 10
  return some task.get

/-- Have the native tool make a proof, and ask it and the instance in Lean for their verdict on the
same bytes, Lean within some seconds. The files lie in a folder that is removed afterwards. -/
def verify (tool : String) (made : Prepared) (seconds : Nat) : ExceptT Result IO Unit := do
  IO.FS.withTempDir fun folder => do
    let file := fun (name : String) => (folder / name).toString
    writeItems folder made.placed
    IO.FS.writeBinFile (file "claim") made.claim
    IO.FS.writeBinFile (file "witness") made.witness
    let whole := shownDigest made.placed.whole.digest.val
    let prover := shownDigest made.placed.prover.number.val
    let words := ["--release", folder.toString, "--instance", whole, "--claim", file "claim",
      "--proof", file "proof", "--limit", toString (limit made)]
    unless ← native tool ("prove" :: words ++ ["--prover", prover, "--witness", file "witness"]) do
      throw (.failed "`erat prove` gives no proof that its verifier accepts")
    IO.FS.removeFile (file "witness")
    let accepted ← native tool ("verify" :: words)
    let proof ← (bytesOf (file "proof") : IO _)
    let some inLean ← (inTime seconds fun _ => made.placed.whole.verdict QuodLibrary.catalogue
        made.claim.data.toList proof.data.toList : IO _)
      | throw (.failed (s!"`erat verify` gives {shownVerdict (some accepted)}, and the instance " ++
          s!"in Lean gives no verdict within {seconds} seconds at these static naturals"))
    match oneVerdict accepted inLean with
    | .ok true => return
    | .ok false => throw (.failed "the proof of `erat prove` is rejected")
    | .error why => throw (.failed why)

/-- The naturals that a theorem is taken at, each under the name that it has there. -/
def argumentsSaid (arguments : List (String × Nat)) : String :=
  if arguments.isEmpty then ""
  else " at " ++ ", ".intercalate (arguments.map fun (name, value) => s!"{name} = {value}")

/-- What is said of a goal: the theorem that publishes it. Where none does, each theorem that is
near is named, with what keeps it from that. -/
def goalLine (placed : Placed) (goal : Goal Resolved) : Option Proved → String
  | some entry => s!"{shown goal.property}: {entry.name}{argumentsSaid entry.arguments}"
  | none => s!"{shown goal.property}: no theorem of the library publishes this goal" ++
    String.join ((placed.near goal).map fun
      | (name, .premise said arguments) =>
        s!"; {name} asks that {said}, which does not hold{argumentsSaid arguments}"
      | (name, .others what) =>
        s!"; {name} is about this instance with another " ++ " and another ".intercalate what)

/-- Say each goal of a scheme with its theorem, and give what the scheme is by that. -/
def sayGoals (placed : Placed) : IO Result := do
  let goals := placed.goals
  for (goal, found) in goals do IO.println (goalLine placed goal found)
  if allProved goals then return .proved
  let missing := (goals.filter (·.2.isNone)).map (·.1.property)
  return .incomplete (if goals.isEmpty then "the scheme states no goal"
    else s!"no theorem of the library publishes {listed missing} of this instance as the text " ++
      "states it")

/-- Say the digests of an instance and of its prover. -/
def sayDigests (placed : Placed) : IO Unit := do
  IO.println s!"instance {shownDigest placed.whole.digest.val}"
  IO.println s!"prover {shownDigest placed.prover.number.val}"

/-- The characters of the text in a file, and the static naturals of a word. -/
def textAt (file naturals : String) : ExceptT Result IO (List Nat × List Nat) := do
  let naturals ← match naturalsOf (characters naturals) with
    | .error why => throw (.refused s!"the static naturals: {why}")
    | .ok naturals => pure naturals
  let some text := String.fromUTF8? (← (bytesOf file : IO _))
    | throw (.refused "the text is not in UTF-8")
  return (characters text, naturals)

/-- What a word of the caller gives as a claim or a witness: the bytes of a file where it begins
with `@`, and else an expression. No expression begins so. -/
def handedBy (word : String) : IO Handed := do
  let some file := word.dropPrefix? '@' | return .written (characters word)
  return .held (← bytesOf file.toString)

/-- `just path`: run a scheme on a claim and a witness. -/
def runPath (words : List String) : ExceptT Result IO Result := do
  let tool :: file :: name :: naturals :: claim :: witness :: last := words
    | throw (.refused s!"the words are not those of the command\n\n{usage}")
  let some seconds := match last with
      | [] => some waited
      | [seconds] => seconds.toNat?
      | _ => none
    | throw (.refused s!"the words are not those of the command\n\n{usage}")
  let (text, naturals) ← textAt file naturals
  let (claim, witness) := (← handedBy claim, ← handedBy witness)
  let made ← match ← inTime seconds fun _ => prepare text name naturals claim witness with
    | none => throw (.failed (s!"Lean does not read the claim and the witness, and ask the " ++
        s!"relation of them, within {seconds} seconds at these static naturals"))
    | some (.error why) => throw (.refused why)
    | some (.ok made) => pure made
  sayDigests made.placed
  verify tool made seconds
  IO.println (s!"accepted: `erat verify --limit {limit made}` takes the proof of `erat prove`, " ++
    "and so does the instance in Lean")
  sayGoals made.placed

/-- `just instance`: write the folder of an instance. It has the two files of a release that the
native tool reads. No line stands in the one of the theorems, since a theorem that is found here is
one of a goal, and the lines there are of theorems that name a digest. -/
def writeInstance (words : List String) : ExceptT Result IO Result := do
  let [file, name, naturals, folder] := words
    | throw (.refused s!"the words are not those of the command\n\n{usageOfInstance}")
  let (text, naturals) ← textAt file naturals
  let placed ← match placeIn text name naturals with
    | .error why => throw (.refused why)
    | .ok (_, _, placed) => pure placed
  if ← System.FilePath.pathExists folder then throw (.refused s!"{folder} is there")
  IO.FS.createDir folder
  writeItems folder placed
  IO.FS.writeFile (System.FilePath.mk folder / "theorems.txt") ""
  sayDigests placed
  IO.println s!"written: {folder}, which `erat` takes as `--release {folder}`"
  sayGoals placed

/-- The command of the first word, on the others. -/
def run : List String → ExceptT Result IO Result
  | "path" :: words => runPath words
  | "instance" :: words => writeInstance words
  | _ => throw (.refused "the first word is that of a command, path or instance")

/-- Say the result: one that a proof was run for with what is said of the goals, and another with
the errors. What waits to be written is written here, so that an error of it is seen. -/
def Result.say (result : Result) : IO Unit := do
  match result with
  | .proved => IO.println provedSaid
  | .incomplete why => IO.println s!"incomplete: {why}"
  | .refused why => IO.eprintln s!"refused: {why}"
  | .failed why => IO.eprintln s!"failed: {why}"
  (← IO.getStdout).flush

/-- **Run a command**, and end with the code of its result. The words are the name of the command,
for `just path` the native tool, and those of the caller. A program that returns waits for each of
its threads, and one can be left that is not done in time. So this one is ended here. -/
def main (words : List String) : IO UInt32 := do
  let result ← try
      let result ← match ← (run words).run with
        | .ok result | .error result => pure result
      result.say
      pure result
    catch error =>
      IO.eprintln s!"failed: {error}"
      pure (.failed "")
  IO.Process.exit result.code

end

end QuodSchemesTests.Support.RunPath
