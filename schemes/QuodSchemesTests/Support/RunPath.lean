module

public meta import Demonstrandum.Statement.Published.Verdict
public meta import DemonstrandumTests.Support.Published
public meta import Quod.Codec.Instance
public meta import QuodSchemesTests.Support.Path

/-!
# The command from a text to a verdict and its theorems

`just path` runs `main` on the native tool, the file of a text, a scheme of it, its static naturals,
a claim and a witness. `QuodSchemesTests.Support.Path` says what is to run and what is proved of
it. Here `erat prove` makes a proof, and `erat verify` and the instance in Lean each say whether it
is accepted. The command ends with one of four results (`Result`). What it says is written out
before it ends, and where that fails, so does the command.

What the native tool reads is written to a new folder for temporary files, which is removed when the
command ends: the items of the instance (`Quod.Datum.Instance.items`) and what is hashed for its
prover, the claim and the witness. The witness is removed before the proof is verified.
-/

namespace QuodSchemesTests.Support.RunPath

open Quod.Datum Quod.Datum.Bytes Quod.Frontend
open DemonstrandumTests.Support (shownDigest)
open QuodSchemesTests.Support.Path

public meta section

/-- How the command ends. -/
inductive Result where
  /-- The proof is accepted, and every goal of the scheme has a theorem. -/
  | proved
  /-- The proof is accepted, and no theorem without a premise publishes some goal, or the scheme has
  none. -/
  | incomplete (why : String)
  /-- There is nothing to run: the reason is in the words, in the text, or in a claim and a witness
  that the relation does not hold of. -/
  | refused (why : String)
  /-- Anything else: a file is not read or not written, what is said is not written, the native tool
  gives no proof that it accepts of a claim and a witness that the relation holds of, or its verdict
  on the proof is not that of the instance in Lean. -/
  | failed (why : String)

/-- The code of the exit. No two results share one, and none of them is 1, the code of a program of
Lean that ends with an error and of a build that fails. -/
def Result.code : Result → UInt32
  | .proved => 10
  | .incomplete _ => 11
  | .refused _ => 12
  | .failed _ => 13

/-- What is said of a scheme that is proved, with what its theorems do not say
(`Demonstrandum.Statement.Published`). -/
def provedSaid : String :=
"proved: every goal that the text states of the scheme is a theorem about this instance

Where the text states no goal of a property, soundness or completeness, the property is not claimed.
The theorems are about the instance, and none is about this claim. In them the hash of the line and
that of each commitment are random functions, each for itself: that the function which runs serves
as all of them is an assumption. A player is bounded by its queries, and nothing is said of time.
The digest stands for the instance as far as SHA-256 has no collision."

/-- How the command is called, and how a claim and a witness are written. -/
def usage : String :=
s!"just path FILE SCHEME NATURALS CLAIM WITNESS

FILE      a text
SCHEME    a scheme of the text
NATURALS  its static naturals, as a text has them, with a comma between two, or - where it has none
CLAIM     an expression over the declarations of the text, of the type of the claim
WITNESS   the same, of the type of the witness

An expression is one word of the shell. A value is written so, by its type:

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

The words of a command can be read by others on the same computer, so the witness is to be no
secret.

A scheme is run where the types of its claim, its witness and its transcript have no more than
{most} parts together at the static naturals, a sequence with one for each item. How long a run
takes is not bounded, and grows with the rounds.

The code of the exit is 0 where the scheme is proved, 1 where it is incomplete, 2 where nothing is
run, and 3 where the command failed. A scheme is proved where the goals that its text states are,
and a goal is proved where a theorem of the library publishes it, which is that it states
`GoalPublished` of it, under no premise. A theorem at every count of rounds has a premise, and is
not looked for, nor is one that says the goal in other words."

def characters (text : String) : List Nat := text.toList.map (·.toNat)

/-- Run the native tool on words. It is done with the code 0, and with the code 1 it rejects. Any
other end is a failure of this command. -/
def native (tool : String) (words : List String) : ExceptT Result IO Bool := do
  let ended ← (IO.Process.output { cmd := tool, args := words.toArray } : IO _)
  if ended.exitCode ≤ 1 then return ended.exitCode == 0
  let said := (ended.stdout ++ ended.stderr).trimAscii
  throw (.failed s!"`erat {words.headD ""}` ended with the code {ended.exitCode}: {said}")

/-- Have the native tool make a proof, and ask it and the instance in Lean for their verdict on the
same bytes. The files lie in a folder that is removed afterwards. -/
def verify (tool : String) (made : Prepared) : ExceptT Result IO Unit := do
  IO.FS.withTempDir fun folder => do
    let file := fun (name : String) => (folder / name).toString
    let some own := made.placed.whole.items QuodLibrary.records
      | throw (.failed "the library does not have a unit of the instance")
    let items := (own ++ made.placed.prover.inputs).eraseDups
    IO.FS.writeFile (file "items.txt")
      (String.join (items.map fun item => hex ⟨item.toArray⟩ ++ "\n"))
    IO.FS.writeBinFile (file "claim") ⟨made.claim.toArray⟩
    IO.FS.writeBinFile (file "witness") ⟨made.witness.toArray⟩
    let whole := shownDigest made.placed.whole.digest.val
    let prover := shownDigest made.placed.prover.number.val
    let words := ["--release", folder.toString, "--instance", whole, "--claim", file "claim",
      "--proof", file "proof"]
    unless ← native tool ("prove" :: words ++ ["--prover", prover, "--witness", file "witness"]) do
      throw (.failed "`erat prove` gives no proof that its verifier accepts")
    IO.FS.removeFile (file "witness")
    let accepted ← native tool ("verify" :: words)
    let proof ← (IO.FS.readBinFile (file "proof") : IO _)
    match oneVerdict accepted
        (made.placed.whole.verdict QuodLibrary.catalogue made.claim proof.data.toList) with
    | .ok true => return
    | .ok false => throw (.failed "the proof of `erat prove` is rejected")
    | .error why => throw (.failed why)

/-- What is said of a goal: the theorem that publishes it. Where none does, each theorem of the same
property of the same instance is named, with what is another in it. -/
def goalLine (placed : Placed) (goal : Goal Resolved) : Option Proved → String
  | some entry => s!"{shown goal.property}: {entry.name}"
  | none => s!"{shown goal.property}: no theorem without a premise publishes this goal" ++
    String.join ((placed.near goal).map fun (entry, others) =>
      s!"; {entry.name} is about this instance with another " ++ " and another ".intercalate others)

/-- Run the command on its words. -/
def run (words : List String) : ExceptT Result IO Result := do
  let [tool, file, name, naturals, claim, witness] := words
    | throw (.refused s!"the words are not those of the command\n\n{usage}")
  let naturals ← match naturalsOf (characters naturals) with
    | .error why => throw (.refused s!"the static naturals: {why}")
    | .ok naturals => pure naturals
  let some text := String.fromUTF8? (← (IO.FS.readBinFile file : IO _))
    | throw (.refused "the text is not in UTF-8")
  let made ← match prepare (characters text) name naturals (characters claim)
      (characters witness) with
    | .error why => throw (.refused why)
    | .ok made => pure made
  IO.println s!"instance {shownDigest made.placed.whole.digest.val}"
  IO.println s!"prover {shownDigest made.placed.prover.number.val}"
  verify tool made
  IO.println ("accepted: `erat verify` takes the proof of `erat prove`, " ++
    "and so does the instance in Lean")
  let goals := made.placed.goals
  for (goal, found) in goals do IO.println (goalLine made.placed goal found)
  if made.placed.proved then return .proved
  let missing := (goals.filter (·.2.isNone)).map (·.1.property)
  return .incomplete (if goals.isEmpty then "the scheme states no goal"
    else s!"no theorem without a premise publishes {listed missing} of this instance as the " ++
      "text states it")

/-- Say the result: one that a proof was run for with what is said of the goals, and another with
the errors. What waits to be written is written here, so that an error of it is seen. -/
def Result.say (result : Result) : IO Unit := do
  match result with
  | .proved => IO.println provedSaid
  | .incomplete why => IO.println s!"incomplete: {why}"
  | .refused why => IO.eprintln s!"refused: {why}"
  | .failed why => IO.eprintln s!"failed: {why}"
  (← IO.getStdout).flush

/-- **Run the command**, and end with the code of its result. The words are the native tool and
those of the caller. -/
def main (words : List String) : IO UInt32 := do
  try
    let result ← match ← (run words).run with
      | .ok result | .error result => pure result
    result.say
    return result.code
  catch error =>
    IO.eprintln s!"failed: {error}"
    return (Result.failed "").code

end

end QuodSchemesTests.Support.RunPath
