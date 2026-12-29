module

public meta import QuodSchemesTests.Support.ReleaseCases

/-!
# How long Lean takes for a verdict

`main` prints the table of `just measure-lean`: the time of the verdict that an instance has in Lean
(`Quod.Datum.Instance.verdict`), which `just path` compares with that of the native tool. As there,
the code of the project is interpreted. What it rests on, as the arithmetic of naturals, is compiled
in Lean itself.

The instances are those of the two schemes of `sum_check.quod`, whose claim grows as two to the
number of variables. The claims are true and are made here, and the native tool makes the proofs.
-/

namespace QuodSchemesTests.Support.TimeVerdicts

open Quod.Datum
open QuodLibraryTests.Primes (large)
open QuodSchemes.SumCheck (Table.scheme Tree.scheme)
open QuodSchemesTests.Support.ReleaseCases
open QuodSchemesTests.Support.SumCheckCases (tested written)

public meta section

/-- The numbers of variables. -/
def sizes : List Nat := [10, 12, 14]

/-- So many elements that are not alike, each a number times the one after it. -/
def elements (count : Nat) : List Nat :=
  (·.1) <| (List.range count).foldl (init := ([], large - 1)) fun (found, last) _ =>
    (last :: found, last * (2 ^ 200 + 7) % large)

/-- A table with two columns and `2 ^ n` rows, one row after the other, and the sum of the products
of its rows. -/
def summed (n : Nat) : List Nat :=
  let (left, right) := (elements (2 ^ (n + 1))).splitAt (2 ^ n)
  (left.zip right).flatMap (fun (x, y) => [x, y]) ++ [(left.zipWith (· * ·) right).sum % large]

/-- Values, as many as `2 ^ n`, and their product. -/
def multiplied (n : Nat) : List Nat :=
  let inputs := elements (2 ^ n)
  inputs ++ [inputs.foldl (· * · % large) 1]

/-- A scheme that is timed, with its static naturals at a number of variables and the elements of a
true claim there. -/
structure Timed where
  name : String
  text : Scheme
  naturals : Nat → List Nat
  claim : Nat → List Nat

def timed : List Timed :=
  [⟨"Table", Table.scheme, ([2, ·]), summed⟩, ⟨"Tree", Tree.scheme, ([·]), multiplied⟩]

-- At one variable the prover in Lean gives an accepted proof of each claim, and with another result
-- the claim is refused.
#guard [("Table", Table.scheme, [2, 1], [3], summed 1), ("Tree", Tree.scheme, [1], [1, 1],
    multiplied 1)].all fun (name, text, naturals, messages, claim) =>
  (tested name text naturals messages claim.dropLast (claim.getLastD 0)).isOk

/-- The proof that the native tool gives of a claim whose witness has no bytes. -/
def proofOf (tool : String) (released : Released) (claim : List UInt8) : IO (List UInt8) :=
  IO.FS.withTempDir fun folder => do
    let file := fun (name : String) => (folder / name).toString
    ReaderCases.writeLines (folder / "items.txt") (← IO.ofExcept (items [released]))
    IO.FS.writeBinFile (file "claim") ⟨claim.toArray⟩
    IO.FS.writeBinFile (file "witness") .empty
    let words := #["prove", "--release", folder.toString, "--instance",
      digestText released.whole.digest, "--prover", digestText released.prover.number, "--claim",
      file "claim", "--witness", file "witness", "--proof", file "proof", "--limit",
      toString (2 ^ 20 + 2 * claim.length)]
    let ended ← IO.Process.output { cmd := tool, args := words }
    unless ended.exitCode == 0 do throw (.userError s!"no proof is made: {ended.stderr}")
    return (← IO.FS.readBinFile (file "proof")).data.toList

/-- The row of a scheme at a number of variables. An error where the proof is refused. -/
def Timed.row (one : Timed) (tool : String) (n : Nat) : IO String := do
  let naturals := one.naturals n
  let released ← IO.ofExcept (Released.of one.name one.text naturals)
  let claim := written (one.claim n)
  let proof ← proofOf tool released claim
  let start ← IO.monoMsNow
  let verdict ← IO.lazyPure fun _ => released.verdict claim proof
  let tenths := ((← IO.monoMsNow) - start + 50) / 100
  unless verdict == some true do throw (.userError s!"{one.name} {naturals}: no accepted proof")
  return s!"| {" ".intercalate (one.name :: naturals.map toString)} | {claim.length} | " ++
    s!"{proof.length} | {tenths / 10}.{tenths % 10} |"

/-- Print the table. The word is the native tool. -/
def main (words : List String) : IO UInt32 := do
  let [tool] := words | throw (.userError "the native tool is needed, and nothing else")
  IO.println "| Instance | Bytes of the claim | Of the proof | Seconds for a verdict in Lean |"
  IO.println "|---|---|---|---|"
  for one in timed do
    for n in sizes do
      IO.println (← one.row tool n)
      (← IO.getStdout).flush
  return 0

end

end QuodSchemesTests.Support.TimeVerdicts
