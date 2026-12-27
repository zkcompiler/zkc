module

public meta import QuodLibrary.Catalogue
public meta import QuodSchemesTests.OpenedEntry.Programs
public meta import QuodSchemesTests.OpenedEntry.Speakers
public meta import QuodSchemesTests.RepeatedRound.Programs
public meta import QuodSchemesTests.Support.RunCases

/-!
# The runs of two schemes over a line as cases of the native interpreter

The prover and the verifier of the repeated round and of the opened entry, each deployed with
SHA-256 as its hash. A prover is run on a claim and a witness, and the verifier on the proof that
it gives and on damaged copies of it: each byte turned, the last one left out, a byte added, and
the proof at another claim and another input of the run. The slots and digests of the opened entry
have 32 bytes: each byte of its first proof is turned, and one byte in nine of its other proofs.

The runs of a scheme are to show that its verifier accepts a proof and that it refuses one after
each kind of damage. Whether they do rests on the coins, and so on every byte that is hashed.
`schemeLines` is an error where no run shows one of these.
-/

namespace QuodSchemesTests.Support.RunSchemes

open Demonstrandum Quod.Datum
open QuodSchemesTests.Support.RunCases

public meta section

/-- The run of a prover, and the runs of a verifier on the proof that it gives, if it gives one. -/
structure Tried where
  /-- The lines of the prover's run. -/
  proved : List String
  /-- The lines of the verifier's runs. -/
  verified : List String := []
  /-- Of each run of the verifier, what was done to the proof, and whether it was accepted. -/
  ends : List (String × Bool) := []

/-- What is done to a proof before the verifier is run on it, beside nothing. -/
def damages : List String := [".cut", ".longer", ".input", ".claim", ".turned"]

/-- What the runs of a verifier do not show of it: that it accepts a proof as it is given, or that
it refuses one after some damage. -/
def unshown (ends : List (String × Bool)) : List String :=
  (if ends.contains ("", true) then [] else ["a proof that is accepted"]) ++
    (damages.filter fun damage => !ends.contains (damage, false)).map
      (s!"a proof that is refused after {·}")

#guard unshown (("", true) :: damages.map (·, false)) == []
#guard unshown (("", false) :: damages.map (·, false)) == ["a proof that is accepted"]
#guard damages.all fun damage =>
  unshown (("", true) :: damages.map fun other => (other, other == damage)) ==
    [s!"a proof that is refused after {damage}"]

/-- A prover's run and the verifier's runs on the proof that it gives, if it gives one. The
arguments are the input of the run, the claim and the witness. The proof is also tried at another
input of the run and at the other claims given. Of a long proof one byte in so many is turned as is
given. -/
def proveAndVerify {v : Vocabulary} (I : Interpretation v) (deployment : Deployed)
    (prover verifier : Program) (name : String) (naturals : List Nat) (tag : List UInt8)
    (claim witness : Val I.carrier) (others : List (Val I.carrier)) (each : Nat := 1) :
    Except String Tried := do
  let bytes := fun raw : List UInt8 => (Val.bytes ⟨raw.toArray⟩ : Val I.carrier)
  let (given, proved) ←
    runLines I deployment prover s!"{name}.prove" naturals [bytes tag, claim, witness]
  let some (.bytes proof) := given | return { proved }
  let proof := proof.data.toList
  let verify := fun (damage place : String) (tag : List UInt8) (claim : Val I.carrier)
      (proof : List UInt8) => do
    let (result, lines) ← runLines I deployment verifier s!"{name}.verify{damage}{place}" naturals
      [bytes tag, claim, bytes proof]
    return (lines, damage, result.isSome)
  let stated := others.zipIdx.map fun (other, place) =>
    verify ".claim" s!"-{place}" tag other proof
  let turned := ((List.range proof.length).filter (· % each == 0)).map fun place =>
    verify ".turned" s!"-{place}" tag claim (proof.modify place (· ^^^ 1))
  let runs ← ([verify "" "" tag claim proof, verify ".cut" "" tag claim proof.dropLast,
    verify ".longer" "" tag claim (proof ++ [0]), verify ".input" "" (0 :: tag) claim proof] ++
    stated ++ turned).mapM id
  return { proved, verified := runs.flatMap (·.1), ends := runs.map (·.2) }

/-- The cases of a scheme: its deployment, and the prover and the verifier with their runs. An error
where the runs do not show all that they are for. -/
def schemeLines (name : String) (deployment : Deployed) (prover verifier : Program)
    (runs : List (Except String Tried)) : Except String (List String) := do
  let runs ← runs.mapM id
  if let some what := (unshown (runs.flatMap (·.ends))).head? then
    throw s!"{name}: no run shows {what}"
  return deploymentLines name deployment ++ programLines prover ++ runs.flatMap (·.proved) ++
    programLines verifier ++ runs.flatMap (·.verified)

/-! ## The repeated round -/

namespace RepeatedRound

open QuodSchemes.RepeatedRound QuodSchemesTests.RepeatedRound

/-- The counts of rounds, the top values of a challenge, and the values that the prover is
given. The last count is a proof of some length. -/
def parameters : List (Nat × Nat × Nat) :=
  [(0, 3, 1), (1, 3, 2), (2, 1, 1), (5, 3, 0), (24, 255, 200)]

def lines : Except String (List String) := do
  let deployment ← closed QuodLibrary.catalogue.records 1 Rounds.choices
  let prover : Program := ⟨"repeated-round.prover", Programs.prover⟩
  let verifier : Program := ⟨"repeated-round.verifier", Programs.verifier⟩
  schemeLines "repeated-round" deployment prover verifier <|
    parameters.flatMap fun (count, top, said) => [true, false].map fun claim =>
      proveAndVerify library.interpretation deployment prover verifier
        s!"repeated-round.{count}-{top}-{claim}" [count, top] [1] (.bool claim) (.nat said)
        [.bool !claim]

end RepeatedRound

/-! ## The opened entry -/

namespace OpenedEntry

open QuodSchemes.OpenedEntry QuodSchemesTests.OpenedEntry
open QuodSchemesTests.OpenedEntry.Speakers (around speakerSwapped)

/-- The vectors that are committed. Each run is at an input of its own, so each has positions of
its own. The proof of the first is accepted at the other input of the run too, since a proof writes
no position and all entries of that vector are the same; the proof of the second is refused there.
The prover gives no proof of the last two, which have no entry zero. -/
def vectors : List (List Nat) :=
  [[0, 0, 0, 0], [5, 0, 0, 0], [5, 9, 4, 300], [1, 2 ^ 130, 3, 4]]

/-- The input of the run at a place of this list. Its first byte is one at which the second vector
is opened at an entry zero, and at another entry at the other input of the run. -/
def inputAt (place : Nat) : List UInt8 := [11, place.toUInt8]

/-- The runs of the scheme's programs, at the deployment that its text chooses. -/
def lines : Except String (List String) := do
  let deployment ← closed QuodLibrary.records 3 choices
  let prover : Program := ⟨"opened-entry.prover", Programs.prover⟩
  let verifier : Program := ⟨"opened-entry.verifier", Programs.verifier⟩
  let run := fun (prover : Program) (name : String) (tag : List UInt8) (vector : List Nat)
      (each : Nat) =>
    proveAndVerify library.interpretation deployment prover verifier name [] tag (.bool true)
      (.sequence (vector.map Val.nat).toArray) [.bool false] each
  let honest ← schemeLines "opened-entry" deployment prover verifier <|
    vectors.zipIdx.map fun (vector, place) =>
      run prover s!"opened-entry.{place}" (inputAt place) vector (if place == 0 then 1 else 9)
  let swapped : Program := ⟨"opened-entry.prover-swapped", around speakerSwapped⟩
  -- At the input and the vector of the second honest run. The verifier refuses this proof, where it
  -- accepts the honest one.
  let changed ← run swapped "opened-entry.swapped" (inputAt 1) [5, 0, 0, 0] 9
  unless changed.ends.contains ("", false) do
    throw "no run shows a proof of the swapped speaking group that is refused"
  -- No program is run at these, but the declarations of the units are compared, among them those of
  -- the two commitments of the library that the scheme does not use.
  let wider ← deployed QuodLibrary.records 11 []
    [{ lineUse with arguments := [48] },
      { treeUse.use with key := key% "codeword", arguments := [64] },
      { treeUse.use with key := key% "mask", unit := QuodLibrary.Flat.record.name },
      ⟨key% "vector", QuodLibrary.Clear.record.name, [], []⟩]
  -- The lines of the honest runs end with the verifier's, so its runs on this proof come first.
  return honest ++ changed.verified ++ programLines swapped ++ changed.proved ++
    deploymentLines "opened-entry-wider" wider

end OpenedEntry

/-- The cases of both schemes. -/
def lines : Except String (List String) := do
  return (← RepeatedRound.lines) ++ (← OpenedEntry.lines)

end

end QuodSchemesTests.Support.RunSchemes
