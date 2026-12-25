module

public meta import QuodSchemes.OpenedEntry.Generated
public meta import QuodSchemes.RepeatedRound.Installation
public meta import QuodSchemesTests.OpenedEntry.Catalogue
public meta import QuodSchemesTests.OpenedEntry.Speakers
public meta import QuodSchemesTests.Support.RunCases

/-!
# The runs of two schemes over a line as cases of the native interpreter

The prover and the verifier of the repeated round and of the opened entry, each deployed with
SHA-256 as its hash. A prover is run on a claim and a witness, and the verifier on the proof that
it gives and on damaged copies of it: each byte turned, the last one left out, a byte added, and
the proof at another claim and another input of the run.
-/

namespace QuodSchemesTests.Support.RunSchemes

open Demonstrandum Quod.Datum
open QuodSchemesTests.Support.RunCases

public meta section

/-- A prover's run and the verifier's runs on the proof that it gives, if it gives one: the lines
of the first, and of the second. The arguments are the input of the run, the claim and the
witness. The proof is also tried at another input of the run and at the other claims given. Of a
long proof one byte in so many is turned as is given. -/
def proveAndVerify {v : Vocabulary} (I : Interpretation v) (deployment : Deployed)
    (prover verifier : Program) (name : String) (naturals : List Nat) (tag : List UInt8)
    (claim witness : Val I.carrier) (others : List (Val I.carrier)) (each : Nat := 1) :
    Except String (List String × List String) := do
  let bytes := fun raw : List UInt8 => (Val.bytes ⟨raw.toArray⟩ : Val I.carrier)
  let (given, proved) ←
    runLines I deployment prover s!"{name}.prove" naturals [bytes tag, claim, witness]
  let some (.bytes proof) := given | return (proved, [])
  let proof := proof.data.toList
  let verify := fun (what : String) (tag : List UInt8) (claim : Val I.carrier)
      (proof : List UInt8) => do
    return (← runLines I deployment verifier s!"{name}.verify{what}" naturals
      [bytes tag, claim, bytes proof]).2
  let turned ← ((List.range proof.length).filter (· % each == 0)).mapM fun place =>
    verify s!".turned-{place}" tag claim (proof.modify place (· ^^^ 1))
  let stated ← others.zipIdx.mapM fun (other, place) =>
    verify s!".claim-{place}" tag other proof
  return (proved, (← verify "" tag claim proof) ++ (← verify ".cut" tag claim proof.dropLast) ++
    (← verify ".longer" tag claim (proof ++ [0])) ++
    (← verify ".input" (0 :: tag) claim proof) ++ stated.flatten ++ turned.flatten)

/-- The cases of a scheme: its deployment, and the prover and the verifier with their runs. -/
def schemeLines (name : String) (deployment : Deployed) (prover verifier : Program)
    (runs : List (Except String (List String × List String))) : Except String (List String) := do
  let runs ← runs.mapM id
  return deploymentLines name deployment ++ programLines prover ++ runs.flatMap (·.1) ++
    programLines verifier ++ runs.flatMap (·.2)

/-! ## The repeated round -/

namespace RepeatedRound

open QuodSchemes.RepeatedRound

/-- The counts of rounds, the top values of a challenge, and the values that the prover is
given. The last count is a proof of some length. -/
def parameters : List (Nat × Nat × Nat) :=
  [(0, 3, 1), (1, 3, 2), (2, 1, 1), (5, 3, 0), (24, 255, 200)]

def lines : Except String (List String) := do
  let deployment ← closed QuodLibrary.catalogue.records 1 choices
  let prover : Program := ⟨"repeated-round.prover", proverCode⟩
  let verifier : Program := ⟨"repeated-round.verifier", verifierCode⟩
  schemeLines "repeated-round" deployment prover verifier <|
    parameters.flatMap fun (count, top, said) => [true, false].map fun claim =>
      proveAndVerify library.interpretation deployment prover verifier
        s!"repeated-round.{count}-{top}-{claim}" [count, top] [1] (.bool claim) (.nat said)
        [.bool !claim]

end RepeatedRound

/-! ## The opened entry -/

namespace OpenedEntry

open QuodSchemes.OpenedEntry QuodSchemes.OpenedEntry.Generated
open QuodSchemesTests.OpenedEntry.Catalogue (catalogue)
open QuodSchemesTests.OpenedEntry.Speakers (around speakerSwapped)

/-- The use of the line that the runs have: that of the scheme (`choices`), of the library's
transport. The line of the scheme is a unit of another name that declares the same. -/
def line : UnitUse := { lineUse with unit := QuodLibrary.Transport.record.name }

/-- The vectors that are committed. Each run is at an input of its own, so each has positions of
its own. The proof of the first is accepted at the other input of the run too, since a proof writes
no position and all entries of that vector are the same; the proof of the second is refused there.
The prover gives no proof of the last two, which have no entry zero. -/
def vectors : List (List Nat) :=
  [[0, 0, 0, 0], [5, 0, 0, 0], [5, 9, 4, 300], [1, 2 ^ 70, 3, 4]]

/-- The runs of the scheme's programs. They are not runs of the instance: the native side has a row
neither for the line of the scheme nor for the unit of the kind, which computes nothing and is left
out. The tree is that of the scheme. -/
def lines : Except String (List String) := do
  let deployment ← deployed catalogue.records 3 [line, treeUse]
  let prover : Program := ⟨"opened-entry.prover", proverCode⟩
  let verifier : Program := ⟨"opened-entry.verifier", verifierCode⟩
  let run := fun (prover : Program) (name : String) (tag : List UInt8) (vector : List Nat) =>
    proveAndVerify library.interpretation deployment prover verifier name [] tag (.bool true)
      (.sequence (vector.map Val.nat).toArray) [.bool false]
  let honest ← schemeLines "opened-entry" deployment prover verifier <|
    vectors.zipIdx.map fun (vector, place) =>
      run prover s!"opened-entry.{place}" [7, place.toUInt8] vector
  let swapped : Program := ⟨"opened-entry.prover-swapped", around speakerSwapped⟩
  -- At the input and the vector of the second honest run. The verifier refuses this proof, where it
  -- accepts the honest one.
  let (proved, verified) ← run swapped "opened-entry.swapped" [7, 1] [5, 0, 0, 0]
  if verified.isEmpty then throw "the prover around the swapped speaking group gives no proof"
  -- No program is run at these, but the declarations of the units are compared.
  let wider ← deployed catalogue.records 11
    [{ line with arguments := [3] }, { treeUse with key := key% "codeword", arguments := [2] }]
  -- The lines of the honest runs end with the verifier's, so its runs on this proof come first.
  return honest ++ verified ++ programLines swapped ++ proved ++
    deploymentLines "opened-entry-wider" wider

end OpenedEntry

/-- The cases of both schemes. -/
def lines : Except String (List String) := do
  return (← RepeatedRound.lines) ++ (← OpenedEntry.lines)

end

end QuodSchemesTests.Support.RunSchemes
