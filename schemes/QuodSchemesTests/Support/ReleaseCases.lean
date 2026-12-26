module

public meta import Quod.Codec.Instance
public meta import QuodLibrary.Catalogue.Datum
public meta import QuodSchemesTests.Support.ReaderCases
public meta import QuodSchemesTests.Support.RunFields

/-!
# A release, its instances and deployments as cases of the native command

`write` writes what the command `erat` is tried on, as lines of text in the folder that is given:

* `units.txt`: the units of the library, each with its version, its part, the number of functions
  that it leaves open and the digest of its meaning, as its record has them;
* `names.txt`: the names of the functions of a hash that are known
  (`Demonstrandum.HashRule.functions`);
* `deployments.txt`: records of deployments, each with its stored bytes, whether it is closed at the
  records of the library, and its words. One is closed beside a unit of these cases (`overLine`);
* `release/items.txt` and `release/theorems.txt`: a release of the repeated round at two choices of
  its naturals, and of equal ratio over the line at the integers modulo `2 ^ 255 - 19`, the instance
  that is published of it (`QuodSchemes.EqualRatioLine.Published.digest_p25519`). The items are the
  sequences of bytes that are hashed for the digests of the three instances and of their provers,
  each once. The command shows the names of theorems and looks for none of them, so the two at each
  instance are names that no theorem has;
* `instances.txt`: claims at the instances of the release, each with the digest of the instance, the
  tag of a run, the digest of the prover, a witness, whether the prover samples, the proof that it
  gives in Lean, and whether the verifier accepts it there. The proof of a prover that samples rests
  on what is sampled, which is chosen here, so another run gives another proof.
-/

namespace QuodSchemesTests.Support.ReleaseCases

open Demonstrandum Quod.Datum
open QuodSchemes.EqualRatioLine (fieldUse)
open QuodSchemes.RepeatedRound (Rounds.choices lineUse purpose)
open QuodSchemesTests.Support.RunCases

public meta section

/-! ## Units and deployments -/

def digestText (digest : DigestNumber) : String := "0x" ++ hex digest.write

def partText : UnitPart → String
  | .transport => "transport"
  | .commitment => "commitment"
  | .protocol => "protocol"

/-- The line of a unit. -/
def unitLine (record : UnitRecord) : String :=
  s!"unit {keyName record.name.key} {record.name.version} {partText record.part} " ++
    s!"{record.opens.length} {digestText record.meaning}"

/-- The choices of the repeated round with another use of the transport. -/
def over (line : UnitUse) : DeploymentChoices :=
  { Rounds.choices with carrier := .line purpose line }

/-- The use of a unit that the library has no record of. -/
def other (name : Key) : UnitUse := { lineUse with key := name, unit := ⟨key% "tree", 1⟩ }

/-- The choices of the repeated round with a use of the arithmetic beside, at a modulus and the
bytes of an element. -/
def overField (modulus bytes : Nat) : DeploymentChoices :=
  { Rounds.choices with uses := [fieldUse modulus bytes] }

/-- Choices that are closed at the records of the library, each at a capacity: a line at three
purposes and two capacities, one whose hash has a name that is known nowhere, one beside the
arithmetic modulo a prime, modulo a number that is none and modulo the most that the bytes hold,
and the two carriers that are no line. -/
def closing : List (String × DeploymentChoices × Nat) := [
  ("whole", Rounds.choices, 1),
  ("wider", Rounds.choices, 300),
  ("wide-slots", over { lineUse with arguments := [16] }, 2),
  ("elsewhere", { Rounds.choices with carrier := .line [3] lineUse }, 1),
  ("nowhere", { Rounds.choices with carrier := .line [] lineUse }, 1),
  ("long-purpose", { Rounds.choices with carrier := .line (List.replicate 200 7) lineUse }, 1),
  ("other-key", over { lineUse with key := key% "seed" }, 1),
  ("other-hash", over { lineUse with implementations := [.named key% "sha3"] }, 1),
  ("field", overField (2 ^ 31 - 1) 4, 1),
  ("no-prime", overField 6 1, 1),
  ("full-bytes", overField 256 1, 1),
  ("transcript", { Rounds.choices with carrier := .transcript }, 1),
  ("channel", { Rounds.choices with carrier := .channel }, 1)]

/-- The record of a unit that declares nothing and is written over what the transport declares at
slots of one byte. A unit of the library is written over its own declarations, so its pin is the
same whichever of the two is hashed first. -/
def overLine : UnitRecord where
  name := ⟨key% "over-line", 1⟩
  part := .protocol
  opens := []
  settings := []
  classes := []
  declares := fun use _ capacity =>
    some ⟨⟨use, 1⟩, QuodLibrary.Transport.vocabulary 1 capacity, ⟨[], [], [], []⟩⟩
  meaning := 0

/-- The records with the pins of a closed deployment, or others, that are not closed. -/
def changed (whole : ClosedDeployment) : List (String × ClosedDeployment) :=
  let with' := fun (choices : DeploymentChoices) (uses : Nat) =>
    ({ whole with choices, pins := (List.replicate uses whole.pins).flatten } : ClosedDeployment)
  let pins := fun (change : Pin → List Pin) => { whole with pins := whole.pins.flatMap change }
  let fields := fun (uses : List UnitUse) => { whole with
    choices := { Rounds.choices with uses }
    pins := whole.pins ++ uses.map fun _ => ⟨QuodLibrary.Arithmetic.declarations.digest,
      QuodLibrary.Arithmetic.record.meaning⟩ }
  [("no-pin", pins fun _ => []),
    ("two-pins", pins fun pin => [pin, pin]),
    ("declarations", pins fun pin => [{ pin with declarations := pin.declarations + 1 }]),
    ("meaning", pins fun pin => [{ pin with meaning := pin.meaning + 1 }]),
    ("pin-exchanged", pins fun pin => [⟨pin.meaning, pin.declarations⟩]),
    ("capacity", { whole with capacity := whole.capacity + 1 }),
    ("other-format", with' { Rounds.choices with format := 1 } 1),
    ("empty-key", with' (over { lineUse with key := key% "" }) 1),
    ("argument-more", with' (over { lineUse with arguments := [1, 1] }) 1),
    ("no-width", { with' (over { lineUse with arguments := [0] }) 1 with
      pins := whole.pins.map fun pin => { pin with
        declarations := (QuodLibrary.Transport.declarations 0 whole.capacity).digest } }),
    ("argument-less", with' (over { lineUse with arguments := [] }) 1),
    ("no-hash", with' (over { lineUse with implementations := [] }) 1),
    ("two-hashes",
      with' (over { lineUse with implementations := lineUse.implementations ++ [sha] }) 1),
    ("version", with' (over { lineUse with unit := ⟨lineUse.unit.key, 2⟩ }) 1),
    ("unit", with' (over (other lineUse.key)) 1),
    ("twice", with' { Rounds.choices with uses := [lineUse] } 2),
    ("beside", with' { Rounds.choices with uses := [{ lineUse with key := key% "second" }] } 2),
    ("committing", with'
      { Rounds.choices with commitments := [{ lineUse with key := key% "kind" }] } 2),
    ("no-residue", fields [fieldUse 0 1]),
    ("short-bytes", fields [fieldUse 257 1]),
    ("no-bytes", fields [{ fieldUse 256 1 with arguments := [256] }]),
    ("hashed-field", fields [{ fieldUse 256 1 with implementations := [sha] }]),
    ("two-fields", fields [fieldUse 256 1, { fieldUse 256 1 with key := key% "arithmetic2" }]),
    ("unknown", with'
      { Rounds.choices with
        commitments := [other key% "left"], uses := [other key% "a", other key% "b"] } 4)]

/-- The records of deployments by name. An error where one of `closing` does not close, or the line
beside the unit that is written over it. -/
def deployments : Except String (List (String × ClosedDeployment)) := do
  let closed ← closing.mapM fun (name, choices, capacity) =>
    match choices.close QuodLibrary.records capacity with
    | some deployment => .ok (name, deployment)
    | none => .error s!"{name}: the choices do not close"
  let some (_, whole) := closed.head? | throw "no deployment"
  let beside := { Rounds.choices with uses := [⟨key% "reader", overLine.name, [], []⟩] }
  let some joined := beside.close (overLine :: QuodLibrary.records) 1
    | throw "over-line: the choices do not close"
  return closed ++ changed whole ++ [("over-line", joined)]

/-- The lines of a deployment. -/
def deploymentCase (name : String) (deployment : ClosedDeployment) : List String :=
  [s!"deployment {name}", s!"bytes {hex (Bytes.encode ClosedDeployment.write deployment)}",
    s!"closed {deployment.closed QuodLibrary.records}",
    s!"words {QuodTests.Codec.words deployment}"]

/-! ## The release -/

/-- An instance of the release, with the prover that is named beside it and the name of its scheme
in the names of its theorems. -/
structure Released where
  scheme : String
  whole : Quod.Datum.Instance
  prover : Resolved

/-- The lines of a claim at an instance, with a witness of which the prover gives a proof, and
whether the verifier accepts the proof. -/
def claimLines {v : Vocabulary} (I : Interpretation v) (released : Released)
    (claim witness : Val I.carrier) : Except String (List String × Bool) := do
  let ⟨_, whole, prover⟩ := released
  let choices := whole.deployment.choices
  let deployment ← deployed QuodLibrary.records whole.deployment.capacity choices.all
  let tag := runTag whole.digest []
  let bytes := fun raw : List UInt8 => (Val.bytes ⟨raw.toArray⟩ : Val I.carrier)
  let run := fun (code : Resolved) (beside : Val I.carrier) =>
    runLines I deployment ⟨"", code⟩ "" whole.naturals [bytes tag.write, claim, beside]
  let (some (.bytes proof), asked) ← run prover witness | throw "the prover gives no proof"
  let samples := asked.any (·.startsWith "asked ")
  let accepted := (← run whole.verifier (.bytes proof)).1.isSome
  let ([_, claimType, witnessType], _) := groundTypes ⟨"", prover⟩ whole.naturals
    | throw "a prover of another shape"
  let format := fun (type : GroundTy) (value : Val I.carrier) =>
    match decode I.carrier type value with
    | some typed => .ok (hex (writeValue I.formats 0 _ typed))
    | none => .error "no value of its type"
  return ([s!"instance {digestText whole.digest}", s!"tag {digestText tag}",
    s!"prover {digestText prover.number}", s!"claim {← format claimType claim}",
    s!"witness {← format witnessType witness}", s!"samples {samples}",
    s!"proof {hex proof.data.toList}", s!"accepted {accepted}"], accepted)

/-- The repeated round, at a count of rounds and the top value of a challenge, with claims there.
The proof of a true one is accepted at any coins. That of a false one is accepted where a coin is
the value that the prover says, so its verdict rests on every byte that is hashed: here are the
first value with each verdict. An error where one of the three is not so. -/
def repeatedRound (count top : Nat) : Except String (Released × List String) := do
  let some deployment := Rounds.choices.close QuodLibrary.records 1
    | throw "the choices do not close"
  let released : Released := ⟨"RepeatedRound",
    ⟨languageVersion, deployment, [count, top], QuodSchemes.RepeatedRound.verifierCode⟩,
    QuodSchemes.RepeatedRound.proverCode⟩
  let claimed := fun (holds : Bool) (said : Nat) =>
    claimLines QuodSchemes.RepeatedRound.library.interpretation released (.bool holds) (.nat said)
  let (lines, true) ← claimed true top | throw "a true claim has a proof that is refused"
  let mut lines := lines
  let mut verdicts := [true, false]
  for said in List.range (top + 1) do
    if verdicts.isEmpty then break
    let (more, accepted) ← claimed false said
    if verdicts.contains accepted then
      lines := lines ++ more
      verdicts := verdicts.erase accepted
  unless verdicts.isEmpty do throw "the proofs of a false claim have one verdict"
  return (released, lines)

/-- Equal ratio over the line as it is published, modulo the prime of 255 bits at a slot of 64
bytes, with a claim that has the witness and one that has none. An error where the proof of the
first is refused or that of the second is accepted. -/
def equalRatio : Except String (Released × List String) := do
  let modulus := QuodLibraryTests.Primes.large
  let released : Released := ⟨"EqualRatioLine", QuodSchemes.EqualRatioLine.deployed 64 modulus 32,
    QuodSchemes.EqualRatioLine.proverCode 64⟩
  let I := RunFields.Means RunFields.takes_large QuodSchemesTests.EqualRatioLine.wide
  let exponent := 2 ^ 200 + 7
  let witness := RunFields.element (modulus := modulus) exponent
  let claimed := fun last =>
    claimLines I released (RunFields.claimed (modulus := modulus) exponent last) witness
  let (related, true) ← claimed (5 * exponent) | throw "a true claim has a proof that is refused"
  let (other, false) ← claimed (5 * exponent + 1) | throw "the proof of a false claim is accepted"
  return (released, related ++ other)

/-- The instances of the release, each with the lines of claims there: of the repeated round the
longest proof with the widest challenge and a short one, and the published equal ratio. -/
def released : Except String (List (Released × List String)) :=
  [repeatedRound 24 255, repeatedRound 4 15, equalRatio].mapM id

/-- The items of a release: every sequence of bytes that is hashed for its digests, once. -/
def items (released : List Released) : List String :=
  (released.flatMap fun one => one.whole.inputs ++ one.prover.inputs).eraseDups.map hex

/-- The lines of theorems that speak of an instance, each under a name that no theorem has. -/
def theorems (released : Released) : List String :=
  let digest := digestText released.whole.digest
  [s!"sound Cases.{released.scheme}.sound {digest}",
    s!"complete Cases.{released.scheme}.complete {digest} {digestText released.prover.number}"]

/-- Write the files to a folder. -/
def write (folder : System.FilePath) : IO Unit := do
  let deployments ← IO.ofExcept deployments
  let released ← IO.ofExcept released
  let release := folder / "release"
  IO.FS.createDirAll release
  ReaderCases.writeLines (folder / "units.txt") (QuodLibrary.records.map unitLine)
  ReaderCases.writeLines (folder / "names.txt") (HashRule.functions.map (keyName ·.1))
  ReaderCases.writeLines (folder / "deployments.txt")
    (deployments.flatMap fun (name, deployment) => deploymentCase name deployment)
  ReaderCases.writeLines (release / "items.txt") (items (released.map (·.1)))
  ReaderCases.writeLines (release / "theorems.txt") (released.flatMap (theorems ·.1))
  ReaderCases.writeLines (folder / "instances.txt") (released.flatMap (·.2))

end

end QuodSchemesTests.Support.ReleaseCases
