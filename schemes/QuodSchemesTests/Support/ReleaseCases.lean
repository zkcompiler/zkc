module

public meta import Quod.Codec.Instance
public meta import QuodLibrary.Catalogue.Datum
public meta import QuodSchemes.EqualRatioLine.Spec
public meta import QuodSchemesTests.Support.ReaderCases
public meta import QuodSchemesTests.Support.RunSchemes

/-!
# A release, its instances and deployments as cases of the native command

`write` writes what the command `erat` is tried on, as lines of text in the folder that is given:

* `units.txt`: the units of the library, each with its version, its part, the number of functions
  that it leaves open and the digest of its meaning, as its record has them;
* `names.txt`: the names of the functions of a hash that are known
  (`Demonstrandum.HashRule.functions`);
* `deployments.txt`: records of deployments, each with its stored bytes, whether it is closed at the
  records of the library, and its words;
* `release/items.txt` and `release/theorems.txt`: a release of the repeated round. The items are the
  sequences of bytes that are hashed for the digests of two instances and of their prover, each
  once. The command shows the names of theorems and looks for none of them, so the two at each
  instance are names that no theorem has;
* `instances.txt`: claims at the instances of the release, each with the digest of the instance, the
  tag of a run, the digest of the prover, a witness, the proof that the prover gives in Lean, and
  whether the verifier accepts it there.
-/

namespace QuodSchemesTests.Support.ReleaseCases

open Demonstrandum Quod.Datum
open QuodSchemes.EqualRatioLine (fieldUse)
open QuodSchemes.RepeatedRound (choices lineUse purpose library)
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
def over (line : UnitUse) : DeploymentChoices := { choices with carrier := .line purpose line }

/-- The use of a unit that the library has no record of. -/
def other (name : Key) : UnitUse := { lineUse with key := name, unit := ⟨key% "tree", 1⟩ }

/-- The choices of the repeated round with a use of the arithmetic beside, at a modulus and the
bytes of an element. -/
def overField (modulus bytes : Nat) : DeploymentChoices :=
  { choices with uses := [fieldUse modulus bytes] }

/-- Choices that are closed at the records of the library, each at a capacity: a line at three
purposes and two capacities, one whose hash has a name that is known nowhere, one beside the
arithmetic modulo a prime, modulo a number that is none and modulo the most that the bytes hold,
and the two carriers that are no line. -/
def closing : List (String × DeploymentChoices × Nat) := [
  ("whole", choices, 1),
  ("wider", choices, 300),
  ("wide-slots", over { lineUse with arguments := [16] }, 2),
  ("elsewhere", { choices with carrier := .line [3] lineUse }, 1),
  ("nowhere", { choices with carrier := .line [] lineUse }, 1),
  ("long-purpose", { choices with carrier := .line (List.replicate 200 7) lineUse }, 1),
  ("other-key", over { lineUse with key := key% "seed" }, 1),
  ("other-hash", over { lineUse with implementations := [.named key% "sha3"] }, 1),
  ("field", overField (2 ^ 31 - 1) 4, 1),
  ("no-prime", overField 6 1, 1),
  ("full-bytes", overField 256 1, 1),
  ("transcript", { choices with carrier := .transcript }, 1),
  ("channel", { choices with carrier := .channel }, 1)]

/-- The records with the pins of a closed deployment, or others, that are not closed. -/
def changed (whole : ClosedDeployment) : List (String × ClosedDeployment) :=
  let with' := fun (choices : DeploymentChoices) (uses : Nat) =>
    ({ whole with choices, pins := (List.replicate uses whole.pins).flatten } : ClosedDeployment)
  let pins := fun (change : Pin → List Pin) => { whole with pins := whole.pins.flatMap change }
  let fields := fun (uses : List UnitUse) => { whole with
    choices := { choices with uses }
    pins := whole.pins ++ uses.map fun _ => ⟨QuodLibrary.Arithmetic.declarations.digest,
      QuodLibrary.Arithmetic.record.meaning⟩ }
  [("no-pin", pins fun _ => []),
    ("two-pins", pins fun pin => [pin, pin]),
    ("declarations", pins fun pin => [{ pin with declarations := pin.declarations + 1 }]),
    ("meaning", pins fun pin => [{ pin with meaning := pin.meaning + 1 }]),
    ("pin-exchanged", pins fun pin => [⟨pin.meaning, pin.declarations⟩]),
    ("capacity", { whole with capacity := whole.capacity + 1 }),
    ("other-format", with' { choices with format := 1 } 1),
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
    ("twice", with' { choices with uses := [lineUse] } 2),
    ("beside", with' { choices with uses := [{ lineUse with key := key% "second" }] } 2),
    ("committing", with' { choices with commitments := [{ lineUse with key := key% "kind" }] } 2),
    ("no-residue", fields [fieldUse 0 1]),
    ("short-bytes", fields [fieldUse 257 1]),
    ("no-bytes", fields [{ fieldUse 256 1 with arguments := [256] }]),
    ("hashed-field", fields [{ fieldUse 256 1 with implementations := [sha] }]),
    ("two-fields", fields [fieldUse 256 1, { fieldUse 256 1 with key := key% "arithmetic2" }]),
    ("unknown", with'
      { choices with commitments := [other key% "left"], uses := [other key% "a", other key% "b"] }
      4)]

/-- The records of deployments by name. An error where one of `closing` does not close. -/
def deployments : Except String (List (String × ClosedDeployment)) := do
  let closed ← closing.mapM fun (name, choices, capacity) =>
    match choices.close QuodLibrary.records capacity with
    | some deployment => .ok (name, deployment)
    | none => .error s!"{name}: the choices do not close"
  let some (_, whole) := closed.head? | throw "no deployment"
  return closed ++ changed whole

/-- The lines of a deployment. -/
def deploymentCase (name : String) (deployment : ClosedDeployment) : List String :=
  [s!"deployment {name}", s!"bytes {hex (Bytes.encode ClosedDeployment.write deployment)}",
    s!"closed {deployment.closed QuodLibrary.records}",
    s!"words {QuodTests.Codec.words deployment}"]

/-! ## The release -/

/-- The repeated round as an instance, at a count of rounds and the top value of a challenge. -/
def placed (deployment : ClosedDeployment) (count top : Nat) : Quod.Datum.Instance :=
  ⟨languageVersion, deployment, [count, top], QuodSchemes.RepeatedRound.verifierCode⟩

/-- The prover of the release. -/
def prover : Resolved := QuodSchemes.RepeatedRound.proverCode

/-- The instances of the release: the longest proof with the widest challenge, and a short one. -/
def instances : Except String (List Quod.Datum.Instance) := do
  let some deployment := choices.close QuodLibrary.records 1 | throw "the choices do not close"
  return [placed deployment 24 255, placed deployment 4 15]

/-- The lines of a claim at an instance, of which the prover says a value at each round, and whether
the verifier accepts the proof. -/
def claimLines (whole : Quod.Datum.Instance) (holds : Bool) (said : Nat) :
    Except String (List String × Bool) := do
  let I := library.interpretation
  let deployment ← deployed QuodLibrary.records whole.deployment.capacity [lineUse]
  let tag := runTag whole.digest []
  let bytes := fun raw : List UInt8 => (Val.bytes ⟨raw.toArray⟩ : Val I.carrier)
  let claim : Val I.carrier := .bool holds
  let run := fun (code : Resolved) (beside : Val I.carrier) => do
    return (← runLines I deployment ⟨"", code⟩ "" whole.naturals
      [bytes tag.write, claim, beside]).1
  let some (.bytes proof) ← run prover (.nat said) | throw "the prover gives no proof"
  let accepted := (← run whole.verifier (.bytes proof)).isSome
  let format := fun (type : Ty) (value : Val I.carrier) =>
    match decode I.carrier (type.eval whole.naturals [] []) value with
    | some typed => .ok (hex (writeValue I.formats 0 _ typed))
    | none => .error "no value of its type"
  return ([s!"instance {digestText whole.digest}", s!"tag {digestText tag}",
    s!"prover {digestText prover.number}", s!"claim {← format .bool claim}",
    s!"witness {← format .nat (.nat said)}", s!"proof {hex proof.data.toList}",
    s!"accepted {accepted}"], accepted)

/-- The claims at an instance. The proof of a true one is accepted at any coins. That of a false one
is accepted where a coin is the value that the prover says, so its verdict rests on every byte that
is hashed: here are the first value with each verdict. An error where one of the three is not so. -/
def instanceLines (whole : Quod.Datum.Instance) : Except String (List String) := do
  let top := whole.naturals.getLastD 0
  let (lines, true) ← claimLines whole true top | throw "a true claim has a proof that is refused"
  let mut lines := lines
  let mut verdicts := [true, false]
  for said in List.range (top + 1) do
    if verdicts.isEmpty then break
    let (more, accepted) ← claimLines whole false said
    if verdicts.contains accepted then
      lines := lines ++ more
      verdicts := verdicts.erase accepted
  unless verdicts.isEmpty do throw "the proofs of a false claim have one verdict"
  return lines

/-- The items of a release: every sequence of bytes that is hashed for its digests, once. -/
def items (instances : List Quod.Datum.Instance) : List String :=
  (instances.flatMap (·.inputs) ++ prover.inputs).eraseDups.map hex

/-- The lines of theorems that speak of an instance, each under a name that no theorem has. -/
def theorems (whole : Quod.Datum.Instance) : List String :=
  let digest := digestText whole.digest
  [s!"sound Cases.RepeatedRound.sound {digest}",
    s!"complete Cases.RepeatedRound.complete {digest} {digestText prover.number}"]

/-- Write the files to a folder. -/
def write (folder : System.FilePath) : IO Unit := do
  let deployments ← IO.ofExcept deployments
  let instances ← IO.ofExcept instances
  let release := folder / "release"
  IO.FS.createDirAll release
  ReaderCases.writeLines (folder / "units.txt") (QuodLibrary.records.map unitLine)
  ReaderCases.writeLines (folder / "names.txt") (HashRule.functions.map (keyName ·.1))
  ReaderCases.writeLines (folder / "deployments.txt")
    (deployments.flatMap fun (name, deployment) => deploymentCase name deployment)
  ReaderCases.writeLines (release / "items.txt") (items instances)
  ReaderCases.writeLines (release / "theorems.txt") (instances.flatMap theorems)
  ReaderCases.writeLines (folder / "instances.txt")
    (← IO.ofExcept (instances.mapM instanceLines)).flatten

end

end QuodSchemesTests.Support.ReleaseCases
