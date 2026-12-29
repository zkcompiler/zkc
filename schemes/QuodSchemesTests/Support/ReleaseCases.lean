module

public meta import Demonstrandum.Statement.Published.Verdict
public meta import QuodLibrary.Catalogue
public meta import QuodLibrary.Provers
public meta import QuodSchemes.OpenedEntry.Spec
public meta import QuodSchemes.Record
public meta import QuodSchemesTests.Support.LateOpenings.Datum
public meta import QuodSchemesTests.Support.ReaderCases
public meta import QuodSchemesTests.Support.RunFields
public meta import QuodSchemesTests.Support.RunGroups
public meta import QuodSchemesTests.Support.UnevenBlocks.Datum

/-!
# A release, its instances and deployments as cases of the native command

`write` writes what the command `erat` is tried on, as lines of text in the folder that is given:

* `units.txt`: the units of the library, each with its version, its part and the digest of its
  meaning, as its record has them;
* `names.txt`: the names of the functions of a hash that are known
  (`Demonstrandum.HashRule.functions`), each with the greatest number of bytes that it has at an
  input;
* `answers.txt`: declarations of operations, each with its stored bytes, and whether it shows that
  the function that is known answers the operation wherever it is asked
  (`Demonstrandum.HashRule.answerAll`);
* `deployments.txt`: records of deployments, each with its stored bytes, whether it is closed at the
  records of the units (`records`), whether the functions that it names answer all that its units
  declare, and its words. Beside the units of the library stand three of these cases (`overLine`,
  `ofCore` and `ofKind`);
* `declarations.txt`: what is hashed of the declarations that the pins of these deployments name
  (`Quod.Datum.ClosedDeployment.items`), as a release has it. A record that is not closed is so for
  more than something that is not there: each pin has its item, but where a pin is changed to be the
  digest of nothing;
* `release/items.txt` and `release/theorems.txt`: a release of the repeated round at three choices
  of its naturals, of equal ratio over the line at the integers modulo `2 ^ 255 - 19`, of the
  opened entry, where a commitment serves a kind of messages, of the equality of two logarithms in
  the group that its text deploys, and of two schemes of these tests: one whose coins are drawn in
  blocks of one, three and one (`uneven_blocks.quod`), and one whose proof ends with three openings
  of two commitments (`late_openings.quod`). The instances that the library publishes are among
  them, and `just check` refuses a digest that a scheme publishes and that no case has. The items
  are those of the instances (`Quod.Datum.Instance.items`) and what is hashed for the digests of
  their provers, each once. The command shows the names of theorems and looks for none of them, so
  the two at each instance are names that no theorem has;
* `instances.txt`: claims at the instances of the release, each with the digest of the instance, the
  tag of a run, the digest of the prover, a witness, whether the prover samples, the proof that it
  gives in Lean, and whether the verifier accepts it there. The proof of a prover that samples rests
  on what is sampled, which is chosen here, so another run gives another proof;
* `verdicts.txt`: strings of bytes given as a claim and as a proof at the instances of the release,
  each pair with the verdict of the instance (`Quod.Datum.Instance.verdict`), or with none.
-/

namespace QuodSchemesTests.Support.ReleaseCases

open Demonstrandum Quod.Datum
open QuodSchemes.EqualRatioLine (fieldUse)
open QuodSchemes.OpenedEntry (treeUse)
open QuodSchemes.RepeatedRound (Rounds.choices Rounds.scheme lineUse purpose library)
open QuodSchemesTests.Support.RunCases
open QuodSchemesTests.Support.RunFields (secondUse)
open QuodSchemesTests.Support.RunGroups (groupUse)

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
    digestText record.meaning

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

/-- The record of a unit that declares the hash of the line under the name of an operation of the
core. No unit may declare such a name, so no deployment with this one is closed. -/
def ofCore : UnitRecord where
  name := ⟨key% "of-core", 1⟩
  part := .protocol
  opens := [.bytes]
  settings := []
  classes := [key% "queries"]
  declares := fun use _ capacity =>
    let coin := { QuodLibrary.Transport.hash 1 capacity with key := Core.coin.key }
    some ⟨⟨use, 1⟩, ⟨[], [], [coin], []⟩, ⟨[], [], [coin], []⟩⟩
  meaning := 0

/-- The record of a unit that declares the kind of the opened entry, as no unit may. -/
def ofKind : UnitRecord where
  name := ⟨key% "of-kind", 1⟩
  part := .protocol
  opens := []
  settings := []
  classes := []
  declares := fun use _ _ =>
    let own : Vocabulary := ⟨[], [], [], [treeUse.kind]⟩
    some ⟨⟨use, 1⟩, own, own⟩
  meaning := 0

/-- **The records at which the deployments are closed**: those of the library, `overLine`, `ofCore`
and `ofKind`. -/
def records : List UnitRecord := overLine :: ofCore :: ofKind :: QuodLibrary.records

/-- The choices of the repeated round with another use of the transport. -/
def over (line : UnitUse) : DeploymentChoices :=
  { Rounds.choices with carrier := .line purpose line }

/-- The use of a unit that has no record. -/
def other (name : Key) : UnitUse := { lineUse with key := name, unit := ⟨key% "unknown", 1⟩ }

/-- The choices of the repeated round with a use of the arithmetic beside, at a modulus and the
bytes of an element. -/
def overField (modulus bytes : Nat) : DeploymentChoices :=
  { Rounds.choices with uses := [fieldUse modulus bytes] }

/-- The choices of the opened entry with other commitments and other units of the protocol. -/
def committing (commitments : List CommitmentUse) (uses : List UnitUse) : DeploymentChoices :=
  { QuodSchemes.OpenedEntry.choices with commitments, uses }

/-- The flat hash and the payload in the clear, each as the commitment to the kind of the opened
entry. -/
def flatUse : CommitmentUse := { treeUse with unit := QuodLibrary.Flat.record.name }
def clearUse : CommitmentUse := ⟨treeUse.kind, QuodLibrary.Clear.record.name, [], []⟩

/-- A commitment to the kind of the opened entry with something else said of the kind. -/
def toKind (change : KindDecl → KindDecl) : CommitmentUse :=
  { treeUse with kind := change treeUse.kind }

/-- The tree as the commitment to a second kind. -/
def second : CommitmentUse := toKind fun kind => { kind with key := key% "entries_second" }

/-- Choices that are closed at `records`, each at a capacity: a line at three purposes and two
capacities, one whose hash has a name that is known nowhere, one that is asked for as many bytes as
the function of its name has and two for more, one beside the arithmetic modulo a prime, modulo a
number that is none and modulo the most that the bytes hold, one beside its second version, one
beside a group of residues, at the most that the bytes of both hold too, one with each commitment of
the library, one with two of them, one beside `overLine`, and the two carriers that are no line. -/
def closing : List (String × DeploymentChoices × Nat) := [
  ("whole", Rounds.choices, 1),
  ("wider", Rounds.choices, 300),
  ("wide-slots", over { lineUse with arguments := [16] }, 2),
  ("elsewhere", { Rounds.choices with carrier := .line [3] lineUse }, 1),
  ("nowhere", { Rounds.choices with carrier := .line [] lineUse }, 1),
  ("long-purpose", { Rounds.choices with carrier := .line (List.replicate 200 7) lineUse }, 1),
  ("other-key", over { lineUse with key := key% "seed" }, 1),
  ("other-hash", over { lineUse with implementations := [.named key% "sha3"] }, 1),
  ("most-bytes", over { lineUse with arguments := [2 ^ 32] }, 32),
  ("a-slot-more", over { lineUse with arguments := [2 ^ 32] }, 33),
  ("a-byte-more", over { lineUse with arguments := [2 ^ 32 + 1] }, 32),
  ("field", overField (2 ^ 31 - 1) 4, 1),
  ("no-prime", overField 6 1, 1),
  ("full-bytes", overField 256 1, 1),
  ("second-version", { Rounds.choices with uses := [secondUse 6 1] }, 1),
  ("group", { Rounds.choices with uses := [groupUse ⟨23, 11, 1, 1⟩] }, 1),
  ("full-group", { Rounds.choices with uses := [groupUse ⟨256, 2 ^ 16, 1, 2⟩] }, 1),
  ("tree", committing [treeUse] [], 3),
  ("flat", committing [flatUse] [], 3),
  ("clear", committing [clearUse] [], 3),
  ("two-kinds", committing [flatUse, second] [], 3),
  ("over-line", { Rounds.choices with uses := [⟨key% "reader", overLine.name, [], []⟩] }, 1),
  ("transcript", { Rounds.choices with carrier := .transcript }, 1),
  ("channel", { Rounds.choices with carrier := .channel }, 1)]

/-- The records with the pins of a closed deployment, or others, that are not closed. -/
def changed (whole : ClosedDeployment) : List (String × ClosedDeployment) :=
  let with' := fun (choices : DeploymentChoices) (uses : Nat) =>
    ({ whole with choices, pins := (List.replicate uses whole.pins).flatten } : ClosedDeployment)
  let pins := fun (change : Pin → List Pin) => { whole with pins := whole.pins.flatMap change }
  let field : Pin :=
    ⟨QuodLibrary.Arithmetic.declarations.digest, QuodLibrary.Arithmetic.record.meaning⟩
  let fields := fun (uses : List UnitUse) => { whole with
    choices := { Rounds.choices with uses }, pins := whole.pins ++ uses.map fun _ => field }
  let second : Pin := ⟨QuodLibrary.Arithmetic.Version2.declarations.digest,
    QuodLibrary.Arithmetic.Version2.record.meaning⟩
  let versions := fun (uses : List UnitUse) (own : List Pin) => { whole with
    choices := { Rounds.choices with uses }, pins := whole.pins ++ own }
  let group : Pin :=
    ⟨QuodLibrary.PrimeGroup.declarations.digest, QuodLibrary.PrimeGroup.record.meaning⟩
  let groups := fun (use : UnitUse) => { whole with
    choices := { Rounds.choices with uses := [use] }, pins := whole.pins ++ [group] }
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
      { Rounds.choices with commitments := [⟨treeUse.kind, lineUse.unit, [1], [sha]⟩] } 2),
    ("parts-exchanged", { whole with
      choices := { Rounds.choices with
        carrier := .line purpose (fieldUse 256 1), uses := [lineUse] }
      pins := field :: whole.pins }),
    ("no-residue", fields [fieldUse 0 1]),
    ("short-bytes", fields [fieldUse 257 1]),
    ("no-bytes", fields [{ fieldUse 256 1 with arguments := [256] }]),
    ("hashed-field", fields [{ fieldUse 256 1 with implementations := [sha] }]),
    ("two-fields", fields [fieldUse 256 1, { fieldUse 256 1 with key := key% "arithmetic2" }]),
    ("two-versions", versions
      [fieldUse 256 1, { secondUse 256 1 with key := key% "arithmetic2" }] [field, second]),
    ("pin-of-the-first-version", versions [secondUse 256 1] [field]),
    ("pin-of-the-second-version", versions [fieldUse 256 1] [second]),
    ("no-element", groups (groupUse ⟨1, 1, 1, 1⟩)),
    ("no-scalar", groups (groupUse ⟨23, 0, 1, 1⟩)),
    ("short-element", groups (groupUse ⟨257, 11, 1, 1⟩)),
    ("short-scalar", groups (groupUse ⟨23, 257, 1, 1⟩)),
    ("three-numbers", groups { groupUse ⟨23, 11, 1, 1⟩ with arguments := [23, 11, 1] }),
    ("group-and-field", { whole with
      choices := { Rounds.choices with uses := [fieldUse 11 1, groupUse ⟨23, 11, 1, 1⟩] }
      pins := whole.pins ++ [field, group] }),
    ("unknown", with'
      { Rounds.choices with
        commitments := [{ clearUse with unit := (other key% "").unit }]
        uses := [other key% "a", other key% "b"] } 4)]

/-- Choices of the opened entry that are not closed, though each use fits its unit: two commitments
to one kind, two out of the order of their keys, a commitment under the key of a unit beside it, a
unit that declares a kind, and one that declares a name of the core. -/
def unserved : List (String × DeploymentChoices) :=
  [("kind-twice", committing [treeUse, treeUse] []),
    ("kinds-reversed", committing [second, treeUse] []),
    ("key-of-both", committing [treeUse] [{ fieldUse 256 1 with key := treeUse.kind.key }]),
    ("kind-of-a-unit", committing [] [⟨key% "messages", ofKind.name, [], []⟩]),
    ("name-of-core", committing [treeUse] [⟨key% "coins_again", ofCore.name, [], [sha]⟩])]

/-- Choices of the opened entry that are not closed for what they say of a kind: a reader that
nothing declares, a reader at another static argument, at a natural and at a type more than it
takes, another payload, index or answer than the reader has, a type that nothing declares, one at a
number that the kind has not, an answer that has no value, and messages that hold handles. The
native side takes a kind as it is said, and sees none of these. -/
def misread : List (String × DeploymentChoices) :=
  [("kind-reader", fun kind : KindDecl => { kind with read := key% "sequence.other" }),
    ("kind-arguments", fun kind => { kind with readArgs := ⟨[.literal 5], [.nat]⟩ }),
    ("kind-natural-more", fun kind => { kind with readArgs := ⟨[.literal 4, .literal 9], [.nat]⟩ }),
    ("kind-type-more", fun kind => { kind with readArgs := ⟨[.literal 4], [.nat, .nat]⟩ }),
    ("kind-payload", fun kind => { kind with payload := .sequence .nat (.literal 5) }),
    ("kind-index", fun kind => { kind with index := .nat }),
    ("kind-answer", fun kind => { kind with answer := .bool }),
    ("kind-type", fun kind => { kind with
      payload := .sequence (.primitive key% "point") (.literal 4), answer := .primitive key% "point"
      readArgs := ⟨[.literal 4], [.primitive key% "point"]⟩ }),
    ("kind-scope", fun kind => { kind with
      payload := .sequence .nat (.parameter 0), index := .bounded (.parameter 0)
      readArgs := ⟨[.parameter 0], [.nat]⟩ }),
    ("kind-no-answer", fun kind => { kind with
      payload := .sequence (.bounded (.literal 0)) (.literal 4), answer := .bounded (.literal 0)
      readArgs := ⟨[.literal 4], [.bounded (.literal 0)]⟩ }),
    ("kind-handle", fun kind =>
      let handle : Ty := .handle kind.key [] []
      { kind with
        payload := .sequence handle (.literal 4), answer := handle
        readArgs := ⟨[.literal 4], [handle]⟩ })].map
    fun (name, change) => (name, committing [toKind change] [])

/-- What the tree declares at digests of no bytes, which it does not take. -/
def noDigest : UnitData := QuodLibrary.HashTree.declarations treeUse.kind.key 0

/-- Records that are not closed for something of the tree, from two that are closed: one argument
more than it takes, digests of no bytes, another meaning, and what the flat hash declares. The tree
declares a type and its functions, so the native side computes them, and refuses each of these. -/
def misused (tree two : ClosedDeployment) : List (String × ClosedDeployment) :=
  let digests := fun (arguments : List Nat) =>
    { tree with choices := committing [{ treeUse with arguments }] [] }
  let one := fun (change : Pin → Pin) => tree.pins.modify 1 change
  [("digest-and-more", digests [32, 1]),
    ("no-digest", { digests [0] with
      pins := one fun pin => { pin with declarations := noDigest.digest } }),
    ("tree-meaning", { tree with
      pins := one fun pin => { pin with meaning := pin.meaning + 1 } }),
    ("commitments-exchanged", { two with pins := two.pins.take 1 ++ (two.pins.drop 1).reverse })]

/-- Records that are not closed for something of a unit that declares neither a function nor a type,
from two that are closed. The unit has no record, stands in another part, takes no argument, has
another meaning, or declares what another one does. The native side computes nothing of such a unit,
and sees none of these. -/
def unseen (joined clear : ClosedDeployment) : List (String × ClosedDeployment) :=
  let unknown := (other key% "").unit
  [("unit-unknown", { joined with
      choices := { joined.choices with uses := [⟨key% "reader", unknown, [], []⟩] } }),
    ("reader-commits", { joined with
      choices := { joined.choices with
        commitments := [⟨treeUse.kind, overLine.name, [], []⟩], uses := [] } }),
    ("clear-and-more", { clear with
      choices := committing [{ clearUse with arguments := [32] }] [] }),
    ("clear-meaning", { clear with
      pins := clear.pins.modify 1 fun pin => { pin with meaning := pin.meaning + 1 } }),
    ("reader-as-clear", { joined with pins := joined.pins.take 1 ++ clear.pins.drop 1 })]

/-- The records of deployments by name. An error where one of `closing` does not close, or a use of
one of `unserved` or `misread` does not fit its unit. -/
def deployments : Except String (List (String × ClosedDeployment)) := do
  let closed ← closing.mapM fun (name, choices, capacity) =>
    match choices.close records capacity with
    | some deployment => .ok (name, deployment)
    | none => .error s!"{name}: the choices do not close"
  let named := fun name => match closed.lookup name with
    | some deployment => .ok deployment
    | none => .error s!"{name}: no such deployment"
  let unserved ← (unserved ++ misread).mapM fun (name, choices) =>
    match choices.found records 3 with
    | some found => .ok (name, (⟨choices, 3, found.map fun (record, data) =>
        ⟨data.digest, record.meaning⟩⟩ : ClosedDeployment))
    | none => .error s!"{name}: a use does not fit its unit"
  return closed ++ changed (← named "whole") ++ unserved ++
    misused (← named "tree") (← named "two-kinds") ++
    unseen (← named "over-line") (← named "clear")

/-- The records whose pins are changed to digests of nothing that is here. -/
def unnamed : List String := ["declarations", "pin-exchanged"]

/-- What is hashed of the declarations that the pins of some deployments name, each once: what the
units declare at their uses, and what the transport and the tree would declare at slots and digests
of no bytes, which they do not take and of each of which one record has the pin. An error where a
pin has nothing here and the record is not of `unnamed`, or the other way round. -/
def declarations (deployments : List (String × ClosedDeployment)) :
    Except String (List (List UInt8)) := do
  let noBytes := [QuodLibrary.Transport.declarations 0 1, noDigest].map
    (partInput 5 ·.writeDeclarations)
  let items := noBytes ++ deployments.flatMap fun (_, deployment) =>
    (deployment.items records).getD []
  let digests := items.map fun item => (Digest.ofBytes item).toNumber
  for (name, deployment) in deployments do
    if deployment.pins.all (digests.contains ·.declarations) == unnamed.contains name then
      throw s!"{name}: whether each of its pins has its item is not what is said"
  let named := deployments.flatMap (·.2.pins.map (·.declarations))
  return (((digests.zip items).filter (named.contains ·.1)).map (·.2)).eraseDups

/-- The lines of a deployment. -/
def deploymentCase (name : String) (deployment : ClosedDeployment) : List String :=
  [s!"deployment {name}", s!"bytes {hex (Bytes.encode ClosedDeployment.write deployment)}",
    s!"closed {deployment.closed records}",
    s!"answered {HashRule.answerAll (QuodLibrary.catalogue.owned deployment)}",
    s!"words {QuodTests.Codec.words deployment}"]

/-! ## What a hash answers -/

/-- Sequences of naturals below 256, so many of them. -/
def byteString (count : Nat) : Ty := .sequence (.bounded (.literal 256)) (.literal count)

/-- Declarations of a hash whose reply is 32 bytes, by its arguments: each form of a type, and a
type of each class. One has naturals of its own, which bound its arguments. -/
def byArguments : List (String × OperationDecl) :=
  let handle : Ty := .handle key% "kind" [] []
  let byte : Ty := .bounded (.literal 256)
  let hash := fun (naturals : Nat) (classes : List TypeClass) (parameters : List Ty) =>
    (⟨.declared key% "hash", ⟨naturals, classes⟩, parameters, byteString 32⟩ : OperationDecl)
  let taking := fun (name : String) (classes : List TypeClass) (parameters : List Ty) =>
    (s!"argument.{name}", hash 0 classes parameters)
  [taking "none" [] [], taking "bool" [] [.bool], taking "nat" [] [.nat], taking "byte" [] [byte],
    taking "bytes" [] [.bytes], taking "field" [] [.primitive key% "field"],
    taking "handle" [] [handle], taking "second-handle" [] [.bytes, handle],
    taking "third-handle" [] [.bytes, .bool, handle],
    taking "fourth-handle" [] [.bytes, .bool, .nat, handle],
    taking "handle-at" [] [.handle key% "kind" [.literal 3] [.bool]],
    taking "sequence" [] [byteString 3], taking "handles" [] [.sequence handle (.literal 3)],
    taking "unit" [] [.tuple []],
    taking "tuple" [] [.tuple [.bool, .nat]], taking "tuple-handle" [] [.tuple [.bool, handle]],
    taking "handle-first" [] [.tuple [handle, .bool]],
    taking "variant" [] [.variant [.bool, .nat]],
    taking "variant-handle" [] [.variant [.bool, .tuple [.nat, handle]]],
    taking "third-case-handle" [] [.variant [.bool, .nat, handle]],
    taking "any" [.any] [.parameter 0 []], taking "data" [.data] [.parameter 0 []],
    taking "coin" [.coin] [.parameter 0 []], taking "any-aside" [.any] [.bytes],
    taking "data-after" [.any, .data] [.parameter 1 []],
    taking "any-after" [.data, .any] [.parameter 1 []],
    taking "none-after" [.data] [.parameter 1 []],
    taking "far-after" [.data] [.parameter (2 ^ 64) []],
    taking "three" [.data, .coin, .data] [.parameter 2 [], .parameter 1 [], .parameter 0 []],
    taking "data-at" [.data] [.parameter 0 [.literal 3]],
    taking "any-at" [.any] [.parameter 0 [.literal 3]],
    ("argument.asked", hash 2 [] [.bounded (.parameter 0), .sequence .bool (.parameter 1)])]

/-- Declarations of a hash of a string of bytes, by its reply: strings of bytes up to the most that
the function has and above it, and types that are not written as such a string. -/
def byReply : List (String × OperationDecl) :=
  let byte : Ty := .bounded (.literal 256)
  let giving := fun (name : String) (naturals : Nat) (reply : Ty) =>
    (s!"reply.{name}", (⟨.declared key% "hash", ⟨naturals, []⟩, [.bytes], reply⟩ : OperationDecl))
  let rows := fun (item : Ty) (count : Nat) => Ty.sequence item (.literal count)
  [giving "empty" 0 (byteString 0), giving "byte" 0 byte, giving "bytes" 0 (byteString 32),
    giving "most" 0 (byteString (2 ^ 37)), giving "more" 0 (byteString (2 ^ 37 + 1)),
    giving "far-more" 0 (byteString (2 ^ 64)),
    giving "rows" 0 (rows (byteString 3) 5),
    giving "most-rows" 0 (rows (byteString (2 ^ 20)) (2 ^ 17)),
    giving "more-rows" 0 (rows (byteString (2 ^ 20)) (2 ^ 17 + 1)),
    giving "no-rows" 0 (rows (byteString (2 ^ 70)) 0),
    giving "far-more-rows" 0 (rows (byteString (2 ^ 64)) (2 ^ 64)),
    giving "rows-of-rows" 0 (rows (rows (rows (byteString 2) 3) 5) 7),
    giving "power" 0 (.sequence byte (.two (.literal 5))),
    giving "below-255" 0 (rows (.bounded (.literal 255)) 32),
    giving "below-257" 0 (rows (.bounded (.literal 257)) 32),
    giving "no-rows-below-255" 0 (rows (.bounded (.literal 255)) 0),
    giving "asked-length" 1 (.sequence byte (.parameter 0)),
    giving "asked-power" 1 (.sequence byte (.two (.parameter 0))),
    giving "asked-and-more" 1 (.sequence byte ((Size.parameter 0).add (.literal 1))),
    giving "asked-bound" 1 (rows (.bounded (.parameter 0)) 32),
    giving "longer-rows" 0 (rows (.sequence byte (.index 0)) 3),
    giving "bool" 0 .bool, giving "nat" 0 .nat, giving "string" 0 .bytes,
    giving "tuple" 0 (.tuple [byte]), giving "field" 0 (.primitive key% "field")]

/-- The lines of a declaration. -/
def answerCase (name : String) (declaration : OperationDecl) : List String :=
  let whole := HashRule.answerAll [(lineUse, ⟨[], [], [declaration], []⟩)]
  [s!"operation {name}", s!"bytes {hex (Bytes.encode OperationDecl.write declaration)}",
    s!"answered {whole}"]

/-! ## The release -/

/-- An instance of the release: the record of a text at static naturals, the instance and the prover
that are made of the two, and the name of the scheme in the names of its theorems. -/
structure Released where
  name : String
  text : Scheme
  naturals : List Nat
  whole : Quod.Datum.Instance
  prover : Resolved

/-- The instance of a text at static naturals and its prover, at the catalogue of the library. An
error where there is none. -/
def Released.of (name : String) (text : Scheme) (naturals : List Nat) :
    Except String Released := do
  let some (whole, prover) := text.made naturals QuodLibrary.catalogue QuodLibrary.provers
    | throw s!"{name}: the text has no instance at the naturals {naturals}"
  return ⟨name, text, naturals, whole, prover⟩

/-- The verdict at an instance of the release, at the catalogue of the library. -/
def Released.verdict (released : Released) (claim proof : List UInt8) : Option Bool :=
  released.whole.verdict QuodLibrary.catalogue claim proof

/-- A claim at an instance with the proof that the prover gives of it, whether the verifier accepts
the proof, and the lines of the case. -/
structure Proved where
  claim : List UInt8
  proof : List UInt8
  accepted : Bool
  lines : List String

/-- A claim at an instance, with a witness of which the prover gives a proof. An error where it
gives none, and where the claim has no verdict. -/
def proved {v : Vocabulary} (I : Interpretation v) (released : Released)
    (claim witness : Val I.carrier) : Except String Proved := do
  let { whole, prover, .. } := released
  let choices := whole.deployment.choices
  let deployment ← deployed QuodLibrary.records whole.deployment.capacity choices.kinds choices.all
  let tag := runTag whole.digest []
  let program : Program := ⟨"", prover⟩
  let (some (.bytes proof), asked) ← runLines I deployment program "" whole.naturals
    [.bytes ⟨tag.write.toArray⟩, claim, witness] | throw "the prover gives no proof"
  let proof := proof.data.toList
  let ([_, claimType, witnessType], _) := groundTypes program whole.naturals
    | throw "a prover of another shape"
  let format := fun (type : GroundTy) (value : Val I.carrier) =>
    match decode I.carrier type value with
    | some typed => .ok (writeValue I.formats 0 _ typed)
    | none => .error "no value of its type"
  let claim ← format claimType claim
  let witness ← format witnessType witness
  let some accepted := released.verdict claim proof | throw "a claim has no verdict"
  return ⟨claim, proof, accepted, [s!"instance {digestText whole.digest}", s!"tag {digestText tag}",
    s!"prover {digestText prover.number}", s!"claim {hex claim}", s!"witness {hex witness}",
    s!"samples {asked.any (·.startsWith "asked ")}", s!"proof {hex proof}",
    s!"accepted {accepted}"]⟩

/-- Bytes of a claim and of a proof that are wrong for one scheme alone, by the name of what is
wrong with them, and their verdict: none where the bytes are no claim. -/
structure Refused where
  name : String
  claim : List UInt8
  proof : List UInt8
  verdict : Option Bool := some false

/-- What is tried at an instance: claims with the proofs that its prover gives, each with a name;
bytes that are wrong for this scheme alone; and strings of bytes that are given to its verifier in
the place of a claim and of a proof. -/
structure Tested where
  released : Released
  proofs : List (String × Proved)
  refused : List Refused
  pairs : List (List UInt8 × List UInt8)

/-- Bytes with the number that so many of them write at a place, the low byte first, changed to
another one. -/
def renumbered (bytes : List UInt8) (place width : Nat) (change : Nat → Nat) : List UInt8 :=
  let number := bytesNatural ((bytes.drop place).take width)
  bytes.take place ++ QuodLibrary.Arithmetic.naturalBytes width (change number) ++
    bytes.drop (place + width)

/-- Bytes with the lowest bit of the one at a place turned. -/
def turned (bytes : List UInt8) (place : Nat) : List UInt8 := bytes.modify place (· ^^^ 1)

/-- Bytes with a byte more, with a byte less, and none. -/
def lengths (bytes : List UInt8) : List (List UInt8) := [bytes ++ [0], bytes.dropLast, []]

/-- The bytes of a natural in a form that is longer than the one that is read: a digit of zero
after the others. -/
def longer (natural : List UInt8) : List UInt8 :=
  natural.dropLast ++ [natural.getLastD 0 + 128, 0]

/-! ### The repeated round -/

/-- The chunk of a proof that says a value. -/
def saying (value : Nat) : List UInt8 := Bytes.writeBytes (Bytes.writeNatural value)

/-- The pairs that are tried at an instance of the repeated round, each a claim and a proof.

- The false claim and the true one, with proofs that say one value at each round: the top value, and
  those below it up to 14. The verdict of the false claim rests on every byte that is hashed.
- The true claim, with bytes that are no proof of it. Any coin accepts it, so these are rejected for
  what they are. The first five are the proof that says the top value with a byte more, a chunk
  more, a byte less and a chunk less, and no byte. In the others the last chunk says a value above
  the top, says the top value in two longer forms, says nothing, has a length that is too large, and
  has one in a longer form.
- Bytes that are no claim, with a proof: none, a byte that is no Boolean, the true claim with a byte
  more, and in a longer form. -/
def roundPairs (count top : Nat) : List (List UInt8 × List UInt8) :=
  let rounds := fun (count value : Nat) => (List.replicate count (saying value)).flatten
  let proof := rounds count top
  let last := fun chunk : List UInt8 => rounds (count - 1) top ++ chunk
  let value := Bytes.writeNatural top
  [[0], [1]].flatMap (fun claim =>
    (top :: List.range (min top 15)).map fun value => (claim, rounds count value)) ++
  [proof ++ [0], proof ++ saying top, proof.dropLast, last [], [],
    last (saying (top + 1)), last (Bytes.writeBytes (value ++ [0])),
    last (Bytes.writeBytes (longer value)),
    last (Bytes.writeBytes []), last ((value.length + 1).toUInt8 :: value),
    last ((value.length + 128).toUInt8 :: 0 :: value)].map (([1], ·)) ++
  [[], [2], [1, 0], [129, 0]].map ((·, proof))

/-- The repeated round, at a count of rounds and the top value of a challenge, with claims there.
The proof of a true one is accepted at any coins. That of a false one is accepted where a coin is
the value that the prover says, so its verdict rests on every byte that is hashed: here are the
first value with each verdict. An error where one of the three is not so. -/
def repeatedRound (count top : Nat) : Except String Tested := do
  let released ← Released.of "RepeatedRound" Rounds.scheme [count, top]
  let said := fun (holds : Bool) (value : Nat) =>
    proved QuodSchemes.RepeatedRound.library.interpretation released (.bool holds) (.nat value)
  let whole ← said true top
  unless whole.accepted do throw "a true claim has a proof that is refused"
  let mut proofs := [("true-claim", whole)]
  let mut verdicts := [true, false]
  for value in List.range (top + 1) do
    if verdicts.isEmpty then break
    let one ← said false value
    if verdicts.contains one.accepted then
      let verdict := if one.accepted then "accepted" else "rejected"
      proofs := proofs ++ [(s!"false-claim-{verdict}", one)]
      verdicts := verdicts.erase one.accepted
  unless verdicts.isEmpty do throw "the proofs of a false claim have one verdict"
  let last := fun value : List UInt8 =>
    (List.replicate (count - 1) (saying top)).flatten ++ Bytes.writeBytes value
  let refused : List Refused :=
    [{ name := "value-too-large", claim := whole.claim,
        proof := last (Bytes.writeNatural (top + 1)) },
      { name := "value-past-a-word", claim := whole.claim,
        proof := last (Bytes.writeNatural (top + 2 ^ 64)) },
      { name := "value-in-long-form", claim := whole.claim,
        proof := last (longer (Bytes.writeNatural top)) },
      { name := "claim-not-boolean", claim := [2], proof := whole.proof, verdict := none }]
  return ⟨released, proofs, refused, roundPairs count top⟩

/-! ### Equal ratio over the line -/

/-- The pairs that are tried at equal ratio modulo a number whose elements have 32 bytes, from two
claims with their proofs. A claim is four elements. A proof is a message of two elements and one of
the element that answers the coin, each after its length, so its elements begin at three places.

- Each claim with each proof.
- The first claim, with bytes that are no proof of it: with a bit turned at each element, with each
  element written as the number that is the modulus more, with a byte more, with a byte less, and no
  byte.
- Bytes that are no claim, with the first proof: the first claim with each element written as the
  number that is the modulus more, with a byte more, with a byte less, and no byte. -/
def ratioPairs (modulus : Nat) (first second : Proved) : List (List UInt8 × List UInt8) :=
  let raised := fun (bytes : List UInt8) (place : Nat) => renumbered bytes place 32 (· + modulus)
  let elements := [1, 33, 66]
  [first, second].flatMap (fun one => [first, second].map fun other => (one.claim, other.proof)) ++
    (elements.map (turned first.proof) ++ elements.map (raised first.proof) ++
      lengths first.proof).map ((first.claim, ·)) ++
    ([0, 32, 64, 96].map (raised first.claim) ++ lengths first.claim).map ((·, first.proof))

/-- Equal ratio over the line as it is published, modulo the prime of 255 bits at a slot of 64
bytes, with a claim that has the witness, and two that have none: at each, one of the two
equations fails alone. An error where the proof of the first is refused or that of another is
accepted, or where a proof has another form than `ratioPairs` says. -/
def equalRatio : Except String Tested := do
  let modulus := QuodLibraryTests.Primes.large
  let released ← Released.of "EqualRatioLine" QuodSchemes.EqualRatioLine.Line.scheme []
  let I := RunFields.Means RunFields.takes_large QuodSchemesTests.EqualRatioLine.wide
  let exponent := 2 ^ 200 + 7
  let said := fun third last =>
    proved I released (RunFields.claimed (modulus := modulus) third last)
      (RunFields.element (modulus := modulus) exponent)
  let related ← said exponent (5 * exponent)
  let other ← said exponent (5 * exponent + 1)
  let another ← said (exponent + 1) (5 * exponent)
  unless related.accepted do throw "a true claim has a proof that is refused"
  if other.accepted || another.accepted then throw "the proof of a false claim is accepted"
  unless related.proof.length == 98 && related.proof[0]? == some 64 &&
      related.proof[65]? == some 32 do throw "a proof of another form"
  let refused : List Refused :=
    [{ name := "residue-too-large", claim := related.claim,
        proof := renumbered related.proof 66 32 (· + modulus) },
      { name := "claim-residue-too-large", proof := related.proof, verdict := none,
        claim := QuodLibrary.Arithmetic.naturalBytes 32 modulus ++ related.claim.drop 32 }]
  return ⟨released,
    [("true-claim", related), ("second-equation-fails", other), ("first-equation-fails", another)],
    refused, ratioPairs modulus related other⟩

/-! ### The opened entry -/

/-- The pairs that are tried at the opened entry, from the proofs of two vectors.

- The true claim and the false one, each with each proof.
- The true claim, with bytes that are no proof of it: the first proof with a bit turned in one byte
  of nine, with a byte more, with a byte less, and no byte.
- Bytes that are no claim, with the first proof: none, a byte that is no Boolean, and the true claim
  with a byte more. -/
def entryPairs (first second : List UInt8) : List (List UInt8 × List UInt8) :=
  let changed := ((List.range first.length).filter (· % 9 == 0)).map (turned first)
  [[1], [0]].flatMap (fun claim => [first, second].map (claim, ·)) ++
    (changed ++ lengths first).map ([1], ·) ++
    [[], [2], [1, 0]].map (·, first)

/-- The opened entry at the deployment that its text chooses, where a commitment serves a kind, with
the proofs of a vector of zeros and, for each place, of a vector that has its one zero there. The
prover gives a proof where the coins ask for a zero. They rest on the vector, so about one vector in
four with its zero at a place has a proof, and the first of some is taken. Its evidence is right at
this place alone. That of the zeros is right at each, since a leaf is hashed without its place. An
error where a proof is refused, or where none of the vectors with a zero at a place has one. -/
def openedEntry : Except String Tested := do
  let released ← Released.of "OpenedEntry" QuodSchemes.OpenedEntry.Entry.scheme []
  let said := fun vector : List Nat =>
    proved QuodSchemes.OpenedEntry.library.interpretation released (.bool true)
      (.sequence (vector.map Val.nat).toArray)
  let zeros ← said [0, 0, 0, 0]
  let alone ← (List.range 4).mapM fun place =>
    let vector := fun first => (List.range 4).map fun here =>
      if here == place then 0 else first + here
    match (List.range 64).findSome? fun tried => (said (vector (4 * tried + 1))).toOption with
    | some one => .ok (s!"zero-at-{place}", one)
    | none => .error "no vector with its zero at a place has a proof"
  let proofs := ("zero-everywhere", zeros) :: alone
  unless proofs.all (·.2.accepted) do throw "a true claim has a proof that is refused"
  let some (_, mixed) := alone.head? | throw "no vector but that of zeros"
  let refused : List Refused :=
    [{ name := "false-claim", claim := [0], proof := zeros.proof },
      { name := "claim-not-boolean", claim := [2], proof := zeros.proof, verdict := none },
      { name := "evidence-bit-turned", claim := zeros.claim,
        proof := zeros.proof.modify (zeros.proof.length - 1) (· ^^^ 1) }]
  return ⟨released, proofs, refused, entryPairs zeros.proof mixed.proof⟩

/-! ### The equality of two logarithms over the line -/

/-- A claim and a proof of the equality of two logarithms with these numbers in them, each in the
bytes of its type: the four elements of the claim, the two of the proof, and the response. An
element has 512 bytes and a scalar 32. -/
def logarithmNumbers (claim commitment : List Nat) (response : Nat) :
    List UInt8 × List UInt8 :=
  let elements := (·.flatMap (QuodLibrary.Arithmetic.naturalBytes 512))
  (elements claim, Bytes.writeBytes (elements commitment) ++
    Bytes.writeBytes (QuodLibrary.Arithmetic.naturalBytes 32 response))

/-- A claim with a proof that answers every coin, and copies of the two that are to be refused. Each
element of the claim and of the proof is the residue one, and the response is zero, so the equations
hold whatever the coin is, and they refuse no copy but where it is said.

- The pair.
- The modulus less one, which is not in the group, in the place of each element of the claim. In the
  place of either of the last two, the equations hold where the coin is even.
- An element written as the number that is the modulus more: each of the claim, then each of the
  proof. The response written as the order.
- A byte after the value of a message, in the length of the message: in the first one, then in the
  last.
- The length of a message in a longer form: of the first one, then of the last.
- The proof with a byte more, with a byte less, and no byte. -/
def logarithmForms (modulus order : Nat) : List (List UInt8 × List UInt8) :=
  let ones := [1, 1, 1, 1]
  let (claim, proof) := logarithmNumbers ones [1, 1] 0
  let instead := fun number : Nat =>
    (List.range 4).map fun place => logarithmNumbers (ones.set place number) [1, 1] 0
  let elements := [1, 1].flatMap (QuodLibrary.Arithmetic.naturalBytes 512)
  let response := QuodLibrary.Arithmetic.naturalBytes 32 0
  let said := fun first last : List UInt8 => Bytes.writeBytes first ++ Bytes.writeBytes last
  let lengthLonger := fun message : List UInt8 =>
    longer (Bytes.writeNatural message.length) ++ message
  [(claim, proof)] ++ instead (modulus - 1) ++ instead (modulus + 1) ++
    [logarithmNumbers ones [modulus + 1, 1] 0, logarithmNumbers ones [1, modulus + 1] 0,
      logarithmNumbers ones [1, 1] order] ++
    ([said (elements ++ [0]) response, said elements (response ++ [0]),
      lengthLonger elements ++ Bytes.writeBytes response,
      Bytes.writeBytes elements ++ lengthLonger response] ++ lengths proof).map ((claim, ·))

/-- The pairs that are tried at the equality of two logarithms beside those of `logarithmForms`,
from two claims with their proofs. A claim is four elements. A proof is a message of two elements,
after its length in two bytes, and one of the scalar that answers the coin, after its length in one.

- Each claim with each proof, and the first claim with its proof where a bit is turned, at each
  element and at the scalar.
- Bytes that are no claim, with the first proof: the first claim with eight, which is not in the
  group, in the place of each element, with a byte more, with a byte less, and no byte. -/
def logarithmPairs (first second : Proved) : List (List UInt8 × List UInt8) :=
  let outside := fun place : Nat => renumbered first.claim place 512 fun _ => 8
  [first, second].flatMap (fun one => [first, second].map fun other => (one.claim, other.proof)) ++
    [2, 514, 1027].map (fun place => (first.claim, turned first.proof place)) ++
    ([0, 512, 1024, 1536].map outside ++ lengths first.claim).map ((·, first.proof))

/-- The equality of two logarithms over the line, as its text deploys it, with a claim that has the
witness, and two that have none: at each, one of the two equations fails alone. An error where the
proof of the first is refused or that of another is accepted, where a proof has another form than
`logarithmPairs` says, or where the first of `logarithmForms` is not the one that is accepted. -/
def equalLogarithm : Except String Tested := do
  let numbers : RunGroups.Numbers := ⟨RunGroups.modulus, RunGroups.order, 512, 32⟩
  let released ← Released.of "EqualLogarithm" QuodSchemes.EqualLogarithm.Line.scheme []
  let some ⟨_, a⟩ := QuodLibrary.catalogue.assembly released.whole.deployment.choices 1
    | throw "a deployment with no meaning"
  let I := a.model.interpretation
  let second := QuodLibrary.PrimeGroup.power numbers.modulus RunGroups.generator (2 ^ 200 + 7)
  let exponent := 2 ^ 255 + 12345
  let said := fun left right : Nat => do
    proved I released (← RunGroups.claimed I numbers RunGroups.generator second left right)
      (← RunGroups.scalar I numbers exponent)
  let related ← said exponent exponent
  let other ← said exponent (exponent + 1)
  let another ← said (exponent + 1) exponent
  unless related.accepted do throw "a true claim has a proof that is refused"
  if other.accepted || another.accepted then throw "the proof of a false claim is accepted"
  unless related.proof.length == 1059 && related.proof.take 2 == [128, 8] &&
      related.proof[1026]? == some 32 do throw "a proof of another form"
  let forms := logarithmForms numbers.modulus numbers.order
  unless forms.filter (fun (claim, proof) => released.verdict claim proof == some true) ==
      forms.take 1 do throw "a proof is accepted in another form, or refused in its own"
  let ones := [1, 1, 1, 1]
  let refused := fun (name : String) (verdict : Option Bool) (claim commitment : List Nat)
      (response : Nat) =>
    let (claim, proof) := logarithmNumbers claim commitment response
    ({ name, claim, proof, verdict } : Refused)
  return ⟨released,
    [("true-claim", related), ("second-equation-fails", other), ("first-equation-fails", another)],
    [refused "claim-outside-the-group" none [numbers.modulus - 1, 1, 1, 1] [1, 1] 0,
      refused "claim-residue-too-large" none [numbers.modulus + 1, 1, 1, 1] [1, 1] 0,
      refused "residue-too-large" (some false) ones [numbers.modulus + 1, 1] 0,
      refused "response-too-large" (some false) ones [1, 1] numbers.order],
    logarithmPairs related other ++ forms⟩

/-! ### Coins in blocks of one, three and one -/

/-- The scheme of `uneven_blocks.quod`, whose coins are drawn in blocks of one, three and one, with
two claims that their witnesses have, and one that its witness has not. No scheme of the library has
two blocks with unlike numbers of coins, or a block before the first message.

The prover says each coin again, so a proof is accepted at its own coins alone. Two of the coins are
Booleans, and each is another one at the second true claim than at the first: a verifier that takes
one value for granted refuses one of the two proofs. A proof says these coins at its bytes 1 and 9,
and the last coin, an `index<200>`, from its byte 10 on. An error where no claim is like the second,
where the proof of a true claim is refused, and where that of the false one is accepted.

The pairs are each claim with each proof; the first claim with its proof changed: the lowest bit of
each byte turned, one at a time, a byte more, a byte less, and no byte; and bytes that are no claim,
with the first proof: the modulus, the claim with a byte more, with a byte less, and none. -/
def unevenBlocks : Except String Tested := do
  let released ← Released.of "UnevenBlocks" UnevenBlocks.Line.scheme []
  let some ⟨_, a⟩ := QuodLibrary.catalogue.assembly released.whole.deployment.choices
      released.whole.deployment.capacity | throw "a deployment with no meaning"
  let I := a.model.interpretation
  let element := fun number : Nat => QuodLibrary.Arithmetic.naturalBytes 2 number
  let [type, _] := parametersAt released.text.relation released.naturals
    | throw "a relation of another shape"
  let value := fun number : Nat => match readValue I.formats 0 type (element number) with
    | some (read, []) => .ok (encode I.carrier type read)
    | _ => .error "no element"
  let said := fun claim known : Nat => do proved I released (← value claim) (← value known)
  let known ← said 50 50
  let some exchanged := (List.range 50).findSome? fun number =>
      (said number number).toOption.filter fun one =>
        [1, 9].all fun place => one.proof[place]? != known.proof[place]?
    | throw "no true claim has the other value of each Boolean coin"
  let other ← said 51 50
  unless known.accepted && exchanged.accepted do throw "a true claim has a proof that is refused"
  if other.accepted then throw "the proof of a false claim is accepted"
  let some last := (List.range 200).find? fun value => known.proof.drop 10 == saying value
    | throw "the last message is no coin of its type"
  let proofs := [("true-claim", known), ("true-claim-other-coins", exchanged),
    ("false-claim", other)]
  let changed := (List.range known.proof.length).map (turned known.proof)
  return ⟨released, proofs,
    [{ name := "index-too-large", claim := known.claim,
       proof := known.proof.take 10 ++ saying (last + 200) },
      { name := "claim-residue-too-large", claim := element (50 + 97), proof := known.proof,
        verdict := none }],
    proofs.flatMap (fun one => proofs.map fun two => (one.2.claim, two.2.proof)) ++
      (changed ++ lengths known.proof).map (known.claim, ·) ++
      (element 97 :: lengths known.claim).map (·, known.proof)⟩

/-! ### Openings that come after a later message -/

/-- The scheme of `late_openings.quod`, whose proof ends with three openings of two commitments. The
first check asks for one of four naturals, which is to be above the claim. Then the prover commits
to what each has over 128, and the second check asks for this and then for the natural, both at one
place. No scheme of the library opens more than one entry, or has a message after a check that asks.

An opening begins with its answer, and no two of the eight entries are alike. So the answers say
what is opened and at which two places. There are three proofs: at the first claim where the place
drawn first is the higher of the two, where it is the lower, and where the two are the same. An
error where the answers of a proof are not what the checks ask for, in the order in which they ask,
and where the openings of the first proof are not rejected in each other order.

A vector whose entries are alike has one opening for every place. So a proof of such vectors has the
right openings at any coins, and each check is seen to fail alone: the first one at a claim that is
the entry, and the second one where the second vector is that of another such proof. An error where
such a proof is not accepted at each claim that is tried.

The pairs are each claim with each proof; the first claim with its proof changed: the openings in
each other order, the first of them where its check stands, before the second commitment, and before
both, the lowest bit turned of one byte in five, a byte more, a byte less, and no byte; and bytes
that are no claim, with the first proof: the claim in a longer form, with a byte more, with a byte
less, and none. -/
def lateOpenings : Except String Tested := do
  let released ← Released.of "LateOpenings" LateOpenings.Line.scheme []
  let some ⟨_, a⟩ := QuodLibrary.catalogue.assembly released.whole.deployment.choices
      released.whole.deployment.capacity | throw "a deployment with no meaning"
  let places := List.range 4
  let vector := fun entry : Nat → Nat => Val.sequence (places.map (.nat ∘ entry)).toArray
  -- The proof of a claim, by what each entry has over 128, and its five messages.
  let said := fun (claim : Nat) (over : Nat → Nat) => do
    let one ← proved a.model.interpretation released (.nat claim)
      (.tuple [vector (128 + over ·), vector over])
    let .ok parts := Bytes.readWhole (Bytes.items Bytes.bytes 5) one.proof
      | throw "a proof of another form"
    return (one, parts)
  let claims := (List.range 32).map (200 + ·)
  let tried ← claims.mapM fun claim => do
    let (one, parts) ← said claim (112 + ·)
    let answers := (parts.drop 2).map fun opening => (Bytes.natural.run opening).toOption.map (·.1)
    let some (first, second) := (places.flatMap fun first => places.map (first, ·)).find?
        fun (first, second) => answers == [240 + first, 112 + second, 240 + second].map some
      | throw "the openings are not those that the checks ask for, in their order"
    return (one, parts, compare first second)
  let having := fun order : Ordering => match tried.find? (·.2.2 == order) with
    | some (one, parts, _) => .ok (one, parts)
    | none => .error "no claim has two places in such an order"
  let (falling, parts) ← having .gt
  let (rising, _) ← having .lt
  let (equal, _) ← having .eq
  let (alike, messages) ← said 200 fun _ => 116
  let (_, others) ← said 200 fun _ => 117
  let proofs := [("places-falling", falling), ("places-rising", rising), ("places-equal", equal),
    ("entries-alike", alike)]
  unless proofs.all (·.2.accepted) do throw "a true claim has a proof that is refused"
  let written := fun parts : List (List UInt8) => parts.flatMap Bytes.writeBytes
  unless claims.all fun claim => [messages, others].all fun parts =>
      released.verdict (Bytes.writeNatural claim) (written parts) == some true do
    throw "an opening is not right at each place where the entries are alike"
  -- The second vector is said by the second message and opened by the fourth.
  let mixed := (messages.zip others).zipIdx.map fun ((one, other), place) =>
    if place % 2 == 0 then one else other
  let [whole, rest, one, two, three] := parts | throw "a proof of another form"
  let ordered := fun openings => written (whole :: rest :: openings)
  let orders := [[one, three, two], [two, one, three], [two, three, one], [three, one, two],
    [three, two, one]].map ordered
  if orders.any (released.verdict falling.claim · != some false) then
    throw "the openings are accepted in another order"
  let beside := written [whole, one, rest, two, three]
  let changed := ((List.range falling.proof.length).filter (· % 5 == 0)).map (turned falling.proof)
  let refused : List Refused :=
    [{ name := "openings-by-commitment", claim := falling.claim,
        proof := ordered [one, three, two] },
      { name := "openings-by-place", claim := falling.claim, proof := ordered [two, three, one] },
      { name := "opening-beside-its-check", claim := falling.claim, proof := beside },
      { name := "answer-in-long-form", claim := falling.claim,
        proof := ordered [one, longer (two.take 1) ++ two.drop 1, three] },
      { name := "other-claim", claim := rising.claim, proof := falling.proof },
      { name := "first-check-fails", claim := Bytes.writeNatural 244, proof := alike.proof },
      { name := "second-check-fails", claim := alike.claim, proof := written mixed }]
  return ⟨released, proofs, refused,
    proofs.flatMap (fun one => proofs.map fun two => (one.2.claim, two.2.proof)) ++
      (orders ++ [beside, written [one, whole, rest, two, three]] ++ changed ++
        lengths falling.proof).map (falling.claim, ·) ++
      (longer falling.claim :: lengths falling.claim).map (·, falling.proof)⟩

/-! ### The files -/

/-- The instances of the release: of the repeated round the longest proof with the widest challenge,
a short one and the published one, the published equal ratio, the published opened entry, the
published equality of two logarithms, and the two schemes of these tests: the one whose blocks are
uneven and the one whose openings come after a later message. -/
def instances : Except String (List Tested) :=
  [repeatedRound 24 255, repeatedRound 4 15, repeatedRound 2 255, equalRatio, openedEntry,
    equalLogarithm, unevenBlocks, lateOpenings].mapM id

/-- The verdicts at an instance. An error where one of the three is missing. -/
def verdictLines (tested : Tested) : Except String (List String) := do
  let verdicts := tested.pairs.map fun (claim, proof) =>
    (claim, proof, tested.released.verdict claim proof)
  for one in [some true, some false, none] do
    unless verdicts.any (·.2.2 == one) do throw "a verdict is missing at an instance"
  return verdicts.flatMap fun (claim, proof, verdict) =>
    [s!"instance {digestText tested.released.whole.digest}", s!"claim {hex claim}",
      s!"proof {hex proof}", "verdict " ++ match verdict with
        | some true => "accepted" | some false => "rejected" | none => "none"]

/-- The items of a release, each once. An error where the library does not have a unit of one of its
instances. -/
def items (released : List Released) : Except String (List String) := do
  let items ← released.mapM fun one => match one.whole.items QuodLibrary.records with
    | some items => .ok (items ++ one.prover.inputs)
    | none => .error s!"{one.name}: the library does not have a unit of the instance"
  return items.flatten.eraseDups.map hex

/-- The lines of theorems that speak of an instance, each under a name that no theorem has. -/
def theorems (released : Released) : List String :=
  let digest := digestText released.whole.digest
  [s!"sound Cases.{released.name}.sound {digest}",
    s!"complete Cases.{released.name}.complete {digest} {digestText released.prover.number}"]

/-- Write the files to a folder. -/
def write (folder : System.FilePath) : IO Unit := do
  let deployments ← IO.ofExcept deployments
  let instances ← IO.ofExcept instances
  let release := folder / "release"
  IO.FS.createDirAll release
  ReaderCases.writeLines (folder / "units.txt") (QuodLibrary.records.map unitLine)
  ReaderCases.writeLines (folder / "names.txt")
    (HashRule.functions.map fun (name, function) => s!"{keyName name} {function.most}")
  ReaderCases.writeLines (folder / "answers.txt")
    ((byArguments ++ byReply).flatMap fun (name, declaration) => answerCase name declaration)
  ReaderCases.writeLines (folder / "deployments.txt")
    (deployments.flatMap fun (name, deployment) => deploymentCase name deployment)
  ReaderCases.writeLines (folder / "declarations.txt")
    ((← IO.ofExcept (declarations deployments)).map hex)
  ReaderCases.writeLines (release / "items.txt")
    (← IO.ofExcept (items (instances.map (·.released))))
  ReaderCases.writeLines (release / "theorems.txt") (instances.flatMap (theorems ·.released))
  ReaderCases.writeLines (folder / "instances.txt")
    (instances.flatMap (·.proofs.flatMap (·.2.lines)))
  ReaderCases.writeLines (folder / "verdicts.txt")
    (← IO.ofExcept (instances.mapM verdictLines)).flatten

end

end QuodSchemesTests.Support.ReleaseCases
