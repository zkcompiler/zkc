module

public import Quod.Codec.Digest
public import Quod.Codec.Vocabulary
public import Quod.Datum.Deployment
public import Quod.Datum.Joined
import Quod.Bytes.Digest.Laws

/-!
# The canonical bytes of a deployment, its digests and its closing

The records of a deployment as bytes: a constructor as its tag, then its fields in order; a
structure as its fields in order; a list as its count, then its items; a digest as its 32 bytes.
Each is read back from its bytes (`ClosedDeployment.read_write` and the laws before it).

**The digest of a record** (`recordDigest`) is the SHA-256 of the version of the form, a byte that
says what follows, and the bytes. The byte goes on from those of the parts of code
(`Quod.Codec.Digest`): 4 is an instance and 6 a run of one (`Quod.Codec.Instance`), and 5 is what a
unit declares. The kernel computes the digest as a number from the packed bytes, compiled code from
the bytes, and the two are the same (`recordDigest_eq`).

**Closing** a deployment (`DeploymentChoices.close`) writes out what follows from an author's
choices at a list of records and a capacity: the pin of each use. It refuses:

- a profile of formats that is not known, keys out of order, two uses under one key, and a use under
  the empty key;
- a unit that the records do not have, a use where its unit has another part, one that does not
  answer what its unit leaves open, and arguments that the unit does not take;
- uses whose units do not stand together (`UnitData.together`): what they declare together is no
  vocabulary, as where two declare one key; two are declared under one name; or one does not fit
  what they declare together (`UnitData.fits`), as it is written over what is no vocabulary, over
  something that no unit of the deployment declares and no commitment of it holds in the same words,
  or over less than it declares or that in another order;
- a unit that declares a kind, since the kinds of a deployment are those that its commitments hold,
  and two classes of queries that would be counted under one name.

A closed deployment is checked by closing its choices again (`ClosedDeployment.closed`). The digests
in its pins are of what its units declare and of what they mean. The first are of bytes that the
records give (`ClosedDeployment.items`), so whoever holds these bytes knows by the deployment alone
what a program may take from its units, and asks no list of units.

**What closing does not look at.** It takes the capacity as it is given: where a block of the
verifier has more coins the verifier rejects, and a scheme is not admitted there
(`Demonstrandum.CheckedScheme.admitted`). It takes the name of a function as it is written, since no
name is known here: what is published of an instance asks that the functions which a deployment
names answer every operation that its units declare (`Demonstrandum.HashRule.answerAll`), and
whoever runs the verifier refuses a name that they do not know. Whether the uses make a model
together is a question to the meanings of their units (`Demonstrandum.Catalogue.assembly`).
-/

namespace Quod.Datum

open Bytes

/-! ## A digest as a number -/

@[expose] public section

/-- The pieces of a digest that is given as a number: its 32 bytes, with no length. -/
def DigestNumber.pieces (digest : DigestNumber) : Pieces := .last 32 digest.val

/-- The bytes of a digest that is given as a number: its 32 bytes, with no length. -/
abbrev DigestNumber.write (digest : DigestNumber) : List UInt8 :=
  (DigestNumber.pieces digest).write

end

public section

theorem Digest.number_lt (digest : Digest) : digest.number < 2 ^ 256 := by
  have := Bytes.number_lt digest.write
  rw [Digest.length_write] at this
  exact this

end

@[expose] public section

/-- A digest as a number. -/
def Digest.toNumber (digest : Digest) : DigestNumber := ⟨digest.number, digest.number_lt⟩

/-- A digest that is given as a number. -/
def DigestNumber.read : Reader DigestNumber := do
  let ⟨bytes, long⟩ ← fixed 32
  return ⟨number bytes, by have := number_lt bytes; rw [long] at this; exact this⟩

end

public section

theorem DigestNumber.write_ne_nil (digest : DigestNumber) : DigestNumber.write digest ≠ [] :=
  List.ne_nil_of_length_eq_add_one (length_lastBytes 32 digest.val)

/-- **The number of a digest is written as the bytes of the digest.** -/
theorem Digest.write_toNumber (digest : Digest) :
    DigestNumber.write digest.toNumber = digest.write := lastBytes_number digest

theorem DigestNumber.read_write : ReadsBack DigestNumber.read DigestNumber.write := by
  intro digest rest
  simp only [DigestNumber.read, DigestNumber.write, DigestNumber.pieces, Pieces.writes,
    StateT.run_bind, fixed_write _ rest (length_lastBytes 32 digest.val), ok_bind]
  have same : number (lastBytes 32 digest.val) = digest.val := by
    rw [number_lastBytes]
    exact Nat.mod_eq_of_lt digest.isLt
  exact congrArg Except.ok (congrArg (·, rest) (Fin.ext same))

end

/-! ## The bytes -/

@[expose] public section

/-- The pieces of the name of a unit. -/
def UnitName.pieces (name : UnitName) : Pieces := name.key.pieces ++ .natural name.version

/-- The canonical bytes of the name of a unit. -/
abbrev UnitName.write (name : UnitName) : List UInt8 := name.pieces.write

/-- The pieces of what answers something that a unit leaves open. -/
def Implementation.pieces : Implementation → Pieces
  | .named function => .natural 0 ++ function.pieces

/-- The canonical bytes of what answers something that a unit leaves open. -/
abbrev Implementation.write (implementation : Implementation) : List UInt8 :=
  implementation.pieces.write

/-- The pieces of a use. -/
def UnitUse.pieces (use : UnitUse) : Pieces :=
  use.key.pieces ++ use.unit.pieces ++ .listOf .natural use.arguments ++
    .listOf Implementation.pieces use.implementations

/-- The canonical bytes of a use. -/
abbrev UnitUse.write (use : UnitUse) : List UInt8 := use.pieces.write

/-- The pieces of a commitment: the kind that it serves, whose key is the key of the use, and then
the use without its key. -/
def CommitmentUse.pieces (commitment : CommitmentUse) : Pieces :=
  commitment.kind.pieces ++ commitment.unit.pieces ++ .listOf .natural commitment.arguments ++
    .listOf Implementation.pieces commitment.implementations

/-- The canonical bytes of a commitment. -/
abbrev CommitmentUse.write (commitment : CommitmentUse) : List UInt8 := commitment.pieces.write

/-- The pieces of how a proof is carried. -/
def Carrier.pieces : Carrier → Pieces
  | .transcript => .natural 0
  | .channel => .natural 1
  | .line purpose transport => .natural 2 ++ .bytes purpose ++ transport.pieces

/-- The canonical bytes of how a proof is carried. -/
abbrev Carrier.write (carrier : Carrier) : List UInt8 := carrier.pieces.write

/-- The pieces of what an author chooses. -/
def DeploymentChoices.pieces (choices : DeploymentChoices) : Pieces :=
  .natural choices.format ++ choices.carrier.pieces ++
    .listOf CommitmentUse.pieces choices.commitments ++ .listOf UnitUse.pieces choices.uses

/-- The canonical bytes of what an author chooses. -/
abbrev DeploymentChoices.write (choices : DeploymentChoices) : List UInt8 := choices.pieces.write

/-- The pieces of a pin. -/
def Pin.pieces (pin : Pin) : Pieces :=
  DigestNumber.pieces pin.declarations ++ DigestNumber.pieces pin.meaning

/-- The canonical bytes of a pin. -/
abbrev Pin.write (pin : Pin) : List UInt8 := pin.pieces.write

/-- The pieces of a closed deployment. -/
def ClosedDeployment.pieces (deployment : ClosedDeployment) : Pieces :=
  deployment.choices.pieces ++ .natural deployment.capacity ++ .listOf Pin.pieces deployment.pins

/-- **The canonical bytes of a closed deployment.** -/
abbrev ClosedDeployment.write (deployment : ClosedDeployment) : List UInt8 :=
  deployment.pieces.write

/-- The name of a unit. -/
def UnitName.read : Reader UnitName := do
  let key ← Key.read
  return ⟨key, ← natural⟩

/-- What answers something that a unit leaves open. -/
def Implementation.read : Reader Implementation := do
  match ← natural with
  | 0 => .named <$> Key.read
  | tag => throw (.unknownTag "implementation" tag)

/-- A use. -/
def UnitUse.read : Reader UnitUse := do
  let key ← Key.read
  let unit ← UnitName.read
  let arguments ← list natural
  return ⟨key, unit, arguments, ← list Implementation.read⟩

/-- A commitment. -/
def CommitmentUse.read : Reader CommitmentUse := do
  let kind ← KindDecl.readKind
  let unit ← UnitName.read
  let arguments ← list natural
  return ⟨kind, unit, arguments, ← list Implementation.read⟩

/-- How a proof is carried. -/
def Carrier.read : Reader Carrier := do
  match ← natural with
  | 0 => return .transcript
  | 1 => return .channel
  | 2 => do
    let purpose ← bytes
    return .line purpose (← UnitUse.read)
  | tag => throw (.unknownTag "carrier of a proof" tag)

/-- What an author chooses. -/
def DeploymentChoices.read : Reader DeploymentChoices := do
  let format ← natural
  let carrier ← Carrier.read
  let commitments ← list CommitmentUse.read
  return ⟨format, carrier, commitments, ← list UnitUse.read⟩

/-- A pin. -/
def Pin.read : Reader Pin := do
  let declarations ← DigestNumber.read
  return ⟨declarations, ← DigestNumber.read⟩

/-- A closed deployment. -/
def ClosedDeployment.read : Reader ClosedDeployment := do
  let choices ← DeploymentChoices.read
  let capacity ← natural
  return ⟨choices, capacity, ← list Pin.read⟩

end

/-! ## The bytes read back -/

public section

theorem UnitName.read_write : ReadsBack UnitName.read UnitName.write := by
  intro name rest
  simp [UnitName.read, UnitName.write, UnitName.pieces, Pieces.writes, StateT.run_bind,
    Key.read_write, natural_write, ok_bind]
  rfl

theorem Implementation.write_ne_nil (implementation : Implementation) :
    implementation.write ≠ [] := by
  cases implementation
  simp [Implementation.write, Implementation.pieces, Pieces.writes, writeNatural_ne_nil]

theorem Implementation.read_write : ReadsBack Implementation.read Implementation.write := by
  intro implementation rest
  cases implementation
  simp [Implementation.read, Implementation.write, Implementation.pieces, Pieces.writes,
    StateT.run_bind, StateT.run_map, Key.read_write, natural_write, ok_bind, map_ok]

theorem UnitUse.write_ne_nil (use : UnitUse) : use.write ≠ [] := by
  simp [UnitUse.write, UnitUse.pieces, UnitName.pieces, Pieces.writes, writeNatural_ne_nil]

theorem UnitUse.read_write : ReadsBack UnitUse.read UnitUse.write := by
  intro use rest
  simp [UnitUse.read, UnitUse.write, UnitUse.pieces, Pieces.writes, StateT.run_bind, Key.read_write,
    UnitName.read_write, ok_bind, list_readsBack natural_readsBack writeNatural_ne_nil,
    list_readsBack Implementation.read_write Implementation.write_ne_nil]
  rfl

theorem CommitmentUse.write_ne_nil (commitment : CommitmentUse) : commitment.write ≠ [] := by
  simp [CommitmentUse.write, CommitmentUse.pieces, UnitName.pieces, Pieces.writes,
    writeNatural_ne_nil]

theorem CommitmentUse.read_write : ReadsBack CommitmentUse.read CommitmentUse.write := by
  intro commitment rest
  simp [CommitmentUse.read, CommitmentUse.write, CommitmentUse.pieces, Pieces.writes,
    StateT.run_bind, KindDecl.read_write, UnitName.read_write, ok_bind,
    list_readsBack natural_readsBack writeNatural_ne_nil,
    list_readsBack Implementation.read_write Implementation.write_ne_nil]
  rfl

theorem Carrier.read_write : ReadsBack Carrier.read Carrier.write := by
  intro carrier rest
  cases carrier <;> simp [Carrier.read, Carrier.write, Carrier.pieces, Pieces.writes,
    StateT.run_bind, natural_write, bytes_write, UnitUse.read_write, ok_bind] <;> rfl

theorem DeploymentChoices.read_write :
    ReadsBack DeploymentChoices.read DeploymentChoices.write := by
  intro choices rest
  simp [DeploymentChoices.read, DeploymentChoices.write, DeploymentChoices.pieces, Pieces.writes,
    StateT.run_bind, natural_write, Carrier.read_write,
    list_readsBack CommitmentUse.read_write CommitmentUse.write_ne_nil,
    list_readsBack UnitUse.read_write UnitUse.write_ne_nil, ok_bind]
  rfl

theorem Pin.write_ne_nil (pin : Pin) : pin.write ≠ [] := by
  simp [Pin.write, Pin.pieces, Pieces.writes, DigestNumber.write_ne_nil]

theorem Pin.read_write : ReadsBack Pin.read Pin.write := by
  intro pin rest
  simp [Pin.read, Pin.write, Pin.pieces, Pieces.writes, StateT.run_bind, DigestNumber.read_write,
    ok_bind]
  rfl

theorem ClosedDeployment.read_write : ReadsBack ClosedDeployment.read ClosedDeployment.write := by
  intro deployment rest
  simp [ClosedDeployment.read, ClosedDeployment.write, ClosedDeployment.pieces, Pieces.writes,
    StateT.run_bind, natural_write, DeploymentChoices.read_write,
    list_readsBack Pin.read_write Pin.write_ne_nil, ok_bind]
  rfl

theorem ClosedDeployment.write_injective : Function.Injective ClosedDeployment.write :=
  ClosedDeployment.read_write.injective

end

/-! ## The digest of a record -/

@[expose] public section

/-- The digest of a record by its pieces and by the byte that says what they are, as compiled code
computes it. -/
def recordDigestCompiled (kind : UInt8) (record : Pieces) : DigestNumber :=
  (Digest.ofBytes (partInput kind record.write)).toNumber

/-- **The digest of a record** by its pieces and by the byte that says what they are, as the kernel
computes it. -/
noncomputable def recordDigest (kind : UInt8) (record : Pieces) : DigestNumber :=
  ⟨partNumber kind record, by rw [partNumber_eq]; exact Digest.number_lt _⟩

end

public section

/-- The kernel and compiled code compute one digest. -/
@[csimp] theorem recordDigest_eq : @recordDigest = @recordDigestCompiled := by
  funext kind record
  exact Fin.ext (partNumber_eq kind record)

/-- The digest of a record is of its bytes: pieces with the same bytes have one digest. -/
theorem recordDigest_congr (kind : UInt8) {first second : Pieces}
    (same : first.write = second.write) : recordDigest kind first = recordDigest kind second := by
  rw [recordDigest_eq, recordDigestCompiled, recordDigestCompiled, same]

/-- The digest of a record is written as the 32 bytes that SHA-256 gives of the version of the form,
the byte that says what follows, and the bytes. -/
theorem write_recordDigest (kind : UInt8) (record : Pieces) :
    DigestNumber.write (recordDigest kind record) =
      (Digest.ofBytes (partInput kind record.write)).write := by
  rw [recordDigest_eq]
  exact Digest.write_toNumber _

theorem Digest.toNumber_injective : Function.Injective Digest.toNumber := fun _ _ same =>
  Digest.number_injective (congrArg Fin.val same)

/-- Two records of one kind with one digest have the same bytes, or what was hashed for the two
collides. -/
theorem recordDigest_eq_or_collide {kind : UInt8} {first second : Pieces}
    (same : recordDigest kind first = recordDigest kind second) :
    first.write = second.write ∨
      Sha256.Collide (partInput kind first.write) (partInput kind second.write) := by
  rw [recordDigest_eq] at same
  exact (Digest.eq_or_collide (Digest.toNumber_injective same)).imp_left
    fun equal => partInput_injective kind equal

end

/-! ## Closing -/

@[expose] public section

/-- The pieces of what a unit declares: its own declarations, and the fragment that they are
written over. -/
def UnitData.declarationPieces (data : UnitData) : Pieces :=
  data.owned.pieces ++ data.fragment.pieces

/-- The canonical bytes of what a unit declares. -/
abbrev UnitData.writeDeclarations (data : UnitData) : List UInt8 := data.declarationPieces.write

/-- The digest of what a unit declares. -/
def UnitData.digest (data : UnitData) : DigestNumber := recordDigest 5 data.declarationPieces

/-- **Closing an author's choices** at a list of records and a capacity: the pin of each use
written out. -/
def DeploymentChoices.close (choices : DeploymentChoices) (records : List UnitRecord)
    (capacity : Nat) : Option ClosedDeployment :=
  if formats.contains choices.format && choices.ordered then
    (choices.found records capacity).bind fun found =>
      if UnitData.together choices.kinds (found.map (·.2)) &&
          decide (choices.counted (found.map (·.1))).Nodup then
        some ⟨choices, capacity, found.map fun (record, data) => ⟨data.digest, record.meaning⟩⟩
      else none
  else none

/-- **Whether a deployment is closed** at a list of records: it is what closing its choices at its
capacity gives. -/
def ClosedDeployment.closed (records : List UnitRecord) (deployment : ClosedDeployment) : Bool :=
  deployment.choices.close records deployment.capacity == some deployment

/-- **What is hashed of the declarations of a deployment's units**, at a list of records: for each
use, in the order of the pins, what its unit declares there. None where the records do not have a
unit, a use does not fit its unit, or a unit does not take the arguments. -/
def ClosedDeployment.items (deployment : ClosedDeployment) (records : List UnitRecord) :
    Option (List (List UInt8)) :=
  (deployment.choices.found records deployment.capacity).map fun found =>
    found.map fun (_, data) => partInput 5 data.writeDeclarations

end

public section

/-- Two declarations with one digest are the same, or what was hashed for the two collides. -/
theorem UnitData.eq_or_collide {first second : UnitData} (same : first.digest = second.digest) :
    (first.owned = second.owned ∧ first.fragment = second.fragment) ∨
      Sha256.Collide (partInput 5 first.writeDeclarations)
        (partInput 5 second.writeDeclarations) := by
  refine (recordDigest_eq_or_collide same).imp_left fun equal => ?_
  have front := Vocabulary.read_write first.owned first.fragment.write
  rw [show first.owned.write ++ first.fragment.write = second.owned.write ++ second.fragment.write
    from equal, Vocabulary.read_write second.owned] at front
  have both := Prod.mk.inj (Except.ok.inj front)
  exact ⟨both.1.symm, Vocabulary.read_write.injective both.2.symm⟩

/-- What closing gives: the choices and the capacity, with the pin of each use at what the records
give of it. -/
theorem DeploymentChoices.found_of_close {choices : DeploymentChoices} {records : List UnitRecord}
    {capacity : Nat} {deployment : ClosedDeployment}
    (closes : choices.close records capacity = some deployment) :
    ∃ found, choices.found records capacity = some found ∧ deployment =
      ⟨choices, capacity, found.map fun (record, data) => ⟨data.digest, record.meaning⟩⟩ := by
  unfold DeploymentChoices.close at closes
  split at closes
  · obtain ⟨found, here, rest⟩ := Option.bind_eq_some_iff.mp closes
    split at rest
    · exact ⟨found, here, (Option.some.inj rest).symm⟩
    · cases rest
  · cases closes

/-- What closing gives is closed. -/
theorem DeploymentChoices.closed_of_close {choices : DeploymentChoices} {records : List UnitRecord}
    {capacity : Nat} {deployment : ClosedDeployment}
    (closes : choices.close records capacity = some deployment) :
    deployment.closed records = true := by
  obtain ⟨_, -, rfl⟩ := DeploymentChoices.found_of_close closes
  rw [ClosedDeployment.closed, closes]
  exact beq_self_eq_true _

/-- **A closed deployment has its items**, and their digests are the first of its pins, one by one
in their order. -/
theorem ClosedDeployment.items_of_closed {records : List UnitRecord}
    {deployment : ClosedDeployment} (closed : deployment.closed records = true) :
    ∃ items, deployment.items records = some items ∧
      items.map (fun item => (Digest.ofBytes item).toNumber) =
        deployment.pins.map (·.declarations) := by
  obtain ⟨found, here, whole⟩ := DeploymentChoices.found_of_close (eq_of_beq closed)
  refine ⟨_, congrArg (Option.map _) here, ?_⟩
  rw [congrArg ClosedDeployment.pins whole, List.map_map, List.map_map]
  exact List.map_congr_left fun one _ =>
    (congrFun (congrFun recordDigest_eq 5) one.2.declarationPieces).symm

end

end Quod.Datum
