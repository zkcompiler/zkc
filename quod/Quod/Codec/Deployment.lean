module

public import Quod.Codec.Digest
public import Quod.Codec.Vocabulary
public import Quod.Datum.Deployment

/-!
# The canonical bytes of a deployment, its digests and its closing

The records of a deployment as bytes: a constructor as its tag, then its fields in order; a
structure as its fields in order; a list as its count, then its items; a digest as its 32 bytes.
Each is read back from its bytes (`ClosedDeployment.read_write` and the laws before it).

**The digest of a record** (`recordDigest`) is the SHA-256 of the version of the form, a byte that
says what follows, and the bytes. The byte goes on from those of the parts of code
(`Quod.Codec.Digest`): 4 is an instance (`Quod.Codec.Instance`) and 5 is what a unit declares. The
kernel computes the digest as a number from the packed bytes, compiled code from the bytes, and the
two are the same (`recordDigest_eq`).

**Closing** a deployment (`DeploymentChoices.close`) writes out what follows from an author's
choices at a list of records and a capacity: the pin of each use. It refuses keys out of order, a
unit that the records do not have, a use that does not answer what its unit leaves open, and
arguments that the unit does not take. A closed deployment is checked by closing its choices again
(`ClosedDeployment.closed`).
-/

namespace Quod.Datum

open Bytes

/-! ## A digest as a number -/

@[expose] public section

/-- The last `count` bytes of a natural, the first highest. -/
def lastBytes : (count : Nat) → Nat → List UInt8
  | 0, _ => []
  | count + 1, value => (value / 256 ^ count % 256).toUInt8 :: lastBytes count value

/-- The bytes of a digest that is given as a number: its 32 bytes, with no length. -/
def DigestNumber.write (digest : DigestNumber) : List UInt8 := lastBytes 32 digest.val

end

public section

theorem length_lastBytes (count value : Nat) : (lastBytes count value).length = count := by
  induction count with
  | zero => rfl
  | succ count ih => rw [lastBytes, List.length_cons, ih]

theorem number_lastBytes (count value : Nat) :
    number (lastBytes count value) = value % 256 ^ count := by
  induction count with
  | zero => simp [lastBytes, Nat.mod_one]
  | succ count ih =>
    rw [lastBytes, number_cons, ih, length_lastBytes, Nat.toUInt8_eq, UInt8.toNat_ofNat',
      Nat.mod_mod, Nat.pow_succ, Nat.mod_mul]
    rw [Nat.mul_comm, Nat.add_comm]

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

theorem DigestNumber.read_write : ReadsBack DigestNumber.read DigestNumber.write := by
  intro digest rest
  simp only [DigestNumber.read, DigestNumber.write, StateT.run_bind,
    fixed_write _ rest (length_lastBytes 32 digest.val), ok_bind]
  have same : number (lastBytes 32 digest.val) = digest.val := by
    rw [number_lastBytes]
    exact Nat.mod_eq_of_lt digest.isLt
  exact congrArg Except.ok (congrArg (·, rest) (Fin.ext same))

end

/-! ## The bytes -/

@[expose] public section

/-- The canonical bytes of the name of a unit. -/
def UnitName.write (name : UnitName) : List UInt8 := name.key.write ++ writeNatural name.version

/-- The canonical bytes of what answers something that a unit leaves open. -/
def Implementation.write : Implementation → List UInt8
  | .named function => writeNatural 0 ++ function.write

/-- The canonical bytes of a use. -/
def UnitUse.write (use : UnitUse) : List UInt8 :=
  use.key.write ++ use.unit.write ++ writeList writeNatural use.arguments ++
    writeList Implementation.write use.implementations

/-- The canonical bytes of how a proof is carried. -/
def Carrier.write : Carrier → List UInt8
  | .transcript => writeNatural 0
  | .channel => writeNatural 1
  | .line purpose transport => writeNatural 2 ++ writeBytes purpose ++ transport.write

/-- The canonical bytes of what an author chooses. -/
def DeploymentChoices.write (choices : DeploymentChoices) : List UInt8 :=
  writeNatural choices.format ++ choices.carrier.write ++ writeList UnitUse.write choices.uses

/-- The canonical bytes of a pin. -/
def Pin.write (pin : Pin) : List UInt8 :=
  DigestNumber.write pin.declarations ++ writeNatural pin.meaning

/-- **The canonical bytes of a closed deployment.** -/
def ClosedDeployment.write (deployment : ClosedDeployment) : List UInt8 :=
  deployment.choices.write ++ writeNatural deployment.capacity ++
    writeList Pin.write deployment.pins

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
  return ⟨format, carrier, ← list UnitUse.read⟩

/-- A pin. -/
def Pin.read : Reader Pin := do
  let declarations ← DigestNumber.read
  return ⟨declarations, ← natural⟩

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
  simp [UnitName.read, UnitName.write, StateT.run_bind, Key.read_write, natural_write, ok_bind]
  rfl

theorem Implementation.write_ne_nil (implementation : Implementation) :
    implementation.write ≠ [] := by
  cases implementation
  simp [Implementation.write, writeNatural_ne_nil]

theorem Implementation.read_write : ReadsBack Implementation.read Implementation.write := by
  intro implementation rest
  cases implementation
  simp [Implementation.read, Implementation.write, StateT.run_bind, StateT.run_map,
    Key.read_write, natural_write, ok_bind, map_ok]

theorem UnitUse.write_ne_nil (use : UnitUse) : use.write ≠ [] := by
  simp [UnitUse.write, UnitName.write, writeNatural_ne_nil]

theorem UnitUse.read_write : ReadsBack UnitUse.read UnitUse.write := by
  intro use rest
  simp [UnitUse.read, UnitUse.write, StateT.run_bind, Key.read_write, UnitName.read_write, ok_bind,
    list_readsBack natural_readsBack writeNatural_ne_nil,
    list_readsBack Implementation.read_write Implementation.write_ne_nil]
  rfl

theorem Carrier.read_write : ReadsBack Carrier.read Carrier.write := by
  intro carrier rest
  cases carrier <;> simp [Carrier.read, Carrier.write, StateT.run_bind, natural_write, bytes_write,
    UnitUse.read_write, ok_bind] <;> rfl

theorem DeploymentChoices.read_write :
    ReadsBack DeploymentChoices.read DeploymentChoices.write := by
  intro choices rest
  simp [DeploymentChoices.read, DeploymentChoices.write, StateT.run_bind, natural_write,
    Carrier.read_write, list_readsBack UnitUse.read_write UnitUse.write_ne_nil, ok_bind]
  rfl

theorem Pin.write_ne_nil (pin : Pin) : pin.write ≠ [] := by
  simp [Pin.write, writeNatural_ne_nil]

theorem Pin.read_write : ReadsBack Pin.read Pin.write := by
  intro pin rest
  simp [Pin.read, Pin.write, StateT.run_bind, DigestNumber.read_write, natural_write, ok_bind]
  rfl

theorem ClosedDeployment.read_write : ReadsBack ClosedDeployment.read ClosedDeployment.write := by
  intro deployment rest
  simp [ClosedDeployment.read, ClosedDeployment.write, StateT.run_bind, natural_write,
    DeploymentChoices.read_write, list_readsBack Pin.read_write Pin.write_ne_nil, ok_bind]
  rfl

theorem ClosedDeployment.write_injective : Function.Injective ClosedDeployment.write :=
  ClosedDeployment.read_write.injective

end

/-! ## The digest of a record -/

@[expose] public section

/-- The digest of the bytes of a record, by the byte that says what they are, as compiled code
computes it. -/
def recordDigestCompiled (kind : UInt8) (bytes : List UInt8) : DigestNumber :=
  (Digest.ofBytes (partInput kind bytes)).toNumber

/-- **The digest of the bytes of a record**, by the byte that says what they are, as the kernel
computes it. -/
noncomputable def recordDigest (kind : UInt8) (bytes : List UInt8) : DigestNumber :=
  ⟨Sha256.packed (.of (partInput kind bytes)), by
    rw [← Digest.number_ofBytes]
    exact Digest.number_lt _⟩

end

public section

/-- The kernel and compiled code compute one digest. -/
@[csimp] theorem recordDigest_eq : @recordDigest = @recordDigestCompiled := by
  funext kind bytes
  exact Fin.ext (Digest.number_ofBytes _).symm

theorem Digest.toNumber_injective : Function.Injective Digest.toNumber := fun _ _ same =>
  Digest.number_injective (congrArg Fin.val same)

/-- Two records of one kind with one digest have the same bytes, or what was hashed for the two
collides. -/
theorem recordDigest_eq_or_collide {kind : UInt8} {first second : List UInt8}
    (same : recordDigest kind first = recordDigest kind second) :
    first = second ∨ Sha256.Collide (partInput kind first) (partInput kind second) := by
  rw [recordDigest_eq] at same
  exact (Digest.eq_or_collide (Digest.toNumber_injective same)).imp_left
    fun equal => partInput_injective kind equal

end

/-! ## Closing -/

@[expose] public section

/-- The canonical bytes of what a unit declares: its own declarations, and the fragment that they
are written over. -/
def UnitData.writeDeclarations (data : UnitData) : List UInt8 :=
  data.owned.write ++ data.fragment.write

/-- The digest of what a unit declares. -/
def UnitData.digest (data : UnitData) : DigestNumber := recordDigest 5 data.writeDeclarations

/-- The pin of a use at a list of records and a capacity: none where the records do not have its
unit, where it does not fit the record (as the transport of a line, or as another use), and where
the unit does not take its arguments. -/
def UnitUse.pin (records : List UnitRecord) (capacity : Nat) (transport : Bool) (use : UnitUse) :
    Option Pin :=
  (UnitRecord.find? records use.unit).bind fun record =>
    if use.fits record transport then
      (record.declares use.key use.arguments capacity).map fun data => ⟨data.digest, record.meaning⟩
    else none

/-- **Closing an author's choices** at a list of records and a capacity: the pin of each use
written out. -/
def DeploymentChoices.close (choices : DeploymentChoices) (records : List UnitRecord)
    (capacity : Nat) : Option ClosedDeployment :=
  if choices.ordered then
    (choices.carrier.transport?.toList.mapM (UnitUse.pin records capacity true)).bind fun first =>
      (choices.uses.mapM (UnitUse.pin records capacity false)).map fun rest =>
        ⟨choices, capacity, first ++ rest⟩
  else none

/-- **Whether a deployment is closed** at a list of records: it is what closing its choices at its
capacity gives. -/
def ClosedDeployment.closed (records : List UnitRecord) (deployment : ClosedDeployment) : Bool :=
  deployment.choices.close records deployment.capacity == some deployment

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

/-- What closing gives is closed. -/
theorem DeploymentChoices.closed_of_close {choices : DeploymentChoices} {records : List UnitRecord}
    {capacity : Nat} {deployment : ClosedDeployment}
    (closes : choices.close records capacity = some deployment) :
    deployment.closed records = true := by
  have parts : deployment.choices = choices ∧ deployment.capacity = capacity := by
    unfold DeploymentChoices.close at closes
    split at closes
    · obtain ⟨first, -, rest⟩ := Option.bind_eq_some_iff.mp closes
      obtain ⟨others, -, rfl⟩ := Option.map_eq_some_iff.mp rest
      exact ⟨rfl, rfl⟩
    · cases closes
  rw [ClosedDeployment.closed, parts.1, parts.2, closes]
  exact beq_self_eq_true _

end

end Quod.Datum
