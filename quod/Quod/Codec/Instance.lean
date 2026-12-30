module

public import Quod.Codec.Deployment
public import Quod.Datum.Instance

/-!
# The digest of an instance

An instance is hashed as a record (`InstanceRecord`): the number of its language, its closed
deployment, its naturals, and its verifier by the digest of the code (`Quod.Codec.Digest`). The
record has canonical bytes and is read back from them (`InstanceRecord.read_write`), so whoever
holds the bytes of a record and the code of its verifier computes the digest with no Lean.

**The digest names the instance** (`Instance.digest`): two instances with one digest are the same,
or two different sequences of bytes among those that were hashed for them have one SHA-256
(`Instance.eq_or_collide`).

**What someone needs of an instance to run its verifier** (`Instance.items`) is what is hashed for
its digest, and with it what is hashed of the declarations of its units, whose digests stand in the
pins of its deployment. What the units mean is not there: a meaning is a definition in Lean.

**The tag of a run** (`runTag`) is what a verifier is run with beside a claim and a proof: the
digest of the instance's digest and of what the setup of the scheme gave. A line holds the tag after
its root, so each coin depends on it. No published statement names a tag, since a game lets the
player choose it. The verdict of an instance (`Quod.Datum.Instance.verdict`, in `Demonstrandum`) is
at the tag of a run whose setup gave nothing, and whoever runs a verifier gives it the tag. A scheme
with no setup and a setup that gave no bytes have one tag.
-/

namespace Quod.Datum

open Bytes

@[expose] public section

/-- The digest of code in hand as a number, as compiled code computes it. -/
def Resolved.numberCompiled (code : Resolved) : DigestNumber := code.digest.toNumber

/-- The digest of code in hand as a number, as the kernel computes it. -/
noncomputable def Resolved.number (code : Resolved) : DigestNumber :=
  ⟨code.digestNumber, by rw [← code.number_digest]; exact Digest.number_lt _⟩

/-- An instance with its verifier by digest: what is hashed. -/
structure InstanceRecord where
  language : Nat
  deployment : ClosedDeployment
  naturals : List Nat
  verifier : DigestNumber
  deriving DecidableEq

/-- The pieces of the record of an instance. -/
def InstanceRecord.pieces (record : InstanceRecord) : Pieces :=
  .natural record.language ++ record.deployment.pieces ++ .listOf .natural record.naturals ++
    DigestNumber.pieces record.verifier

/-- The canonical bytes of the record of an instance. -/
abbrev InstanceRecord.write (record : InstanceRecord) : List UInt8 := record.pieces.write

/-- The record of an instance. -/
def InstanceRecord.read : Reader InstanceRecord := do
  let language ← natural
  let deployment ← ClosedDeployment.read
  let naturals ← list natural
  return ⟨language, deployment, naturals, ← DigestNumber.read⟩

/-- The digest of a record of an instance. -/
def InstanceRecord.digest (record : InstanceRecord) : DigestNumber := recordDigest 4 record.pieces

end

public section

/-- The kernel and compiled code compute one digest of code. -/
@[csimp] theorem Resolved.number_eq : @Resolved.number = @Resolved.numberCompiled := by
  funext code
  exact Fin.ext code.number_digest.symm

theorem InstanceRecord.read_write : ReadsBack InstanceRecord.read InstanceRecord.write := by
  intro record rest
  simp [InstanceRecord.read, InstanceRecord.write, InstanceRecord.pieces, Pieces.writes,
    StateT.run_bind, natural_write, ClosedDeployment.read_write,
    list_readsBack natural_readsBack writeNatural_ne_nil, DigestNumber.read_write, ok_bind]
  rfl

theorem InstanceRecord.write_injective : Function.Injective InstanceRecord.write :=
  InstanceRecord.read_write.injective

end

@[expose] public section

namespace Instance

/-- The record of an instance. -/
def record (whole : Instance) : InstanceRecord :=
  ⟨whole.language, whole.deployment, whole.naturals, whole.verifier.number⟩

/-- **The digest of an instance.** -/
def digest (whole : Instance) : DigestNumber := whole.record.digest

/-- Every sequence of bytes that is hashed for the digest of an instance: its record's and those
of its verifier. -/
def inputs (whole : Instance) : List (List UInt8) :=
  partInput 4 whole.record.write :: whole.verifier.inputs

/-- **The items of an instance** at a list of records: its record, what each unit of its deployment
declares, in the order of the pins, and what is hashed for its verifier. None where the deployment
has no items there (`ClosedDeployment.items`). -/
def items (whole : Instance) (records : List UnitRecord) : Option (List (List UInt8)) :=
  (whole.deployment.items records).map fun declared =>
    partInput 4 whole.record.write :: declared ++ whole.verifier.inputs

end Instance

/-- **The tag of a run** of an instance with this digest, where the setup of the scheme gave these
bytes: none where the scheme has no setup. -/
def runTag (whole : DigestNumber) (setup : List UInt8) : DigestNumber :=
  recordDigest 6 (DigestNumber.pieces whole ++ .raw setup)

end

public section

/-- **Two runs with one tag** are of instances with one digest and of one output of a setup, or what
was hashed for the two tags collides. -/
theorem runTag_eq_or_collide {first second : DigestNumber} {gave other : List UInt8}
    (same : runTag first gave = runTag second other) :
    (first = second ∧ gave = other) ∨
      Sha256.Collide (partInput 6 (DigestNumber.write first ++ gave))
        (partInput 6 (DigestNumber.write second ++ other)) := by
  refine (recordDigest_eq_or_collide same).imp_left fun
    (equal : first.write ++ gave = second.write ++ other) => ?_
  have front := DigestNumber.read_write first gave
  rw [equal, DigestNumber.read_write second other] at front
  have both := Prod.mk.inj (Except.ok.inj front)
  exact ⟨both.1.symm, both.2.symm⟩

/-- **Two instances with one digest are the same, or two different sequences of bytes that were
hashed, one for each, have one SHA-256.** -/
theorem Instance.eq_or_collide {first second : Instance} (same : first.digest = second.digest) :
    first = second ∨ CollisionIn first.inputs second.inputs := by
  rcases recordDigest_eq_or_collide same with written | collide
  · have equal := InstanceRecord.write_injective written
    obtain ⟨language, deployment, naturals, verifier⟩ := first
    obtain ⟨others, closed, values, other⟩ := second
    simp only [Instance.record, InstanceRecord.mk.injEq] at equal
    obtain ⟨rfl, rfl, rfl, code⟩ := equal
    rcases Resolved.eq_or_collide_of_number (congrArg Fin.val code) with rfl | collide
    · exact .inl rfl
    · exact .inr (collide.mono (fun _ inside => List.mem_cons_of_mem _ inside)
        fun _ inside => List.mem_cons_of_mem _ inside)
  · exact .inr ⟨_, List.mem_cons_self, _, List.mem_cons_self, collide⟩

end

end Quod.Datum
