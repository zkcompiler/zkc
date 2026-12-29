module

public import Quod.Bytes.Digest
public import Quod.Bytes.Digest.Packed
public import Quod.Codec.Packed
import Quod.Bytes.Digest.Laws

/-!
# The digest of code in hand

Code in hand is named by one SHA-256 over its parts (`Resolved.digest`). A **part** is a
definition or a package, digested as its canonical bytes, and a **node** is a part in use: its
bytes hold the digest of the part, the naturals, the families and the bindings that it is used at,
and for each filler the filler's digest with its leading naturals (`Node`). So the digest of a node
is a function of the digests of its children (`Resolved.digest_mk`), a part that is used twice is
digested once, and a change of a part changes the digests on the way to the root and no other.

What is hashed begins with the version of the form (`Bytes.version`), as whatever is stored or
digested does (`Bytes.encode`). The byte after it says what follows: 0 a definition, 1 a package, 2
a node of a definition, 3 a node of a package (`partInput`). The records of a deployment go on from
there (`Quod.Codec.Deployment`).

**The digest names the code.** Two pieces of code in hand with one digest are the same code, or two
different sequences of bytes among those that were hashed for them have one SHA-256
(`Resolved.eq_or_collide`): the collision is among the inputs of the two (`Resolved.inputs`), so
whoever holds the two pieces of code has it.

**In the kernel** the digest is computed as a natural from the packed bytes
(`Resolved.digestNumber`), and that natural is the digest (`Resolved.number_digest`). A lemma for
each node, by `Resolved.digestNumber_mk`, gives the digest of a large program without a second
computation of a child.
-/

namespace Quod.Datum

open Bytes

@[expose] public section

/-! ## The digest -/

/-- What is hashed for a part, a node or a record: the version of the form, then a byte that says
what it is, then its canonical bytes. -/
def partInput (kind : UInt8) (bytes : List UInt8) : List UInt8 := encode (kind :: ·) bytes

/-- The digest of a definition. -/
def Def.digest (code : Def) : Digest := .ofBytes (partInput 0 code.write)

/-- The digest of a package. -/
def Package.digest (code : Package) : Digest := .ofBytes (partInput 1 code.write)

/-- A part in use, with a digest for the part and for each filler. -/
structure Node where
  /-- The digest of the definition or the package. -/
  part : Digest
  /-- The number of the naturals that it is used at. -/
  naturals : Nat
  /-- The families that it is used at. -/
  families : List Ty
  /-- What the parameters of its interfaces are bound to. -/
  interfaces : List (List OperationKey)
  /-- The digest of what fills each slot, with its leading naturals. -/
  slots : List (Digest × List Size)
  /-- The digest of what fills each package, with its leading naturals. -/
  packages : List (Digest × List Size)

namespace Node

/-- The bytes of a node: those of code in hand, with digests for the part and the fillers. -/
def write (node : Node) : List UInt8 :=
  node.part.write ++ writeNatural node.naturals ++ writeList Ty.write node.families ++
    writeList (writeList OperationKey.write) node.interfaces ++
    writeList (writeFiller Digest.write) node.slots ++
    writeList (writeFiller Digest.write) node.packages

/-- A node. -/
def read : Reader Node := do
  let part ← Digest.read
  let naturals ← natural
  let families ← list Ty.read
  let interfaces ← list (list OperationKey.read)
  let slots ← list (readFiller Digest.read)
  let packages ← list (readFiller Digest.read)
  return ⟨part, naturals, families, interfaces, slots, packages⟩

/-- The digest of a node of a definition. -/
def digest (node : Node) : Digest := .ofBytes (partInput 2 node.write)

/-- The digest of a node of a package. -/
def packageDigest (node : Node) : Digest := .ofBytes (partInput 3 node.write)

end Node

mutual

/-- **The digest of code in hand**: that of its node. -/
def Resolved.digest : Resolved → Digest
  | .mk code naturals families interfaces slots packages =>
    Node.digest ⟨code.digest, naturals, families, interfaces, Resolved.digests slots,
      ResolvedPackage.digests packages⟩
termination_by structural code => code

/-- The digest of each filler of a slot, with its leading naturals. -/
def Resolved.digests : List (Resolved × List Size) → List (Digest × List Size)
  | [] => []
  | (filler, leading) :: rest => (filler.digest, leading) :: Resolved.digests rest
termination_by structural slots => slots

/-- The digest of a package in hand: that of its node. -/
def ResolvedPackage.digest : ResolvedPackage → Digest
  | .mk code naturals families interfaces slots packages =>
    Node.packageDigest ⟨code.digest, naturals, families, interfaces, Resolved.digests slots,
      ResolvedPackage.digests packages⟩
termination_by structural code => code

/-- The digest of each filler of a package, with its leading naturals. -/
def ResolvedPackage.digests : List (ResolvedPackage × List Size) → List (Digest × List Size)
  | [] => []
  | (filler, leading) :: rest => (filler.digest, leading) :: ResolvedPackage.digests rest
termination_by structural packages => packages

end

/-! ## What is hashed -/

mutual

/-- Every sequence of bytes that is hashed for the digest of code in hand: its definition's, its
node's, and those of its fillers. -/
def Resolved.inputs : Resolved → List (List UInt8)
  | .mk code naturals families interfaces slots packages =>
    partInput 0 code.write ::
      partInput 2 (Node.write ⟨code.digest, naturals, families, interfaces, Resolved.digests slots,
        ResolvedPackage.digests packages⟩) ::
      (Resolved.inputsAll slots ++ ResolvedPackage.inputsAll packages)
termination_by structural code => code

/-- What is hashed for the fillers of slots. -/
def Resolved.inputsAll : List (Resolved × List Size) → List (List UInt8)
  | [] => []
  | (filler, _) :: rest => filler.inputs ++ Resolved.inputsAll rest
termination_by structural slots => slots

/-- Every sequence of bytes that is hashed for the digest of a package in hand. -/
def ResolvedPackage.inputs : ResolvedPackage → List (List UInt8)
  | .mk code naturals families interfaces slots packages =>
    partInput 1 code.write ::
      partInput 3 (Node.write ⟨code.digest, naturals, families, interfaces, Resolved.digests slots,
        ResolvedPackage.digests packages⟩) ::
      (Resolved.inputsAll slots ++ ResolvedPackage.inputsAll packages)
termination_by structural code => code

/-- What is hashed for the fillers of packages. -/
def ResolvedPackage.inputsAll : List (ResolvedPackage × List Size) → List (List UInt8)
  | [] => []
  | (filler, _) :: rest => filler.inputs ++ ResolvedPackage.inputsAll rest
termination_by structural packages => packages

end

end

/-! ## The digest in the kernel -/

@[expose] public noncomputable section

/-- The digest of a part or a node as a natural, from its kind and its packed bytes. -/
def partNumber (kind : Nat) (packed : Packed) : Nat :=
  Sha256.packed (packNatural Bytes.version ++ (⟨kind, 1⟩ ++ packed))

/-- The digest of a definition as a natural. -/
def Def.digestNumber (code : Def) : Nat := partNumber 0 code.pack

/-- The digest of a package as a natural. -/
def Package.digestNumber (code : Package) : Nat := partNumber 1 code.pack

/-- The packed bytes of a filler, given the natural of its digest. -/
def packFiller (slot : Nat × List Size) : Packed :=
  ⟨slot.1, 32⟩ ++ packList Size.pack slot.2

/-- The digest of a node as a natural, from the naturals of the digests of the part and of the
fillers, and the kind: 2 for a definition, 3 for a package. -/
def nodeNumber (kind part naturals : Nat) (families : List Ty)
    (interfaces : List (List OperationKey)) (slots packages : List (Nat × List Size)) : Nat :=
  partNumber kind (⟨part, 32⟩ ++ packNatural naturals ++ packList Ty.pack families ++
    packList (packList OperationKey.pack) interfaces ++ packList packFiller slots ++
    packList packFiller packages)

mutual

/-- **The digest of code in hand as a natural**, as the kernel computes it. -/
def Resolved.digestNumber : Resolved → Nat
  | .mk code naturals families interfaces slots packages =>
    nodeNumber 2 code.digestNumber naturals families interfaces (Resolved.digestNumbers slots)
      (ResolvedPackage.digestNumbers packages)
termination_by structural code => code

/-- The digest of each filler of a slot as a natural, with its leading naturals. -/
def Resolved.digestNumbers : List (Resolved × List Size) → List (Nat × List Size)
  | [] => []
  | (filler, leading) :: rest => (filler.digestNumber, leading) :: Resolved.digestNumbers rest
termination_by structural slots => slots

/-- The digest of a package in hand as a natural. -/
def ResolvedPackage.digestNumber : ResolvedPackage → Nat
  | .mk code naturals families interfaces slots packages =>
    nodeNumber 3 code.digestNumber naturals families interfaces (Resolved.digestNumbers slots)
      (ResolvedPackage.digestNumbers packages)
termination_by structural code => code

/-- The digest of each filler of a package as a natural, with its leading naturals. -/
def ResolvedPackage.digestNumbers : List (ResolvedPackage × List Size) → List (Nat × List Size)
  | [] => []
  | (filler, leading) :: rest =>
    (filler.digestNumber, leading) :: ResolvedPackage.digestNumbers rest
termination_by structural packages => packages

end

end

public section

/-! ## A node from its children -/

theorem Resolved.digests_eq (slots : List (Resolved × List Size)) :
    Resolved.digests slots = slots.map fun slot => (slot.1.digest, slot.2) := by
  induction slots with
  | nil => rfl
  | cons slot rest ih => rw [Resolved.digests, ih, List.map_cons]

theorem ResolvedPackage.digests_eq (packages : List (ResolvedPackage × List Size)) :
    ResolvedPackage.digests packages = packages.map fun slot => (slot.1.digest, slot.2) := by
  induction packages with
  | nil => rfl
  | cons slot rest ih => rw [ResolvedPackage.digests, ih, List.map_cons]

theorem Resolved.digestNumbers_eq (slots : List (Resolved × List Size)) :
    Resolved.digestNumbers slots = slots.map fun slot => (slot.1.digestNumber, slot.2) := by
  induction slots with
  | nil => rfl
  | cons slot rest ih => rw [Resolved.digestNumbers, ih, List.map_cons]

theorem ResolvedPackage.digestNumbers_eq (packages : List (ResolvedPackage × List Size)) :
    ResolvedPackage.digestNumbers packages =
      packages.map fun slot => (slot.1.digestNumber, slot.2) := by
  induction packages with
  | nil => rfl
  | cons slot rest ih => rw [ResolvedPackage.digestNumbers, ih, List.map_cons]

variable (naturals : Nat) (families : List Ty) (interfaces : List (List OperationKey))
  (slots : List (Resolved × List Size)) (packages : List (ResolvedPackage × List Size))

/-- **The digest of a node is a function of the digests of its definition and its children.** -/
theorem Resolved.digest_mk (code : Def) :
    (Resolved.mk code naturals families interfaces slots packages).digest =
      Node.digest ⟨code.digest, naturals, families, interfaces,
        slots.map fun slot => (slot.1.digest, slot.2),
        packages.map fun slot => (slot.1.digest, slot.2)⟩ := by
  rw [Resolved.digest, Resolved.digests_eq, ResolvedPackage.digests_eq]

theorem ResolvedPackage.digest_mk (code : Package) :
    (ResolvedPackage.mk code naturals families interfaces slots packages).digest =
      Node.packageDigest ⟨code.digest, naturals, families, interfaces,
        slots.map fun slot => (slot.1.digest, slot.2),
        packages.map fun slot => (slot.1.digest, slot.2)⟩ := by
  rw [ResolvedPackage.digest, Resolved.digests_eq, ResolvedPackage.digests_eq]

/-- The natural of the digest of a node is a function of those of its children. -/
theorem Resolved.digestNumber_mk (code : Def) :
    (Resolved.mk code naturals families interfaces slots packages).digestNumber =
      nodeNumber 2 code.digestNumber naturals families interfaces
        (slots.map fun slot => (slot.1.digestNumber, slot.2))
        (packages.map fun slot => (slot.1.digestNumber, slot.2)) := by
  rw [Resolved.digestNumber, Resolved.digestNumbers_eq, ResolvedPackage.digestNumbers_eq]

theorem ResolvedPackage.digestNumber_mk (code : Package) :
    (ResolvedPackage.mk code naturals families interfaces slots packages).digestNumber =
      nodeNumber 3 code.digestNumber naturals families interfaces
        (slots.map fun slot => (slot.1.digestNumber, slot.2))
        (packages.map fun slot => (slot.1.digestNumber, slot.2)) := by
  rw [ResolvedPackage.digestNumber, Resolved.digestNumbers_eq, ResolvedPackage.digestNumbers_eq]

end

/-! ## The kernel computes the digest -/

public section

private theorem partNumber_eq (kind : UInt8) (bytes : List UInt8) :
    partNumber kind.toNat (.of bytes) = (Digest.ofBytes (partInput kind bytes)).number := by
  have byte : Packed.of [kind] = ⟨kind.toNat, 1⟩ := by simp [Packed.of, number]
  rw [Digest.number_ofBytes, partInput, encode, Packed.of_append, ← List.singleton_append,
    Packed.of_append, byte, partNumber, packNatural_eq]

theorem Def.number_digest (code : Def) : code.digest.number = code.digestNumber := by
  rw [Def.digest, ← partNumber_eq, ← Def.pack_eq]
  rfl

theorem Package.number_digest (code : Package) : code.digest.number = code.digestNumber := by
  rw [Package.digest, ← partNumber_eq, ← Package.pack_eq]
  rfl

private theorem of_digest (digest : Digest) : Packed.of digest.write = ⟨digest.number, 32⟩ :=
  congrArg (Packed.mk _) digest.length_write

private theorem packFillers_eq (slots : List (Digest × List Size)) :
    packList packFiller (slots.map fun slot => (slot.1.number, slot.2)) =
      .of (writeList (writeFiller Digest.write) slots) := by
  have items : packItems packFiller (slots.map fun slot => (slot.1.number, slot.2)) =
      .of (slots.flatMap (writeFiller Digest.write)) := by
    induction slots with
    | nil => rfl
    | cons slot rest ih =>
      rw [packItems, List.map_cons, List.map_cons, joined_cons, ← packItems, ih,
        List.flatMap_cons, Packed.of_append, writeFiller, Packed.of_append, of_digest, packFiller,
        packList_eq Size.pack_eq]
  rw [packList, items, List.length_map, writeList, Packed.of_append, packNatural_eq]

private theorem nodeNumber_eq (kind : UInt8) (node : Node) :
    nodeNumber kind.toNat node.part.number node.naturals node.families node.interfaces
        (node.slots.map fun slot => (slot.1.number, slot.2))
        (node.packages.map fun slot => (slot.1.number, slot.2)) =
      (Digest.ofBytes (partInput kind node.write)).number := by
  rw [← partNumber_eq, nodeNumber, Node.write]
  simp only [Packed.of_append, of_digest, packNatural_eq, packList_eq Ty.pack_eq,
    packList_eq (packList_eq OperationKey.pack_eq), packFillers_eq]

mutual

/-- **The kernel computes the digest**: the natural of the digest of code in hand is what
`Resolved.digestNumber` computes. -/
theorem Resolved.number_digest : (code : Resolved) → code.digest.number = code.digestNumber
  | .mk code naturals families interfaces slots packages => by
    rw [Resolved.digest, Node.digest, ← nodeNumber_eq, Resolved.digestNumber, ← Def.number_digest,
      ← Resolved.number_digests slots, ← ResolvedPackage.number_digests packages]
    rfl

theorem Resolved.number_digests : (slots : List (Resolved × List Size)) →
    ((Resolved.digests slots).map fun slot => (slot.1.number, slot.2)) =
      Resolved.digestNumbers slots
  | [] => rfl
  | (filler, leading) :: rest => by
    rw [Resolved.digests, List.map_cons, Resolved.number_digests rest, Resolved.digestNumbers,
      Resolved.number_digest filler]

theorem ResolvedPackage.number_digest : (code : ResolvedPackage) →
    code.digest.number = code.digestNumber
  | .mk code naturals families interfaces slots packages => by
    rw [ResolvedPackage.digest, Node.packageDigest, ← nodeNumber_eq, ResolvedPackage.digestNumber,
      ← Package.number_digest, ← Resolved.number_digests slots,
      ← ResolvedPackage.number_digests packages]
    rfl

theorem ResolvedPackage.number_digests : (packages : List (ResolvedPackage × List Size)) →
    ((ResolvedPackage.digests packages).map fun slot => (slot.1.number, slot.2)) =
      ResolvedPackage.digestNumbers packages
  | [] => rfl
  | (filler, leading) :: rest => by
    rw [ResolvedPackage.digests, List.map_cons, ResolvedPackage.number_digests rest,
      ResolvedPackage.digestNumbers, ResolvedPackage.number_digest filler]

end

end

/-! ## Equal digests: equal code, or a collision -/

public section

theorem partInput_injective (kind : UInt8) : Function.Injective (partInput kind) :=
  encode_injective fun _ _ same => (List.cons.inj same).2

/-- A node is read back from its bytes, followed by any bytes. -/
theorem Node.read_write : ReadsBack Node.read Node.write := by
  have fillers : ReadsBack (list (readFiller Digest.read))
      (writeList (writeFiller Digest.write)) :=
    list_readsBack (fun slot => readFiller_write slot (Digest.read_write slot.1))
      (writeFiller_ne_nil Digest.write_ne_nil)
  intro node rest
  simp only [Node.read, Node.write, StateT.run_bind, List.append_assoc, Digest.read_write,
    ok_bind, natural_write, list_readsBack Ty.read_write Ty.write_ne_nil,
    list_readsBack (list_readsBack OperationKey.read_write OperationKey.write_ne_nil)
      (writeList_ne_nil _), fillers]
  rfl

theorem Node.write_injective : Function.Injective Node.write := Node.read_write.injective

/-- Two sequences of bytes collide, the first of one list and the second of another. -/
@[expose] def CollisionIn (first second : List (List UInt8)) : Prop :=
  ∃ left ∈ first, ∃ right ∈ second, Sha256.Collide left right

theorem CollisionIn.mono {first second more others : List (List UInt8)}
    (left : ∀ bytes ∈ first, bytes ∈ more) (right : ∀ bytes ∈ second, bytes ∈ others) :
    CollisionIn first second → CollisionIn more others :=
  fun ⟨one, here, other, there, collide⟩ => ⟨one, left one here, other, right other there, collide⟩

mutual

/-- **Two pieces of code in hand with one digest are the same code, or two different sequences of
bytes that were hashed, one for each, have one SHA-256.** -/
theorem Resolved.eq_or_collide : (first second : Resolved) → first.digest = second.digest →
    first = second ∨ CollisionIn first.inputs second.inputs
  | .mk code naturals families interfaces slots packages,
    .mk other counts types bindings fillers uses, same => by
    simp only [Resolved.digest, Node.digest] at same
    rcases Digest.eq_or_collide same with equal | collide
    · have nodes := Node.write_injective (partInput_injective _ equal)
      injection nodes with part naturals families interfaces slotted packaged
      subst naturals families interfaces
      rcases Digest.eq_or_collide part with written | collide
      · obtain rfl := Def.read_write.injective (partInput_injective _ written)
        rcases Resolved.eq_or_collideAll slots fillers slotted with rfl | collision
        · rcases ResolvedPackage.eq_or_collideAll packages uses packaged with rfl | collision
          · exact .inl rfl
          · exact .inr (collision.mono (by simp +contextual [Resolved.inputs])
              (by simp +contextual [Resolved.inputs]))
        · exact .inr (collision.mono (by simp +contextual [Resolved.inputs])
            (by simp +contextual [Resolved.inputs]))
      · exact .inr ⟨_, by simp [Resolved.inputs], _, by simp [Resolved.inputs], collide⟩
    · exact .inr ⟨_, by simp [Resolved.inputs], _, by simp [Resolved.inputs], collide⟩

theorem Resolved.eq_or_collideAll : (first second : List (Resolved × List Size)) →
    Resolved.digests first = Resolved.digests second →
    first = second ∨ CollisionIn (Resolved.inputsAll first) (Resolved.inputsAll second)
  | [], [], _ => .inl rfl
  | (filler, leading) :: rest, (other, sizes) :: more, same => by
    simp only [Resolved.digests, List.cons.injEq, Prod.mk.injEq] at same
    obtain ⟨⟨filled, rfl⟩, later⟩ := same
    rcases Resolved.eq_or_collide filler other filled with rfl | collision
    · rcases Resolved.eq_or_collideAll rest more later with rfl | collision
      · exact .inl rfl
      · exact .inr (collision.mono (by simp +contextual [Resolved.inputsAll])
          (by simp +contextual [Resolved.inputsAll]))
    · exact .inr (collision.mono (by simp +contextual [Resolved.inputsAll])
        (by simp +contextual [Resolved.inputsAll]))

/-- Two packages in hand with one digest are the same, or two of the sequences hashed collide. -/
theorem ResolvedPackage.eq_or_collide : (first second : ResolvedPackage) →
    first.digest = second.digest → first = second ∨ CollisionIn first.inputs second.inputs
  | .mk code naturals families interfaces slots packages,
    .mk other counts types bindings fillers uses, same => by
    simp only [ResolvedPackage.digest, Node.packageDigest] at same
    rcases Digest.eq_or_collide same with equal | collide
    · have nodes := Node.write_injective (partInput_injective _ equal)
      injection nodes with part naturals families interfaces slotted packaged
      subst naturals families interfaces
      rcases Digest.eq_or_collide part with written | collide
      · obtain rfl := Package.read_write.injective (partInput_injective _ written)
        rcases Resolved.eq_or_collideAll slots fillers slotted with rfl | collision
        · rcases ResolvedPackage.eq_or_collideAll packages uses packaged with rfl | collision
          · exact .inl rfl
          · exact .inr (collision.mono (by simp +contextual [ResolvedPackage.inputs])
              (by simp +contextual [ResolvedPackage.inputs]))
        · exact .inr (collision.mono (by simp +contextual [ResolvedPackage.inputs])
            (by simp +contextual [ResolvedPackage.inputs]))
      · exact .inr
          ⟨_, by simp [ResolvedPackage.inputs], _, by simp [ResolvedPackage.inputs], collide⟩
    · exact .inr
        ⟨_, by simp [ResolvedPackage.inputs], _, by simp [ResolvedPackage.inputs], collide⟩

theorem ResolvedPackage.eq_or_collideAll : (first second : List (ResolvedPackage × List Size)) →
    ResolvedPackage.digests first = ResolvedPackage.digests second →
    first = second ∨
      CollisionIn (ResolvedPackage.inputsAll first) (ResolvedPackage.inputsAll second)
  | [], [], _ => .inl rfl
  | (filler, leading) :: rest, (other, sizes) :: more, same => by
    simp only [ResolvedPackage.digests, List.cons.injEq, Prod.mk.injEq] at same
    obtain ⟨⟨filled, rfl⟩, later⟩ := same
    rcases ResolvedPackage.eq_or_collide filler other filled with rfl | collision
    · rcases ResolvedPackage.eq_or_collideAll rest more later with rfl | collision
      · exact .inl rfl
      · exact .inr (collision.mono (by simp +contextual [ResolvedPackage.inputsAll])
          (by simp +contextual [ResolvedPackage.inputsAll]))
    · exact .inr (collision.mono (by simp +contextual [ResolvedPackage.inputsAll])
        (by simp +contextual [ResolvedPackage.inputsAll]))

end

/-- Two pieces of code whose digests the kernel computes to one natural are the same, or two of the
sequences hashed for them collide. -/
theorem Resolved.eq_or_collide_of_number {first second : Resolved}
    (same : first.digestNumber = second.digestNumber) :
    first = second ∨ CollisionIn first.inputs second.inputs :=
  Resolved.eq_or_collide first second (Digest.number_injective (by
    rw [Resolved.number_digest, Resolved.number_digest, same]))

end

end Quod.Datum
