module

public import Quod.Bytes.Digest.Pieces
public import Quod.Codec.Resolved
import Quod.Datum.Induction
public import Quod.Datum.Unit

/-!
# The digest of code in hand

Code in hand is named by one SHA-256 over its parts (`Resolved.digestNumber`). A **part** is a
definition or a package, digested as its canonical bytes, and a **node** is a part in use: its
bytes hold the digest of the part, the naturals, the families and the bindings that it is used at,
and for each filler the filler's digest with its leading naturals (`Node`). So the digest of a node
is a function of the digests of its children (`Resolved.digestNumber_mk`), a part that is used twice
is digested once, and a change of a part changes the digests on the way to the root and no other.

A digest is a number below `2 ^ 256` (`DigestNumber`), and its bytes are the 32 bytes of the hash,
with no length (`write_partDigest`). The kernel and compiled code compute it each in its way
(`Quod.Bytes.Digest.Pieces`). A lemma for each node, by `Resolved.digestNumber_mk`, gives the kernel
the digest of a large program without a second computation of a child.

What is hashed begins with the version of the form (`Bytes.version`), as whatever is stored or
digested does (`Bytes.encode`). The byte after it says what follows: 0 a definition, 1 a package, 2
a node of a definition, 3 a node of a package (`partInput`). The records of a deployment go on from
there (`Quod.Codec.Deployment`).

**The digest names the code.** Two pieces of code in hand with one digest are the same code, or two
different sequences of bytes among those that were hashed for them have one SHA-256
(`Resolved.eq_or_collide`): the collision is among the inputs of the two (`Resolved.inputs`), so
whoever holds the two pieces of code has it.
-/

namespace Quod.Datum

open Bytes

/-! ## A digest as bytes -/

@[expose] public section

/-- The pieces of a digest: its 32 bytes, with no length. -/
def DigestNumber.pieces (digest : DigestNumber) : Pieces := .last 32 digest.val

/-- The bytes of a digest: its 32 bytes, with no length. -/
abbrev DigestNumber.write (digest : DigestNumber) : List UInt8 :=
  (DigestNumber.pieces digest).write

/-- A digest in hexadecimal, 64 digits in lower case. -/
def DigestNumber.hex (digest : DigestNumber) : String :=
  Bytes.hex ⟨(DigestNumber.write digest).toArray⟩

/-- A digest: the next 32 bytes. -/
def DigestNumber.read : Reader DigestNumber := do
  let ⟨bytes, long⟩ ← fixed 32
  return ⟨number bytes, by have := number_lt bytes; rw [long] at this; exact this⟩

end

public section

theorem DigestNumber.write_ne_nil (digest : DigestNumber) : DigestNumber.write digest ≠ [] :=
  List.ne_nil_of_length_eq_add_one (length_lastBytes 32 digest.val)

/-- A digest is read back from its bytes. -/
theorem DigestNumber.read_write : ReadsBack DigestNumber.read DigestNumber.write := by
  intro digest rest
  simp only [DigestNumber.read, DigestNumber.write, DigestNumber.pieces, Pieces.writes,
    StateT.run_bind, fixed_write _ rest (length_lastBytes 32 digest.val), ok_bind]
  have same : number (lastBytes 32 digest.val) = digest.val := by
    rw [number_lastBytes]
    exact Nat.mod_eq_of_lt digest.isLt
  exact congrArg Except.ok (congrArg (·, rest) (Fin.ext same))

end

/-! ## The digest of a part -/

@[expose] public section

/-- What is hashed for a part, a node or a record: the version of the form, then a byte that says
what it is, then its canonical bytes. -/
def partInput (kind : UInt8) (bytes : List UInt8) : List UInt8 := encode (kind :: ·) bytes

/-- **The digest of a part**, a node or a record, by the byte that says what it is and by its
pieces: the SHA-256 of what is hashed for it (`partInput`). -/
def partDigest (kind : UInt8) (pieces : Pieces) : DigestNumber :=
  (.natural Bytes.version ++ (.raw [kind] ++ pieces) : Pieces).digest

end

public section

theorem partInput_injective (kind : UInt8) : Function.Injective (partInput kind) :=
  encode_injective fun _ _ same => (List.cons.inj same).2

/-- The digest of a part is that of the bytes that are hashed for it. -/
theorem partDigest_eq (kind : UInt8) (pieces : Pieces) :
    partDigest kind pieces = (Pieces.raw (partInput kind pieces.write)).digest :=
  Pieces.digest_congr rfl

/-- The digest of a part is written as the 32 bytes that SHA-256 gives of the version of the form,
the byte that says what follows, and the bytes. -/
theorem write_partDigest (kind : UInt8) (pieces : Pieces) :
    DigestNumber.write (partDigest kind pieces) =
      (Sha256.hash ⟨(partInput kind pieces.write).toArray⟩).data.toList :=
  Pieces.lastBytes_digest _

/-- Two parts of one kind with one digest have the same bytes, or what was hashed for the two
collides. -/
theorem partDigest_eq_or_collide {kind : UInt8} {first second : Pieces}
    (same : partDigest kind first = partDigest kind second) :
    first.write = second.write ∨
      Sha256.Collide (partInput kind first.write) (partInput kind second.write) :=
  (Pieces.eq_or_collide same).imp_left fun equal => partInput_injective kind equal

end

/-! ## The digest -/

@[expose] public section

/-- The digest of a definition. -/
def Def.digestNumber (code : Def) : DigestNumber := partDigest 0 code.pieces

/-- The digest of a package. -/
def Package.digestNumber (code : Package) : DigestNumber := partDigest 1 code.pieces

/-- A part in use, with a digest for the part and for each filler. -/
structure Node where
  /-- The digest of the definition or the package. -/
  part : DigestNumber
  /-- The number of the naturals that it is used at. -/
  naturals : Nat
  /-- The families that it is used at. -/
  families : List Ty
  /-- What the parameters of its interfaces are bound to. -/
  interfaces : List (List OperationKey)
  /-- The digest of what fills each slot, with its leading naturals. -/
  slots : List (DigestNumber × List Size)
  /-- The digest of what fills each package, with its leading naturals. -/
  packages : List (DigestNumber × List Size)

namespace Node

/-- The pieces of a node: those of code in hand, with digests for the part and the fillers. -/
def pieces (node : Node) : Pieces :=
  DigestNumber.pieces node.part ++ .natural node.naturals ++ .listOf Ty.pieces node.families ++
    .listOf (.listOf OperationKey.pieces) node.interfaces ++
    .listOf (fillerPieces DigestNumber.pieces) node.slots ++
    .listOf (fillerPieces DigestNumber.pieces) node.packages

/-- The bytes of a node. -/
abbrev write (node : Node) : List UInt8 := node.pieces.write

/-- A node. -/
def read : Reader Node := do
  let part ← DigestNumber.read
  let naturals ← natural
  let families ← list Ty.read
  let interfaces ← list (list OperationKey.read)
  let slots ← list (readFiller DigestNumber.read)
  let packages ← list (readFiller DigestNumber.read)
  return ⟨part, naturals, families, interfaces, slots, packages⟩

/-- The digest of a node of a definition. -/
def digest (node : Node) : DigestNumber := partDigest 2 node.pieces

/-- The digest of a node of a package. -/
def packageDigest (node : Node) : DigestNumber := partDigest 3 node.pieces

end Node

mutual

/-- **The digest of code in hand**: that of its node. -/
def Resolved.digestNumber : Resolved → DigestNumber
  | .mk code naturals families interfaces slots packages =>
    Node.digest ⟨code.digestNumber, naturals, families, interfaces, Resolved.digestNumbers slots,
      ResolvedPackage.digestNumbers packages⟩
termination_by structural code => code

/-- The digest of each filler of a slot, with its leading naturals. -/
def Resolved.digestNumbers : List (Resolved × List Size) → List (DigestNumber × List Size)
  | [] => []
  | (filler, leading) :: rest => (filler.digestNumber, leading) :: Resolved.digestNumbers rest
termination_by structural slots => slots

/-- The digest of a package in hand: that of its node. -/
def ResolvedPackage.digestNumber : ResolvedPackage → DigestNumber
  | .mk code naturals families interfaces slots packages =>
    Node.packageDigest ⟨code.digestNumber, naturals, families, interfaces,
      Resolved.digestNumbers slots, ResolvedPackage.digestNumbers packages⟩
termination_by structural code => code

/-- The digest of each filler of a package, with its leading naturals. -/
def ResolvedPackage.digestNumbers :
    List (ResolvedPackage × List Size) → List (DigestNumber × List Size)
  | [] => []
  | (filler, leading) :: rest =>
    (filler.digestNumber, leading) :: ResolvedPackage.digestNumbers rest
termination_by structural packages => packages

end

/-! ## What is hashed -/

mutual

/-- Every sequence of bytes that is hashed for the digest of code in hand: its definition's, its
node's, and those of its fillers. -/
def Resolved.inputs : Resolved → List (List UInt8)
  | .mk code naturals families interfaces slots packages =>
    partInput 0 code.write ::
      partInput 2 (Node.write ⟨code.digestNumber, naturals, families, interfaces,
        Resolved.digestNumbers slots, ResolvedPackage.digestNumbers packages⟩) ::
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
      partInput 3 (Node.write ⟨code.digestNumber, naturals, families, interfaces,
        Resolved.digestNumbers slots, ResolvedPackage.digestNumbers packages⟩) ::
      (Resolved.inputsAll slots ++ ResolvedPackage.inputsAll packages)
termination_by structural code => code

/-- What is hashed for the fillers of packages. -/
def ResolvedPackage.inputsAll : List (ResolvedPackage × List Size) → List (List UInt8)
  | [] => []
  | (filler, _) :: rest => filler.inputs ++ ResolvedPackage.inputsAll rest
termination_by structural packages => packages

end

end

public section

/-! ## A node from its children -/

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

/-- What is hashed for the fillers is what is hashed for each. -/
private theorem Resolved.inputsAll_eq (slots : List (Resolved × List Size)) :
    Resolved.inputsAll slots = slots.flatMap (·.1.inputs) := by
  induction slots <;> simp_all [Resolved.inputsAll]

private theorem ResolvedPackage.inputsAll_eq (packages : List (ResolvedPackage × List Size)) :
    ResolvedPackage.inputsAll packages = packages.flatMap (·.1.inputs) := by
  induction packages <;> simp_all [ResolvedPackage.inputsAll]

variable (naturals : Nat) (families : List Ty) (interfaces : List (List OperationKey))
  (slots : List (Resolved × List Size)) (packages : List (ResolvedPackage × List Size))

/-- The digest of a node is a function of those of its children. -/
theorem Resolved.digestNumber_mk (code : Def) :
    (Resolved.mk code naturals families interfaces slots packages).digestNumber =
      Node.digest ⟨code.digestNumber, naturals, families, interfaces,
        slots.map fun slot => (slot.1.digestNumber, slot.2),
        packages.map fun slot => (slot.1.digestNumber, slot.2)⟩ := by
  rw [Resolved.digestNumber, Resolved.digestNumbers_eq, ResolvedPackage.digestNumbers_eq]

end

/-! ## Equal digests: equal code, or a collision -/

public section

/-- A node is read back from its bytes, followed by any bytes. -/
theorem Node.read_write : ReadsBack Node.read Node.write := by
  have fillers : ReadsBack (list (readFiller DigestNumber.read)) (writeList fun slot =>
      (fillerPieces DigestNumber.pieces slot).write) :=
    list_readsBack (fun slot => readFiller_write slot (DigestNumber.read_write slot.1))
      (filler_ne_nil DigestNumber.write_ne_nil)
  intro node rest
  simp only [Node.read, Node.write, Node.pieces, Pieces.writes, StateT.run_bind,
    List.append_assoc, DigestNumber.read_write, ok_bind, natural_write,
    list_readsBack Ty.read_write Ty.write_ne_nil,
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

/-- Two lists of fillers with one list of digests are the same, or two of the sequences hashed for
them collide, where this is so of each filler. -/
private theorem fillers_eq_or_collide {Code : Type} {digest : Code → DigestNumber}
    {inputs : Code → List (List UInt8)} : (first second : List (Code × List Size)) →
      (∀ slot ∈ first, ∀ other, digest slot.1 = digest other →
        slot.1 = other ∨ CollisionIn (inputs slot.1) (inputs other)) →
      (first.map fun slot => (digest slot.1, slot.2)) =
        (second.map fun slot => (digest slot.1, slot.2)) →
      first = second ∨ CollisionIn (first.flatMap (inputs ·.1)) (second.flatMap (inputs ·.1))
  | [], [], _, _ => .inl rfl
  | (filler, leading) :: rest, (other, sizes) :: more, each, same => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at same
    obtain ⟨⟨filled, rfl⟩, later⟩ := same
    have ⟨here, there⟩ := List.forall_mem_cons.mp each
    rcases here other filled with rfl | collision
    · exact (fillers_eq_or_collide rest more there later).imp (congrArg _)
        (·.mono (by simp +contextual) (by simp +contextual))
    · exact .inr (collision.mono (by simp +contextual) (by simp +contextual))

private theorem inHand_eq_or_collide :
    (∀ first second : Resolved, first.digestNumber = second.digestNumber →
      first = second ∨ CollisionIn first.inputs second.inputs) ∧
    ∀ first second : ResolvedPackage, first.digestNumber = second.digestNumber →
      first = second ∨ CollisionIn first.inputs second.inputs := by
  refine inHand_induct ?definition ?package
  case' definition => have injective := Def.read_write.injective
  case' package => have injective := Package.read_write.injective
  all_goals
    rintro code naturals families interfaces slots packages slotted packaged
      ⟨other, counts, types, bindings, fillers, uses⟩ same
    simp only [Resolved.digestNumber, ResolvedPackage.digestNumber, Resolved.digestNumbers_eq,
      ResolvedPackage.digestNumbers_eq, Resolved.inputs, ResolvedPackage.inputs,
      Resolved.inputsAll_eq, ResolvedPackage.inputsAll_eq] at same ⊢
    rcases partDigest_eq_or_collide same with equal | collide
    · have nodes := Node.write_injective equal
      injection nodes with part naturals families interfaces slots packages
      subst naturals families interfaces
      rcases partDigest_eq_or_collide part with written | collide
      · obtain rfl := injective written
        rcases fillers_eq_or_collide _ _ slotted slots with rfl | collision
        · exact (fillers_eq_or_collide _ _ packaged packages).imp (congrArg _)
            (·.mono (by simp +contextual) (by simp +contextual))
        · exact .inr (collision.mono (by simp +contextual) (by simp +contextual))
      · exact .inr ⟨_, by simp, _, by simp, collide⟩
    · exact .inr ⟨_, by simp, _, by simp, collide⟩

/-- **Two pieces of code in hand with one digest are the same code, or two different sequences of
bytes that were hashed, one for each, have one SHA-256.** -/
theorem Resolved.eq_or_collide (first second : Resolved) :
    first.digestNumber = second.digestNumber →
      first = second ∨ CollisionIn first.inputs second.inputs :=
  inHand_eq_or_collide.1 first second

end

end Quod.Datum
