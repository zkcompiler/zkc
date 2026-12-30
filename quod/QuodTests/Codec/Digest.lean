module

import Quod.Bytes.Digest.Laws
import Quod.Codec.Digest

/-!
# Tests of the digest of code in hand

Two small pieces of code, one with a slot that the other fills. The kernel computes the digest of
each (`Resolved.digestNumber`), and the digest of the caller follows from its definition's and its
child's (`Resolved.digestNumber_mk`). Code of one other byte has another digest, at the child and at
the caller, and so has a child at other leading naturals.

Code with the digest of the caller is the caller, or two of the sequences hashed collide
(`Resolved.eq_or_collide_of_number`). The second case is no way out: at two callers that differ in
one byte no two of the sequences hashed collide.
-/

namespace QuodTests.Codec.Digest

open Quod.Datum Quod.Datum.Bytes

/-- A definition with the given slots and body, of a Boolean. -/
def definition (slots : List Signature) (body : Body) : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := slots
  packages := []
  signature := ⟨0, [], .bool, ⟨[], []⟩⟩
  body := body

/-- The definition that gives a Boolean. -/
def giving (value : Bool) : Def := definition [] (.mk [.compute .bool (.boolean value)] 0)

/-- The definition that calls its slot. -/
def calling : Def := definition [⟨0, [], .bool, ⟨[], []⟩⟩] (.mk [.call .bool 0 [] []] 0)

def child (value : Bool) : Resolved := .mk (giving value) 0 [] [] [] []
def caller (value : Bool) (leading : List Size) : Resolved :=
  .mk calling 0 [] [] [(child value, leading)] []

/-! ## The packed bytes are the canonical bytes -/

example : (giving true).pieces.pack.number = number (giving true).write ∧
    (giving true).pieces.pack.length = (giving true).write.length := by
  decide +kernel
example : (caller true []).pieces.pack = .of (caller true []).write := Pieces.pack_eq _

/-! ## The digest of a node from its children -/

/-- The digests of the parts, as the kernel computes them. -/
theorem child_digest : (child true).digestNumber =
    0xf42ca29a5cdbe58f36c53a1f79ad7528dc3ded7c687baca28b5af1bcf23d69fa := by
  decide +kernel
theorem calling_digest : calling.digestNumber =
    0x0a082da0671a5ffdc21ae5e3671dd0026ff91c6b24ffebc1006d22ca88fc7d0d := by
  decide +kernel

/-- The caller's digest from the two, with no second computation of either. -/
theorem caller_digest : (caller true []).digestNumber =
    0xfb76b75e94397d5213ebbdd87b74b6748db350b9808ef499aa84fc49ac3d2fe1 := by
  rw [caller, Resolved.digestNumber_mk, calling_digest, List.map_singleton, child_digest]
  decide +kernel

/-- The digest itself is what the kernel computed. -/
example : (caller true []).digest.number =
    0xfb76b75e94397d5213ebbdd87b74b6748db350b9808ef499aa84fc49ac3d2fe1 := by
  rw [Resolved.number_digest, caller_digest]

/-! ## Other code has another digest -/

-- The two children differ in one byte.
example : ((child true).write.zip (child false).write).countP (fun pair => pair.1 != pair.2) = 1 ∧
    (child true).write.length = (child false).write.length := by
  decide +kernel
example : (child true).digestNumber ≠ (child false).digestNumber := by decide +kernel
example : (caller true []).digestNumber ≠ (caller false []).digestNumber := by decide +kernel
example : (caller true []).digestNumber ≠ (caller true [.literal 0]).digestNumber := by
  decide +kernel
-- A definition and its use are two inputs of the hash, told apart by the byte after
-- the version.
example : (giving true).digestNumber ≠ (child true).digestNumber := by decide +kernel

/-- What has the digest of the caller is the caller, or two of the sequences hashed collide. -/
example (other : Resolved)
    (same : other.digestNumber =
      0xfb76b75e94397d5213ebbdd87b74b6748db350b9808ef499aa84fc49ac3d2fe1) :
    other = caller true [] ∨ CollisionIn other.inputs (caller true []).inputs :=
  Resolved.eq_or_collide_of_number (same.trans caller_digest.symm)

/-! ## No collision between two different pieces of code -/

/-- What is hashed for a caller, each sequence with the digest number that the kernel computes. -/
def numbered (value : Bool) (bytes : List UInt8) : Prop :=
  bytes = partInput 0 calling.write ∧ (Digest.ofBytes bytes).number = calling.digestNumber ∨
    (Digest.ofBytes bytes).number = (caller value []).digestNumber ∨
    (Digest.ofBytes bytes).number = (giving value).digestNumber ∨
    (Digest.ofBytes bytes).number = (child value).digestNumber

theorem inputs_numbered (value : Bool) : ∀ bytes ∈ (caller value []).inputs,
    numbered value bytes := by
  intro bytes hashed
  simp only [caller, child, Resolved.inputs, Resolved.inputsAll, ResolvedPackage.inputsAll,
    List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hashed
  rcases hashed with rfl | rfl | rfl | rfl
  · exact .inl ⟨rfl, calling.number_digest⟩
  · exact .inr (.inl (caller value []).number_digest)
  · exact .inr (.inr (.inl (giving value).number_digest))
  · exact .inr (.inr (.inr (child value).number_digest))

example : (caller true []).write ≠ (caller false []).write ∧
    ¬ CollisionIn (caller true []).inputs (caller false []).inputs := by
  refine ⟨by decide +kernel, ?_⟩
  rintro ⟨left, here, right, there, different, same⟩
  have numbers : (Digest.ofBytes left).number = (Digest.ofBytes right).number := by
    rw [Digest.number_ofBytes, Digest.number_ofBytes, Sha256.packed_of, Sha256.packed_of, same]
  rcases inputs_numbered true left here with ⟨rfl, one⟩ | one | one | one <;>
    rcases inputs_numbered false right there with ⟨rfl, two⟩ | two | two | two
  · exact different rfl
  all_goals
    rw [one, two] at numbers
    exact absurd numbers (by decide +kernel)

end QuodTests.Codec.Digest
