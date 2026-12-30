module

import Quod.Codec.Digest
meta import Quod.Codec.Digest
import QuodTests.Support.Expect

/-!
# Tests of the digest of code in hand

Two small pieces of code, one with a slot that the other fills. The kernel computes the digest of
each (`Resolved.digestNumber`), and the digest of the caller follows from its definition's and its
child's (`Resolved.digestNumber_mk`). Code of one other byte has another digest, at the child and at
the caller, and so has a child at other leading naturals.

Code with the digest of the caller is the caller, or two of the sequences hashed collide
(`Resolved.eq_or_collide`). The second case is no way out: at two callers that differ in
one byte no two of the sequences hashed collide.

A digest is written as its 32 bytes and read back.
-/

namespace QuodTests.Codec.Digest

open Quod.Datum Quod.Datum.Bytes QuodTests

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

/-- What the kernel computed is the SHA-256 of what is hashed for the caller's node, the second of
its inputs. -/
example : (caller true []).inputs[1]?.map (fun input =>
      (Sha256.hash ⟨input.toArray⟩).data.toList) =
    some (lastBytes 32 0xfb76b75e94397d5213ebbdd87b74b6748db350b9808ef499aa84fc49ac3d2fe1) :=
  congrArg some ((write_partDigest 2 _).symm.trans (congrArg DigestNumber.write caller_digest))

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
  Resolved.eq_or_collide _ _ (same.trans caller_digest.symm)

/-! ## No collision between two different pieces of code -/

/-- What is hashed for a caller, each sequence with the digest that the kernel computes. -/
def numbered (value : Bool) (bytes : List UInt8) : Prop :=
  bytes = partInput 0 calling.write ∧ (Pieces.raw bytes).digest = calling.digestNumber ∨
    (Pieces.raw bytes).digest = (caller value []).digestNumber ∨
    (Pieces.raw bytes).digest = (giving value).digestNumber ∨
    (Pieces.raw bytes).digest = (child value).digestNumber

theorem inputs_numbered (value : Bool) : ∀ bytes ∈ (caller value []).inputs,
    numbered value bytes := by
  intro bytes hashed
  simp only [caller, child, Resolved.inputs, Resolved.inputsAll, ResolvedPackage.inputsAll,
    List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hashed
  rcases hashed with rfl | rfl | rfl | rfl
  · exact .inl ⟨rfl, (partDigest_eq 0 _).symm⟩
  · exact .inr (.inl (partDigest_eq 2 _).symm)
  · exact .inr (.inr (.inl (partDigest_eq 0 _).symm))
  · exact .inr (.inr (.inr (partDigest_eq 2 _).symm))

example : (caller true []).write ≠ (caller false []).write ∧
    ¬ CollisionIn (caller true []).inputs (caller false []).inputs := by
  refine ⟨by decide +kernel, ?_⟩
  rintro ⟨left, here, right, there, different, same⟩
  have numbers : (Pieces.raw left).digest = (Pieces.raw right).digest := by
    simp only [Pieces.digest_eq, Pieces.digestCompiled, Pieces.writes, same]
  rcases inputs_numbered true left here with ⟨rfl, one⟩ | one | one | one <;>
    rcases inputs_numbered false right there with ⟨rfl, two⟩ | two | two | two
  · exact different rfl
  all_goals
    rw [one, two] at numbers
    exact absurd numbers (by decide +kernel)

/-! ## A digest as bytes -/

meta def sample : DigestNumber := (Pieces.raw [97, 98, 99]).digest

#guard sample.write == (Sha256.hash "abc".toUTF8).data.toList
#guard sample.hex == Bytes.hex (Sha256.hash "abc".toUTF8)
#guard gives (DigestNumber.read.run sample.write) (sample, [])
-- Leading zeros are bytes too, and what follows a digest is left.
#guard gives ((exactly 1 *> DigestNumber.read).run (7 :: (DigestNumber.write 5 ++ [9]))) (5, [9])
#guard (DigestNumber.write 5).length == 32
-- Fewer bytes are refused, also where the whole input has 32.
#guard refuses (DigestNumber.read.run (List.replicate 31 1)) .truncated
#guard refuses ((exactly 1 *> DigestNumber.read).run (List.replicate 32 1)) .truncated

end QuodTests.Codec.Digest
