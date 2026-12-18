module

public import QuodLibrary.Transport.Wrapper
public import Demonstrandum.Bridge.Line.Address

/-!
# The root of the wrapper as the root of a public specification

The root that the wrapper computes from what it links (`lineRoot`, in
`QuodLibrary.Transport.Wrapper`) is the root of the public specification of its deployment
(`Demonstrandum.Public`, `linePublic`): its fields are the fields of the specification, and the
frame of a field is the frame of a chunk (`lineRoot_bytes`). So two purposes of one verifier
give two roots (`lineRoot_purpose`), and two decisions give two roots (`lineRoot_decision`):
the canonical bytes of code in hand are read back, so they tell any two pieces of code apart. An
edit of the private statements of a description alone leaves the programs that the wrapper
links equal, and so the root equal. An edit that also adds a declaration to the vocabulary of
the description does not: the linked programs carry that vocabulary, so the root changes though
no public statement did.

SKELETON: real.
-/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum
open Quod.Datum.Bytes (writeNatural writeBytes)

@[expose] public section

/-- The public specification of a deployment of the wrapper: the version, the canonical bytes
of the wrapper in hand with no root in it, the profile, the sizes (the width and the capacity
of the seed and the number of naturals), no setup, and the purpose. -/
def linePublic (purpose : List UInt8)
    (profile width capacity : Nat) (hearing decision : Resolved) (naturals : Nat)
    (families : List Ty) (queries : List OperationKey) : Public where
  version := lineVersion
  semantics := (lineInstance ByteArray.empty profile width capacity hearing decision naturals
    families queries).write
  profile := writeNatural profile
  sizes := chunkFrames.write [writeNatural width, writeNatural capacity, writeNatural naturals]
  setup := []
  purpose := purpose

end

public section

/-- The frames of chunks are the canonical bytes of each chunk as a sequence of bytes. -/
theorem chunkFrames_write (chunks : List (List UInt8)) :
    chunkFrames.write chunks = chunks.flatMap writeBytes := by
  induction chunks with
  | nil => rfl
  | cons chunk rest ih =>
    rw [Frames.write, ih]
    rfl

/-- The fields of the public specification of a deployment are the fields that the root is
the frames of. -/
theorem linePublic_fields (purpose : List UInt8)
    (profile width capacity : Nat) (hearing decision : Resolved) (naturals : Nat)
    (families : List Ty) (queries : List OperationKey) :
    (linePublic purpose profile width capacity hearing decision naturals families
      queries).fields =
      lineFields purpose profile width capacity hearing decision naturals families queries := by
  simp [linePublic, Public.fields, lineFields, lineSizes, chunkFrames_write]

theorem lineRoot_bytes (purpose : List UInt8)
    (profile width capacity : Nat) (hearing decision : Resolved) (naturals : Nat)
    (families : List Ty) (queries : List OperationKey) :
    (lineRoot purpose profile width capacity hearing decision naturals families
      queries).data.toList =
      (linePublic purpose profile width capacity hearing decision naturals families
        queries).root := by
  simp only [lineRoot, Public.root, chunkFrames_write, linePublic_fields]

/-- Two purposes of one verifier give two roots. -/
theorem lineRoot_purpose {purpose purpose' : List UInt8}
    (different : purpose ≠ purpose') (profile width capacity : Nat)
    (hearing decision : Resolved) (naturals : Nat) (families : List Ty)
    (queries : List OperationKey) :
    lineRoot purpose profile width capacity hearing decision naturals families queries ≠
      lineRoot purpose' profile width capacity hearing decision naturals families
        queries := by
  intro same
  have roots := congrArg (fun root : ByteArray => root.data.toList) same
  simp only [lineRoot_bytes] at roots
  exact different (congrArg Public.purpose (Public.root_injective roots))

/-- Two decisions give two roots. -/
theorem lineRoot_decision (purpose : List UInt8) (profile width capacity : Nat) (hearing : Resolved)
    {decision decision' : Resolved} (different : decision ≠ decision') (naturals : Nat)
    (families : List Ty) (queries : List OperationKey) :
    lineRoot purpose profile width capacity hearing decision naturals families queries ≠
      lineRoot purpose profile width capacity hearing decision' naturals families
        queries := by
  intro same
  have roots := congrArg (fun root : ByteArray => root.data.toList) same
  simp only [lineRoot_bytes] at roots
  have codes := Resolved.write_injective (congrArg Public.semantics (Public.root_injective roots))
  simp only [lineInstance, Resolved.mk.injEq, List.cons.injEq, Prod.mk.injEq] at codes
  exact different codes.2.2.2.2.1.2.1.1

end

end QuodLibrary.Transport
