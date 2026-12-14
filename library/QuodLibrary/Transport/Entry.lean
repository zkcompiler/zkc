module

public import QuodLibrary.Transport.Datum
public import Demonstrandum.Bridge.Address

/-!
# The wrapper in hand, at the root of its deployment

The wrapper holds the root of its deployment and computes it from what it links: the root is
the frames of the public specification of the deployment (`Demonstrandum.Public`), whose
public semantics is the canonical bytes of the wrapper in hand with no root in it, and whose
profile and sizes are the profile of the formats and the width and capacity of the seed and
the number of naturals. The root is built before its bytes are embedded, so it is no digest of
a verifier that holds it. Two purposes of one verifier give two roots (`lineRoot_purpose`),
and two decisions give two roots where the canonical bytes of code tell them apart
(`lineRoot_decision`).

The canonical bytes of code in hand are a parameter (`code`): no writer of definitions and of
code in hand exists yet. A private edit of a description leaves the programs that the wrapper
links equal, and so the root equal, at every writer.

SKELETON: real at a given writer of code. Owed: the canonical bytes of code in hand, with
their read back, which makes `code` injective and removes the parameter.
-/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum
open Quod.Datum.Bytes (writeNatural)

@[expose] public section

/-- The version of the encoding of the line. -/
def lineVersion : List UInt8 := [1]

/-- The public specification of a deployment of the wrapper: the version, the canonical bytes
of the wrapper in hand with no root in it, the profile, the sizes (the width and the capacity
of the seed and the number of naturals), no setup, and the purpose. -/
def linePublic (code : Resolved → List UInt8) (purpose : List UInt8)
    (profile width capacity : Nat) (hearing decision : Resolved) (naturals : Nat)
    (families : List Ty) (queries : List OperationKey) : Public where
  version := lineVersion
  semantics := code (lineInstance ByteArray.empty profile width capacity hearing decision
    naturals families queries)
  profile := writeNatural profile
  sizes := chunkFrames.write [writeNatural width, writeNatural capacity, writeNatural naturals]
  setup := []
  purpose := purpose

/-- The root of a deployment of the wrapper. -/
def lineRoot (code : Resolved → List UInt8) (purpose : List UInt8)
    (profile width capacity : Nat) (hearing decision : Resolved) (naturals : Nat)
    (families : List Ty) (queries : List OperationKey) : ByteArray :=
  ⟨(linePublic code purpose profile width capacity hearing decision naturals families
    queries).root.toArray⟩

/-- The verifier in hand: the wrapper at the root that it computes from what it links. -/
def lineEntry (code : Resolved → List UInt8) (purpose : List UInt8)
    (profile width capacity : Nat) (hearing decision : Resolved) (naturals : Nat)
    (families : List Ty) (queries : List OperationKey) : Resolved :=
  lineInstance
    (lineRoot code purpose profile width capacity hearing decision naturals families queries)
    profile width capacity hearing decision naturals families queries

end

public section

theorem lineRoot_bytes (code : Resolved → List UInt8) (purpose : List UInt8)
    (profile width capacity : Nat) (hearing decision : Resolved) (naturals : Nat)
    (families : List Ty) (queries : List OperationKey) :
    (lineRoot code purpose profile width capacity hearing decision naturals families
      queries).data.toList =
      (linePublic code purpose profile width capacity hearing decision naturals families
        queries).root := by
  simp [lineRoot]

/-- Two purposes of one verifier give two roots. -/
theorem lineRoot_purpose (code : Resolved → List UInt8) {purpose purpose' : List UInt8}
    (different : purpose ≠ purpose') (profile width capacity : Nat)
    (hearing decision : Resolved) (naturals : Nat) (families : List Ty)
    (queries : List OperationKey) :
    lineRoot code purpose profile width capacity hearing decision naturals families queries ≠
      lineRoot code purpose' profile width capacity hearing decision naturals families
        queries := by
  intro same
  have roots := congrArg (fun root : ByteArray => root.data.toList) same
  simp only [lineRoot_bytes] at roots
  exact different (congrArg Public.purpose (Public.root_injective roots))

/-- Two decisions give two roots where the canonical bytes of code are injective. -/
theorem lineRoot_decision {code : Resolved → List UInt8} (canonical : Function.Injective code)
    (purpose : List UInt8) (profile width capacity : Nat) (hearing : Resolved)
    {decision decision' : Resolved} (different : decision ≠ decision') (naturals : Nat)
    (families : List Ty) (queries : List OperationKey) :
    lineRoot code purpose profile width capacity hearing decision naturals families queries ≠
      lineRoot code purpose profile width capacity hearing decision' naturals families
        queries := by
  intro same
  have roots := congrArg (fun root : ByteArray => root.data.toList) same
  simp only [lineRoot_bytes] at roots
  have codes := canonical (congrArg Public.semantics (Public.root_injective roots))
  simp only [lineInstance, Resolved.mk.injEq, List.cons.injEq, Prod.mk.injEq] at codes
  exact different codes.2.2.2.2.1.2.1.1

end

end QuodLibrary.Transport
