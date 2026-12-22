module

meta import Quod.Codec.Resolved
import Quod.Codec.Resolved
meta import QuodTests.Support.Deployment
import QuodTests.Support.Deployment
import QuodTests.Support.Expect

/-!
# Tests of the canonical bytes of code in hand

The bytes of some constructors are fixed here, because the identity of code rests on them.
Definitions, packages and code in hand of the deployment examples are read back from their
bytes, by running the reader and, for one, by the law of the reader; bytes that are no
canonical bytes are refused with the reason.
-/

namespace QuodTests.Codec.Resolved

open Quod.Datum QuodTests QuodTests.Deployment

/-- Whether `value` is read back from its canonical bytes, with no byte left: what is read is
written as the bytes it was read from. -/
meta def readsBack {α : Type} (read : Bytes.Reader α) (write : α → List UInt8) (value : α) :
    Bool :=
  match Bytes.readWhole read (write value) with
  | .ok back => write back == write value
  | .error _ => false

/-! ## The bytes of some constructors -/

#guard InterfaceBound.write .sent == [2]
#guard InterfaceUse.write (.hear 3) == [1, 3]
#guard Expression.write (.bytes ⟨#[7, 8]⟩) == [3, 2, 7, 8]
#guard Expression.write (.boolean true) == [2, 1]
#guard Expression.write (.project 4 1) == [5, 4, 1]
#guard Statement.write (.exit .reject) == [3, 1]
#guard Statement.write (.compute .nat (.tuple [0, 1])) == [0, 1, 4, 2, 0, 1]
#guard Body.write (.mk [.exit .stop] 0) == [1, 3, 0, 0]
#guard Signature.write ⟨1, [.bytes], .bool, ⟨[], [.direct 0]⟩⟩ == [1, 1, 3, 0, 0, 1, 0, 0]
#guard (Vocabulary.write ⟨[], [], [], []⟩) == [0, 0, 0, 0]

/-- A package with no operation whose state is a natural, which says that it holds some kinds. -/
meta def least (holds : List (Key × Ty)) : Package where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  naturals := 0
  parameters := []
  state := .nat
  uses := ⟨[], []⟩
  operations := []
  holds := holds

-- What a package holds comes last in its bytes, each kind with the type of the value, and the kinds
-- alone come last in those of its signature. The empty list is a byte too.
#guard (least []).write == [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
#guard (least [(key% "f", .bool)]).write ==
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 102, 0]
#guard (least []).signature.write == [0, 0, 1, 0, 0, 0, 0]
#guard (least [(key% "f", .bool)]).signature.write == [0, 0, 1, 0, 0, 0, 1, 1, 102]
-- Code in hand: the definition's bytes, then the number of its naturals, its families, its
-- bindings, and each filler with its leading naturals.
#guard Resolved.write (.mk Verifier.wrapper 0 [] [] [] []) ==
  Verifier.wrapper.write ++ [0, 0, 0, 0, 0]

/-! ## Reading back -/

#guard gives (Bytes.readWhole Vocabulary.read byteVocabulary.write) byteVocabulary
#guard [Verifier.wrapper, Prover.wrapper].all (readsBack Def.read Def.write)
#guard [receiver, sender].all (readsBack Package.read Package.write)
#guard [verifierPackage, proverPackage].all (readsBack ResolvedPackage.read ResolvedPackage.write)
#guard [unitWitnesses 0, unitWitnesses 3].all (readsBack Resolved.read Resolved.write)

/-- The verifier wrapper of the deployment examples in hand, its last slot filled by `last`:
a tree with fillers of slots and of a package, at leading naturals. -/
def verifierInHand (last : Resolved) : Resolved :=
  .mk Verifier.wrapper 1 [.bytes, .bool, .bool, .tuple [], .tuple []] [[hashOperation.key]]
    [(unitWitnesses 1, [.parameter 0, .literal 2]), (unitWitnesses 0, [.parameter 0]),
      (last, [])]
    [(verifierPackage, [])]

#guard [unitWitnesses 0, unitWitnesses 2, verifierInHand (unitWitnesses 1)].all
  fun last => readsBack Resolved.read Resolved.write (verifierInHand last)

-- Two pieces of code in hand that differ only in a filler have different bytes.
#guard (verifierInHand (unitWitnesses 1)).write != (verifierInHand (unitWitnesses 2)).write

-- By the law of each reader, which the kernel checks at concrete values.
example : Bytes.readWhole Key.read (key% "bytes.concat").write = .ok (key% "bytes.concat") :=
  Key.read_write.readWhole _
example : Bytes.readWhole NatExpr.read (NatExpr.sub (.parameter 1) (.literal 300)).write =
    .ok (.sub (.parameter 1) (.literal 300)) :=
  NatExpr.read_write.readWhole _
example : Bytes.readWhole Size.read (Size.sum (.index 0) (.parameter 0)).write =
    .ok (Size.sum (.index 0) (.parameter 0)) :=
  Size.read_write.readWhole _
example : Bytes.readWhole Ty.read Verifier.result.write = .ok Verifier.result :=
  Ty.read_write.readWhole _
example : Bytes.readWhole Vocabulary.read byteVocabulary.write = .ok byteVocabulary :=
  Vocabulary.read_write.readWhole _
example : Bytes.readWhole Def.read Verifier.wrapper.write = .ok Verifier.wrapper :=
  Def.read_write.readWhole _
example : Bytes.readWhole Package.read receiver.write = .ok receiver :=
  Package.read_write.readWhole _
example : Bytes.readWhole ResolvedPackage.read verifierPackage.write = .ok verifierPackage :=
  ResolvedPackage.read_write.readWhole _
example : Bytes.readWhole Resolved.read (verifierInHand (unitWitnesses 2)).write =
    .ok (verifierInHand (unitWitnesses 2)) :=
  Resolved.read_write.readWhole _
-- The wrappers of the verifier and of the prover differ, and so do their bytes.
example : Verifier.wrapper ≠ Prover.wrapper := fun same =>
  absurd (congrArg Def.write same) (by decide +kernel)
example : unitWitnesses 1 ≠ unitWitnesses 2 := fun same =>
  absurd (congrArg Resolved.write same) (by decide +kernel)

/-! ## Refusals -/

-- A tag that names no constructor is refused with the kind of value that was read.
#guard refuses (Bytes.readWhole Body.read [1, 8]) (.unknownTag "statement" 8)
#guard refuses (Bytes.readWhole Body.read [1, 0, 0, 10]) (.unknownTag "expression" 10)
#guard refuses (Bytes.readWhole Body.read [1, 3, 2]) (.unknownTag "exit" 2)
-- Bytes cut short end too early, and bytes after a value are refused.
#guard refuses (Bytes.readWhole Resolved.read []) .truncated
#guard refuses (Bytes.readWhole Body.read [2, 3, 0]) .truncated
#guard refuses (Bytes.readWhole Body.read [0, 0, 5]) (.trailing 1)
-- A count larger than the bytes left is refused before it is read.
#guard refuses (Bytes.readWhole Body.read [200, 1]) .truncated

end QuodTests.Codec.Resolved
