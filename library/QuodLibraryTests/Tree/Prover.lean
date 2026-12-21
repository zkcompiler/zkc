module

public import QuodLibrary.Tree.Wrapper
public import QuodLibrary.Tree.Spec
public import QuodLibrary.Transport.Spec
public import Quod.Datum.Check.Code
public import Demonstrandum.Semantics.Spec.Eval
public import Demonstrandum.Semantics.Function
public import DemonstrandumTests.Support.Unwritten
public import Demonstrandum.Bridge.Provider.VectorLayout
public import Demonstrandum.Theory.Provider.Tree

/-! The prover that the reader of the tree provider gives, run against the verifier in hand.

The stage is the one of the tree's tests (`QuodLibraryTests.Tree.Provider`), restated here since
that module exports nothing, at a kind of vectors of naturals of a length: a hearer that hears
the handle of a vector and draws a position; a decision that asks the vector at the position.
Its speaking group, written by hand, says its witness, a vector, as the kind's oracle message,
hears the coin and gives the transcript.

The commitment and the record of the prover pass their checks; the commitment makes handles and
the record makes none. The reader gives a prover at the stage and its speaking group, which is
checked code in the vocabulary of the line's unit, the tree's unit and the kind; and none where
the speaking group takes no witness.

The stage is at a kind of three: the tree has depth two, its fourth leaf repeats the third item,
and the decision asks the position drawn twice. A run with no probability: a handler answers the
line's hash and the tree's hashes by fixed functions (those of `QuodLibraryTests.Transport.Run`
and `QuodLibraryTests.Tree.Run`), and an exit ends the run. The prover, at the verifier's root,
gives a proof: the frame of the root of the vector's tree, then the frames of the two openings
that the verifier hears, both at the position asked. The verifier in hand accepts that proof.
The controls: a proof that opens another leaf, with its path, in place of the position asked is
rejected; so is a proof that opens the position asked at a leaf that is not the vector's. Where
the slot's byte decodes to no position, the prover gives no proof.

The code's leaves against the theory's: at the vector of 5, 9 and 4, the theory's tree of the
leaves that the serving of vectors gives (`Demonstrandum.vectorServing`, the fourth leaf the last
item), built by `buildTree` under the same fixed functions, has the root that the code's
commitment says, and its fourth leaf's digest is the sibling that the code's opening says; the
theory's check accepts the opening of the fourth position; and with a zero item in place of the
last at the fourth leaf, the root is another. -/

namespace QuodLibraryTests.Tree.Prover

open Quod.Datum QuodLibrary.Tree Demonstrandum OracleSpec OracleComp

@[expose] public section

/-! ## The stage -/

/-- A kind of vectors of naturals of a length, asked at a position below it. -/
def vectorOf (length : Nat) : KindDecl where
  key := key% "vector"
  statics := ⟨0, []⟩
  payload := .sequence .nat (.literal length)
  index := .bounded (.literal length)
  answer := .nat
  read := Core.sequenceItem.key
  readArgs := ⟨[.literal length], [.nat]⟩

/-- The declarations of the line's unit and of the tree's unit at one byte, and the kind. -/
def jointAt (length : Nat) : Vocabulary :=
  ⟨[], [QuodLibrary.Transport.same, bit, same 1, QuodLibrary.Transport.slot, inside,
      QuodLibrary.Transport.concat, QuodLibrary.Transport.chunked, siblingPlace, positionNatural],
    [QuodLibrary.Transport.hash 1 1, leafHash 1, nodeHash 1], [vectorOf length]⟩

/-- A handle of the kind. -/
def vectorHandle : Ty := .handle (key% "vector") [] []

/-- The transcript of the stage: the handle and a position drawn. -/
def transcriptAt (length : Nat) : Ty := .tuple [vectorHandle, .bounded (.literal length)]

/-- A hearer that hears the handle of a vector and draws a position. -/
def hearerAt (length : Nat) : Resolved :=
  .mk { vocabulary := jointAt length
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit], transcriptAt length,
          ⟨[Core.coin.key, .ofKind (key% "vector") .receive], []⟩⟩
        body := .mk [
          .op vectorHandle (.ofKind (key% "vector") .receive) ⟨[], []⟩ [],
          .op (.bounded (.literal length)) Core.coin.key ⟨[], [.bounded (.literal length)]⟩ [],
          .compute (transcriptAt length) (.tuple [1, 0])] 0 } 0 [] [] [] []

/-- A decision that asks the vector at the position drawn, `asks` times. -/
def decisionAt (length asks : Nat) : Resolved :=
  .mk { vocabulary := jointAt length
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit, transcriptAt length], Core.unit,
          ⟨[.ofKind (key% "vector") .query], []⟩⟩
        body := .mk ([
          .compute vectorHandle (.project 0 0),
          .compute (.bounded (.literal length)) (.project 1 1)] ++
          (List.range asks).map (fun asked =>
            .op .nat (.ofKind (key% "vector") .query) ⟨[], []⟩ [asked + 1, asked]) ++
          [.compute Core.unit (.tuple [])]) 0 } 0 [] [] [] []

/-- The signature of the stage. -/
def stageAt (length : Nat) : DescriptionSignature :=
  ⟨0, [], Core.unit, Core.unit, transcriptAt length, ⟨[.ofKind (key% "vector") .query], []⟩⟩

/-- The witness: a vector of naturals. -/
def vectorAt (length : Nat) : Ty := .sequence .nat (.literal length)

/-- What the speaking group gives: the transcript, the output and no result of a role. -/
def spokenAt (length : Nat) : Ty := .tuple [transcriptAt length, Core.unit, .tuple []]

/-- The speaking group's program: of the claim and a vector, it says the vector as the kind's
oracle message, hears the coin, and gives the transcript. -/
def speakerAt (length : Nat) : Resolved :=
  .mk { vocabulary := jointAt length
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit, vectorAt length], spokenAt length,
          ⟨[.ofKind (key% "vector") .send, Core.getCoin.key], []⟩⟩
        body := .mk [
          .op vectorHandle (.ofKind (key% "vector") .send) ⟨[], []⟩ [0],
          .op (.bounded (.literal length)) Core.getCoin.key ⟨[], [.bounded (.literal length)]⟩
            [],
          .compute (transcriptAt length) (.tuple [1, 0]),
          .compute Core.unit (.tuple []),
          .compute (.tuple []) (.tuple []),
          .compute (spokenAt length) (.tuple [2, 1, 0])] 0 } 0 [] [] [] []

/-- The reader at a slot of one byte, one slot, digests of one byte, at most one handle and two
openings of it. -/
def reader : DeploymentReader := providerReader 1 1 1 1 2

/-- The deployment over the line with the tree provider for the kind. -/
def deployment : Deployment := providerDeployment [] 0 1 1 (key% "vector")

/-- The verifier that the reader gives. -/
def verifyAt (length asks : Nat) : Option Resolved :=
  reader.verifier deployment [] (stageAt length) (hearerAt length) (decisionAt length asks)

/-- The prover that the reader gives. -/
def proveAt (length asks : Nat) : Option Resolved :=
  reader.prover deployment [] (stageAt length) (hearerAt length) (decisionAt length asks)
    (speakerAt length)

/-! ## The packages and the prover, checked -/

/-- The tree's programs at the kind of three, with two openings. -/
abbrev programs : QuodLibrary.Provider.ProverPrograms := treeProverPrograms 0 1 .nat 3 2

example : (QuodLibrary.Provider.commitPackage programs [] 1 (vectorOf 3)).check = .ok () := by
  decide +kernel
example : (QuodLibrary.Provider.recordPackage programs [] 1 2 (vectorOf 3) .nat 3).check =
    .ok () := by
  decide +kernel
example : (QuodLibrary.Provider.commitPackage programs [] 1 (vectorOf 3)).makesNoHandle =
    false := by
  decide +kernel
example : (QuodLibrary.Provider.recordPackage programs [] 1 2 (vectorOf 3) .nat 3).makesNoHandle =
    true := by
  decide +kernel

example : (proveAt 3 2).any (·.checked (jointAt 3)) = true := by decide +kernel
-- Refused: a speaking group that takes no witness.
example : (reader.prover deployment [] (stageAt 3) (hearerAt 3) (decisionAt 3 2)
    (.mk { (match speakerAt 3 with | .mk code .. => code) with
      signature := ⟨0, [Core.unit], spokenAt 3,
        ⟨[.ofKind (key% "vector") .send, Core.getCoin.key], []⟩⟩ } 0 [] [] [] [])).isSome =
    false := by
  decide +kernel

/-! ## A run with no probability -/

/-- The library of the line's unit and of the tree's unit with its reader, at the kind of
three. -/
def library : Library (jointAt 3) where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  units := [QuodLibrary.Transport.entry _ 1 1, entryWithReader _ 1 1 1 1 2]
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check (by decide +kernel)
  supplied := by decide +kernel

variable {v : Vocabulary} (J : Interpretation v)

/-- A digest of one byte in the universal form. -/
def oneByte (byte : Nat) : Val J.carrier := .sequence #[.nat byte]

/-- The sum of bytes from an offset, below 256. -/
def byteSum (offset : Nat) (bytes : List UInt8) : Nat :=
  (bytes.foldl (fun sum byte => sum + byte.toNat) offset) % 256

/-- The byte of a cell of the line at an offset, below 256: the cell's bytes mixed in order, each
step 31 times what came before and the byte, so that two cells whose bytes have the same sum in
another order have other bytes, and then the offset added. -/
def cellByte (offset : Nat) (bytes : List UInt8) : Nat :=
  (bytes.foldl (fun mixed byte => (31 * mixed + byte.toNat) % 256) 0 + offset) % 256

-- Two cells whose bytes have the same sum in another order: the sum does not tell them apart,
-- the cell's byte does.
example : byteSum 0 [1, 2] = byteSum 0 [2, 1] ∧ cellByte 0 [1, 2] ≠ cellByte 0 [2, 1] := by
  decide

/-- The fixed functions at an operation, the reply in the universal form: the line's hash at a
line, of a number of slots of one byte, is the seed whose slot at each place has the byte of the
cell at the offset and the place (`cellByte`); the hash of a leaf is one more than the sum
of its bytes, and of a node three times the left byte, the right byte and seven; none for any
other operation. -/
def answer (offset : Nat) (operation : Operation J) (capacity : Nat := 1) :
    Option (El J.carrier operation.reply) :=
  if operation.declaration.key = (QuodLibrary.Transport.hash 1 capacity).key then
    match encodeAll J.carrier _ operation.arguments with
    | [.bytes line] => decode J.carrier operation.reply
        (.sequence (Array.ofFn (n := capacity) fun place =>
          .sequence #[.nat (cellByte (offset + place.val) line.data.toList)]))
    | _ => none
  else if operation.declaration.key = (leafHash 1).key then
    match encodeAll J.carrier _ operation.arguments with
    | [.bytes bytes] => decode J.carrier operation.reply (oneByte J (byteSum 1 bytes.data.toList))
    | _ => none
  else if operation.declaration.key = (nodeHash 1).key then
    match encodeAll J.carrier _ operation.arguments with
    | [.sequence left, .sequence right] =>
      match left.toList, right.toList with
      | [.nat left], [.nat right] =>
        decode J.carrier operation.reply (oneByte J ((3 * left + right + 7) % 256))
      | _, _ => none
    | _ => none
  else none

/-- What a run leaves: the cells of the line asked, each with the byte of its seed, and the
queries of the tree's hash, a leaf or a node each. -/
abbrev Caches := List (List UInt8 × Nat) × List String

/-- A process run against the fixed functions at an offset of the line's hash and a number of
slots of a line, from what earlier runs left; a cell already asked is not asked again. An exit
ends the run as its outcome, and any other operation is a fault. -/
def runCached (offset : Nat) {α : Type} (p : Process J α) (start : Caches)
    (capacity : Nat := 1) : Except Ending α × Caches :=
  OracleComp.construct (C := fun _ => Caches → Except Ending α × Caches)
    (fun value caches => (.ok value, caches))
    (fun node _ after caches =>
      match node, after with
      | .inl operation, after =>
        match answer J offset operation capacity with
        | some reply =>
          let caches' :=
            if operation.declaration.key = (QuodLibrary.Transport.hash 1 capacity).key then
              match encodeAll J.carrier _ operation.arguments with
              | [.bytes line] =>
                let cell := line.data.toList
                if caches.1.any (·.1 == cell) then caches
                else (caches.1 ++ [(cell, cellByte offset cell)], caches.2)
              | _ => caches
            else
              let tag := if operation.declaration.key = (leafHash 1).key then "leaf" else "node"
              (caches.1, caches.2 ++ [tag])
          after reply caches'
        | none => (.error .fault, caches)
      | .inr which, _ => (.error which, caches)) p start

/-- A process run against the fixed functions, from nothing asked: the outcome of `runCached`. -/
def runFixed (offset : Nat) {α : Type} (p : Process J α) : Except Ending α :=
  (runCached J offset p ([], [])).1

/-- The bytes of the proof that a prover gives on a vector, at an offset of the line's hash;
none where it gives no bytes. -/
def proofOf (prover : Option Resolved) (offset : Nat) (vector : List Nat) :
    Option (List UInt8) :=
  match prover with
  | some prover =>
    match runFixed J offset (meaning J prover [] [.bytes ⟨#[]⟩, .tuple [],
        .sequence (vector.map Val.nat).toArray]) with
    | .ok (.bytes proof) => some proof.data.toList
    | _ => none
  | none => none

/-- The verdict of a verifier on a proof, at an offset: true where it accepts, false where it
rejects, and none where it stops or asks what the fixed functions do not answer. -/
def verdictOn (verifier : Option Resolved) (offset : Nat) (proof : List UInt8) : Option Bool :=
  match verifier with
  | some verifier =>
    match runFixed J offset (meaning J verifier [] [.bytes ⟨#[]⟩, .tuple [],
        .bytes ⟨proof.toArray⟩]) with
    | .ok _ => some true
    | .error .reject => some false
    | _ => none
  | none => none

/-- The prover's proofs on the vector of 5, 9 and 4, at offsets of the line's hash. -/
def proofsAt (offsets : List Nat) : List (Option (List UInt8)) :=
  match proveAt 3 2 with
  | some prover => offsets.map fun offset =>
      proofOf library.interpretation (some prover) offset [5, 9, 4]
  | none => []

/-- The verdicts of the verifier in hand on proofs, at the offset 1. -/
def verdictsAt (proofs : List (List UInt8)) : List (Option Bool) :=
  match verifyAt 3 2 with
  | some verifier => proofs.map (verdictOn library.interpretation (some verifier) 1)
  | none => []

-- The proof at the offset 1: the frame of the root's digest, 139, written in two bytes, which is
-- the node of 35, the node of the leaves' digests 6 and 10 of 5 and 9, and 27, the node of the
-- leaf's digest 5 of 4 and of its repeat; then the frames of the two openings, each the
-- position, the leaf and the digests of its path from the leaf up. The coin is the position 2,
-- which the decision asks twice, so both openings are at it. At the offset 2 the slot's byte
-- reduces to the position 0, and the proof opens that leaf, 5, with its path: no byte misses.
example : proofsAt [1, 2] = [some [2, 139, 1, 4, 2, 4, 5, 35, 4, 2, 4, 5, 35],
    some [2, 139, 1, 4, 0, 5, 10, 27, 4, 0, 5, 10, 27]] := by
  decide +kernel

-- **The verifier in hand accepts the prover's proof**, the first; the controls: a proof that
-- opens another leaf, the position 0 with its path, in place of the position asked is rejected,
-- since no opening holds the position asked; and so is a proof that opens the position asked at
-- a leaf that is not the vector's there, since its path does not climb to the root.
example : verdictsAt [[2, 139, 1, 4, 2, 4, 5, 35, 4, 2, 4, 5, 35],
    [2, 139, 1, 4, 0, 5, 10, 27, 4, 0, 5, 10, 27],
    [2, 139, 1, 4, 2, 9, 5, 35, 4, 2, 9, 5, 35]] = [some true, some false, some false] := by
  decide +kernel

/-! ## The code's leaves against the theory's

The theory's tree of the leaves that the serving of vectors gives a payload
(`Demonstrandum.vectorServing` over universal values, each leaf written in the format of the
profile 0), built by `buildTree` under the same fixed functions as the code's hashes. -/

/-- The kind's label. -/
abbrev vectorLabel : OracleLabel := ⟨key% "vector", [], []⟩

theorem vectorServed : servesItems (jointAt 3) (key% "vector") vectorLabel = true := by
  decide +kernel

/-- The leaves that the serving gives a vector of three naturals. -/
noncomputable def servingLeaves (payload : Fin 3 → Nat) :
    Fin (2 ^ vectorDepth (jointAt 3) vectorLabel) → Val library.interpretation.carrier :=
  (vectorServing library.interpretation (LeafFormat.universal _) (key% "vector")).leaves
    ⟨vectorLabel, vectorServed⟩ payload

/-- A leaf's bytes: the format of the natural that it holds at the profile 0. -/
def leafBytes : Val library.interpretation.carrier → ByteArray
  | .nat item => ⟨(writeValue library.interpretation.formats 0 .nat item).toArray⟩
  | _ => ⟨#[]⟩

/-- A digest of one byte. -/
def digestOf (byte : Nat) : Digest 1 := fun _ => ⟨byte % 256, Nat.mod_lt _ (by decide)⟩

/-- The fixed functions as the theory's hash: of a leaf, one more than the sum of its bytes; of
a node, three times the left byte, the right byte and seven. -/
def fixedHash : QueryImpl (TreeHash ByteArray (Digest 1)) Id := ⟨fun asked =>
  match asked with
  | .inl bytes => digestOf (byteSum 1 bytes.data.toList)
  | .inr (left, right) => digestOf (3 * (left 0).val + (right 0).val + 7)⟩

/-- The theory's tree of a vector of leaves of depth two. -/
def theoryTree (leaves : Fin (2 ^ 2) → Val library.interpretation.carrier) :
    DigestTree (Digest 1) 2 :=
  simulateQ fixedHash (buildTree 2 fun position => leafBytes (leaves position))

/-- The root's byte of the theory's tree of the serving's leaves of a vector. -/
noncomputable def theoryRoot (payload : Fin 3 → Nat) : Nat :=
  ((theoryTree (servingLeaves payload)).digest 0).val

-- The tree has depth two, and its fourth leaf holds the last item.
example : vectorDepth (jointAt 3) vectorLabel = 2 := by decide +kernel
example : leafBytes (servingLeaves ![5, 9, 4] ⟨3, by decide⟩) = leafBytes (.nat 4) := by
  decide +kernel
-- **The theory's root is the root that the code's commitment says**, 139 in the proof above,
-- and the fourth leaf's digest is 5, the sibling that the code's opening of the position 2
-- says.
example : theoryRoot ![5, 9, 4] = 139 := by decide +kernel
example : byteSum 1 (leafBytes (servingLeaves ![5, 9, 4] ⟨3, by decide⟩)).data.toList = 5 := by
  decide +kernel
-- Two vectors with one root under the fixed functions: at them the payloads committed have one
-- handle, the case that the law of the prover's code leaves out.
example : theoryRoot ![0, 0, 64] = theoryRoot ![0, 0, 0] := by decide +kernel
-- The theory's check accepts the opening of the fourth position with its siblings from the
-- root down, as the theory's tree gives them.
example : (simulateQ fixedHash (checkOpening (Leaf := ByteArray) (Digest := Digest 1)
    ⟨id, some, fun _ => rfl⟩ 2 ((theoryTree (servingLeaves ![5, 9, 4])).digest)
    ⟨3, leafBytes (.nat 4), (theoryTree (servingLeaves ![5, 9, 4])).siblings 3⟩).run).isSome =
    true := by
  decide +kernel
-- The control: with a zero item in place of the last at the fourth leaf, the root is another.
example : ((theoryTree fun position =>
    if position.val = 3 then .nat 0 else servingLeaves ![5, 9, 4] position).digest 0).val ≠
      139 := by
  decide +kernel

end

end QuodLibraryTests.Tree.Prover
