module

public import QuodLibraryTests.Transport.Opening.Folding.Deployed
public import QuodLibrary.Transport.Opening.Spec
public import QuodLibrary.HashTree.Spec
public import Demonstrandum.Semantics.Spec.Eval
public import Demonstrandum.Semantics.Function
public import Demonstrandum.Statement.Supplied
public import QuodLibraryTests.Support.Line

/-! Runs of the folding description in the two wrappers in hand, at functions in the place of the
four hashes.

**Run.** At a matrix of one row and two columns, and at one of two rows and four columns, the
sender in hand writes a proof and the verifier in hand accepts it, at each of several offsets of the
line's hash; so it is at eight columns of one row with four samples, at no round, and at no row and
no sample.

**Control.** Each byte of an honest proof changed gives a proof that is refused, and so do a byte
more, a byte less, the proof at another offset of the line's hash and at another count of
samples. -/

namespace QuodLibraryTests.Transport.Opening.Folding

open Quod.Datum QuodLibrary QuodLibrary.Commitment QuodLibrary.Transport Demonstrandum OracleSpec
  OracleComp

@[expose] public section

/-- The unit that declares a kind. -/
def kindUnit (kind : KindDecl) : UnitSpec (fun _ => Unit) where
  declarations := ⟨⟨kind.key, 1⟩, ⟨[], [], [], [kind]⟩, ⟨[], [], [], [kind]⟩⟩
  functions := ()

/-- The unit of the flat hash of a layer. -/
def flatUnit : UnitSpec (fun _ => Unit) where
  declarations := ⟨⟨key% "layer.flat", 1⟩, ⟨[], [], [Flat.payloadHash layer.key 1], []⟩,
    ⟨[], [], [Flat.payloadHash layer.key 1], []⟩⟩
  functions := ()

/-- The library of the deployment's vocabulary: the line, the flat hash, the tree and the two
kinds. -/
def library : Library vocabulary where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  units := [Transport.entry _ 1 4, flatUnit, HashTree.entry _ matrix.key 1, kindUnit layer,
    kindUnit matrix]
  formats := SuppliedType.formats []
  readers := ReadersAligned.of_check (by decide +kernel)
  supplied := by decide +kernel

/-- The interpretation of the library. -/
abbrev J := library.interpretation

example : Ownership.valid vocabulary library.declarations = true := by decide +kernel

/-- A digest of one byte. -/
def oneByte (byte : Nat) : Val J.carrier := .sequence #[.nat byte]

/-- A byte of some bytes, from a start. -/
def mixed (start : Nat) (bytes : List UInt8) : Nat :=
  bytes.foldl (fun sum byte => (sum * 3 + byte.toNat + 1) % 256) start

/-- The functions in the place of the hashes, at an offset of the line's: the line's hash gives
four slots, the flat hash and the hash of a leaf a byte of their bytes each, and the hash of a node
a byte of its two digests. -/
def answer (offset : Nat) (operation : Operation J) : Option (El J.carrier operation.reply) :=
  let key := operation.declaration.key
  match encodeAll J.carrier _ operation.arguments with
  | [.bytes bytes] =>
    if key = (Transport.hash 1 4).key then
      decode J.carrier operation.reply
        (.sequence (Array.ofFn (n := 4) fun place =>
          .sequence #[.nat (cellByte (offset + 7 * place.val) bytes.data.toList)]))
    else if key = (Flat.payloadHash layer.key 1).key then
      decode J.carrier operation.reply (oneByte (mixed 11 bytes.data.toList))
    else if key = (HashTree.leafHash matrix.key 1).key then
      decode J.carrier operation.reply (oneByte (mixed 5 bytes.data.toList))
    else none
  | [.sequence left, .sequence right] =>
    match left.toList, right.toList with
    | [.nat left], [.nat right] =>
      if key = (HashTree.nodeHash matrix.key 1).key then
        decode J.carrier operation.reply (oneByte ((3 * left + right + 7) % 256))
      else none
    | _, _ => none
  | _ => none

/-- The run of a process at those functions. -/
def run (offset : Nat) {α : Type} (p : Process J α) : Except Ending α :=
  OracleComp.construct (C := fun _ => Except Ending α)
    (fun value => .ok value)
    (fun node _ after =>
      match node, after with
      | .inl operation, after =>
        match answer offset operation with
        | some reply => after reply
        | none => .error .fault
      | .inr which, _ => .error which) p

/-- A matrix, of its columns. -/
def matrixOf (columns : List (List Nat)) : Val J.carrier :=
  .sequence (columns.map fun column => Val.sequence (column.map Val.nat).toArray).toArray

/-- The proof that the sender in hand writes of a matrix, at the three naturals. -/
def proofOf (offset : Nat) (naturals : List Nat) (columns : List (List Nat)) :
    Option (List UInt8) :=
  match run offset (meaning J senderCode naturals [.bytes ⟨#[]⟩, .tuple [], matrixOf columns]) with
  | .ok (.bytes proof) => some proof.data.toList
  | _ => none

/-- The verdict of the verifier in hand on a proof, at the three naturals. -/
def verdictOf (offset : Nat) (naturals : List Nat) (proof : List UInt8) : Option Bool :=
  match run offset (meaning J verifierCode naturals
      [.bytes ⟨#[]⟩, .tuple [], .bytes ⟨proof.toArray⟩]) with
  | .ok _ => some true
  | .error .reject => some false
  | _ => none

/-- The verdicts on an honest proof at each of a count of offsets. -/
def honest (offsets : Nat) (naturals : List Nat) (columns : List (List Nat)) :
    List (Option Bool) :=
  (List.range offsets).map fun offset =>
    (proofOf offset naturals columns).bind (verdictOf offset naturals)

/-- The verdicts on an honest proof with each of its bytes changed in turn. -/
def changed (offset : Nat) (naturals : List Nat) (columns : List (List Nat)) :
    List (Option Bool) :=
  match proofOf offset naturals columns with
  | some proof => (List.range proof.length).map fun place =>
      verdictOf offset naturals (proof.set place (proof.getD place 0 + 1))
  | none => []

/-! ## Run -/

-- One round, one row, one sample: the proof at four offsets of the line's hash.
example : (List.range 4).map (proofOf · [1, 1, 1] [[5], [9]]) =
    [some [1, 95, 1, 127, 1, 122, 2, 5, 25, 4, 5, 9, 5, 9],
      some [1, 95, 1, 127, 2, 131, 1, 2, 5, 25, 4, 5, 9, 5, 9],
      some [1, 95, 1, 127, 2, 140, 1, 2, 5, 25, 4, 5, 9, 5, 9],
      some [1, 95, 1, 127, 1, 5, 2, 5, 25, 4, 5, 9, 5, 9]] := by decide +kernel
example : honest 4 [1, 1, 1] [[5], [9]] = List.replicate 4 (some true) := by decide +kernel

-- Two rounds, two rows, two samples.
example : proofOf 0 [2, 2, 2] [[5, 1], [2, 3], [7, 0], [1, 1]] =
    some [1, 33, 1, 108, 2, 219, 1, 2, 133, 30, 4, 5, 1, 58, 14, 6, 71, 31, 71, 31, 98, 15, 8, 222,
      2, 233, 1, 222, 2, 233, 1, 4, 1, 1, 70, 4, 6, 98, 15, 71, 31, 98, 15, 8, 222, 2, 233, 1, 222,
      2, 233, 1] := by decide +kernel
example : honest 3 [2, 2, 2] [[5, 1], [2, 3], [7, 0], [1, 1]] = List.replicate 3 (some true) := by
  decide +kernel

-- Three rounds, one row, four samples; no round; no row and no sample.
example : honest 2 [3, 1, 4] [[5], [2], [7], [1], [0], [9], [300], [4]] =
    List.replicate 2 (some true) := by decide +kernel
example : honest 2 [0, 1, 1] [[5]] = List.replicate 2 (some true) := by decide +kernel
example : honest 2 [3, 0, 0] [[], [], [], [], [], [], [], []] = List.replicate 2 (some true) := by
  decide +kernel

/-! ## Control -/

-- Each byte of an honest proof changed: refused.
example : changed 0 [1, 1, 1] [[5], [9]] = List.replicate 14 (some false) := by decide +kernel
example : changed 0 [2, 2, 2] [[5, 1], [2, 3], [7, 0], [1, 1]] =
    List.replicate 52 (some false) := by decide +kernel

-- No byte, a byte more, a byte less, another offset of the line's hash, another count of samples:
-- refused.
example : verdictOf 0 [1, 1, 1] [] = some false := by decide +kernel
example : [verdictOf 0 [1, 1, 1] [1, 95, 1, 127, 1, 122, 2, 5, 25, 4, 5, 9, 5, 9, 0],
    verdictOf 0 [1, 1, 1] [1, 95, 1, 127, 1, 122, 2, 5, 25, 4, 5, 9, 5],
    verdictOf 1 [1, 1, 1] [1, 95, 1, 127, 1, 122, 2, 5, 25, 4, 5, 9, 5, 9],
    verdictOf 0 [1, 1, 2] [1, 95, 1, 127, 1, 122, 2, 5, 25, 4, 5, 9, 5, 9]] =
      List.replicate 4 (some false) := by decide +kernel

end

end QuodLibraryTests.Transport.Opening.Folding
