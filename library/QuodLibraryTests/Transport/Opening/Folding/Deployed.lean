module

public import QuodLibraryTests.Transport.Opening.Folding.Datum
public import QuodLibrary.Transport.Opening.Datum
public import QuodLibrary.Commitment.Datum
public import QuodLibrary.HashTree.Prover.Datum
public import QuodLibrary.Flat.Prover.Datum

/-! The folding description deployed at the two wrappers in hand, with a commitment for each kind:
a flat hash for a layer and a hash tree for the matrix, both at digests of one byte, over the line
at slots of one byte and blocks of four coins.

The vocabulary is what the line's unit and the units of the two commitments declare together beside
the two kinds: the hash of the line, the three hashes of the commitments, and the digests of each as
a type. The description is checked in it and gives a hearer, a decision and the program of the
speaking group; the code of each commitment serves its kind, and so does what a prover runs of it
(`runs`); and the verifier and the sender in hand around them are checked programs at the three
naturals. -/

namespace QuodLibraryTests.Transport.Opening.Folding

open Quod.Datum Quod.Datum.Binders QuodLibrary QuodLibrary.Commitment QuodLibrary.Transport

@[expose] public section

/-- The vocabulary of the deployment: the line at slots of one byte and blocks of four coins, the
flat hash for a layer and the tree for the matrix, and the two kinds. -/
def vocabulary : Vocabulary :=
  UnitData.vocabulary [layer, matrix]
    [Transport.declarations 1 4, Flat.declarations layer.key 1, HashTree.declarations matrix.key 1]

/-- The shape of the matrix's tree. -/
def layout : HashTree.Layout := (HashTree.shape? matrix).get (by decide +kernel)

/-- The commitments as a prover has them: a flat hash for a layer, a hash tree for the matrix. -/
def committed : List CommittingUse :=
  [⟨⟨layer, Flat.code layer.key 0 1 [] [] layer⟩, Flat.committing layer.key 0 1 [] [] layer⟩,
    ⟨⟨matrix, HashTree.code matrix.key 0 1 [] matrix layout⟩,
      HashTree.committing matrix.key 0 1 [] matrix layout⟩]

/-- The commitments as a verifier has them. -/
def uses : List Use := checkedUses committed

/-- What a prover runs of a use of these: of a layer the programs of the flat hash, of the matrix
those of the tree. -/
def runs (use : Use) : CommittingCode :=
  if use.kind.key = layer.key then Flat.committing layer.key 0 1 [] [] layer
  else HashTree.committing matrix.key 0 1 [] matrix layout

theorem committed_eq : committingUses runs uses = committed := by
  have first : runs ⟨layer, Flat.code layer.key 0 1 [] [] layer⟩ =
      Flat.committing layer.key 0 1 [] [] layer := ite_eq_left rfl
  have second : runs ⟨matrix, HashTree.code matrix.key 0 1 [] matrix layout⟩ =
      HashTree.committing matrix.key 0 1 [] matrix layout := ite_eq_right (by decide +kernel)
  simp only [committingUses, uses, checkedUses, committed, List.map_cons, List.map_nil, first,
    second]

/-- The hearer of the description. -/
def hearer : Resolved := (foldingLinked.hearer? vocabulary).get (by decide +kernel)

/-- The decision of the description. -/
def decision : Resolved := (foldingLinked.program? vocabulary .decide).get (by decide +kernel)

/-- The program of the speaking group, the prover alone. -/
def speaker : Resolved := (foldingLinked.program? vocabulary (.live [0])).get (by decide +kernel)

/-- The reader of the setups: neither commitment has one. -/
def reader : Resolved := .mk ((setupsDef? vocabulary 3 Core.unit uses [none, none]).get
  (by decide +kernel)) 0 [] [] [] []

/-- The root of the line. -/
def root : ByteArray := ⟨#[9]⟩

/-- The verifier in hand. -/
def verifierCode : Resolved :=
  verifierInHand vocabulary uses root 0 1 4 hearer decision reader 3 [unit, transcript, unit]

/-- The sender in hand. -/
def senderCode : Resolved :=
  senderInHand vocabulary committed [] root 0 1 4 speaker decision reader 3 [0, 1]
    [unit, witness, transcript, unit, .tuple [unit]]

example : uses.map (fun use => use.code.serves vocabulary use.kind) = [true, true] := by
  decide +kernel
example : uses.map (fun use => (runs use).serves use.code vocabulary use.kind) = [true, true] := by
  decide +kernel
example : foldingLinked.checked vocabulary = true := by decide +kernel
example : [hearer, decision, speaker].map (·.checked vocabulary true) = [true, true, true] := by
  decide +kernel
example : [verifierCode, senderCode].map (·.checked vocabulary false) = [true, true] := by
  decide +kernel
example : speaker.signature.parameters = [unit, witness] ∧
    speaker.signature.result = .tuple [transcript, unit, .tuple [unit]] := by decide +kernel

end

end QuodLibraryTests.Transport.Opening.Folding
