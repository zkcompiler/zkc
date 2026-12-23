module

public import QuodLibraryTests.Transport.Opening.Refused
public import QuodLibrary.HashTree.Present
public import QuodLibrary.Transport.Line
public import Demonstrandum.Semantics.Checked.EffectBound
public import Quod.Bytes.Natural.Laws
public import DemonstrandumTests.Support.KernelRfl

/-! At the tree and at the payload in the clear, at the stage of `Run`: a value of each structure
and a proof of each hypothesis that the laws of the commitments take.

Each of the two uses serves one label (`One`), and a fact of every label holds where it holds at
that label and at the labels whose commitment and evidence have the empty type (`every`). The
occurrences and the commitments are read back from their bytes and said by the line
(`Tree.exact`, `Tree.said`, `Clear.exact`, `Clear.said`), and the formats of the stage read no
primitive type (`canonical`). The library of the stage owns the declarations of the use (`stage`,
`stage_valid`), and gives the line's installation and the tree's (`install`, `tree_installed`).
The programs of the stage perform only their own operations (`hearer_only`, `decision_only`,
`speaker_only`). At each use the code of the setups gives the unit at any claim
(`Tree.carried`, `Clear.carried`), the code of the use serves its kind as declared, and the two
packages check and are installed (`Tree.installed`, `Tree.commits_installed`, `Clear.installed`,
`Clear.commits_installed`). -/

@[expose] public section

namespace QuodLibraryTests.Commitment.Premises

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment QuodLibrary.Transport
open QuodLibraryTests.VectorStage (vectorOf jointAt hearerAt decisionAt speakerAt library vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)


/-- The interpretation of the stage of `Run`. -/
abbrev J := Run.J

/-! ## The labels -/

/-- At a label that no use serves the commitment and the evidence have the empty type. -/
theorem unserved_types {uses : List Use} {label : OracleLabel}
    (unserved : (groundsOf uses).serves label = false) :
    (groundsOf uses).com label = .variant [] ∧ (groundsOf uses).evidence label = .variant [] := by
  simp only [groundsOf, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at unserved ⊢
  simp only [unserved, and_self]

/-- Uses that serve one label: one use, of the kind of the key `vector` with no natural. -/
class One (uses : List Use) : Prop where
  /-- The uses are one use, of the kind of the key `vector` with no natural. -/
  one : uses.map (fun use => (use.kind.key, use.kind.statics.naturals)) = [(key% "vector", 0)]

/-- The use of the tree serves one label. -/
instance : One Run.uses := ⟨by decide +kernel⟩
/-- The use of the payload in the clear serves one label. -/
instance : One Run.clear := ⟨by decide +kernel⟩

/-- A fact of every label: at the one served, and at those with the empty types. -/
theorem every {uses : List Use} [One uses] {motive : OracleLabel → Prop} (here : motive served)
    (elsewhere : ∀ label, (groundsOf uses).com label = .variant [] →
      (groundsOf uses).evidence label = .variant [] → motive label) (label : OracleLabel) :
    motive label := by
  cases serves : (groundsOf uses).serves label with
  | true => rw [only_served uses One.one serves]; exact here
  | false => exact elsewhere label (unserved_types serves).1 (unserved_types serves).2

/-- A label with a commitment is the one served. -/
theorem at_served {uses : List Use} [One uses] {label : OracleLabel}
    (com : ComOf J (groundsOf uses) label) : label = served :=
  only_served uses One.one (groundsOf_only J uses label com)

/-! ## The formats: `exact`, `said`, `canonical` -/

/-- A type whose values are read back before any bytes. -/
def Back (type : GroundTy) : Prop := ∀ (value : El J.carrier type) (rest : List UInt8),
  readValue J.formats 0 type (writeValue J.formats 0 type value ++ rest) = some (value, rest)

/-- A natural is read back before any bytes. -/
theorem back_nat : Back .nat := Quod.Datum.Bytes.readNatural_writeNatural

/-- A sequence of a type whose values are read back is read back. -/
theorem back_sequence {length : Nat} {item : GroundTy} (each : Back item) :
    Back (.sequence length fun _ => item) :=
  readValue_writeValue_sequence J.formats 0 fun _ => each

/-- The unit is read back before any bytes. -/
theorem back_unit : Back (.tuple []) := fun _ _ => rfl

/-- A pair of two types whose values are read back is read back. -/
theorem back_pair {first second : GroundTy} (one : Back first) (two : Back second) :
    Back (.tuple [first, second]) := by
  rintro ⟨left, right, ⟨⟩⟩ rest
  simp only [writeValue, readValue, writeAll, readAll, List.append_nil, List.append_assoc,
    one left, two right]
  rfl

/-- A value of a type whose values are read back is read from the chunk of its bytes. -/
theorem chunk_back {type : GroundTy} (back : Back type) (value : El J.carrier type) :
    chunkReader J 0 type (writeValue J.formats 0 type value) = some value := by
  have read := back value []
  rw [List.append_nil] at read
  unfold chunkReader
  rw [read]

/-- The formats of the stage read no primitive type. -/
theorem canonical : J.formats.canonical 0 := by
  intro key bytes value rest found
  cases found

/-- Where the evidence at a label has the empty type, an occurrence at the label has no value. -/
theorem occurrence_empty {uses : List Use} {label : OracleLabel}
    (none : (groundsOf uses).evidence label = .variant []) :
    El J.carrier ((groundsOf uses).occurrence (v := jointAt 3) label) → False := by
  unfold Grounds.occurrence
  rw [none]
  exact fun value => nomatch value.2.1

/-- An occurrence at every label is read from the chunk of its bytes, where an occurrence at the
label served is read back. -/
theorem exact_of {uses : List Use} [One uses]
    (back : Back ((groundsOf uses).occurrence (v := jointAt 3) served)) :
    ∀ label (value : El J.carrier ((groundsOf uses).occurrence (v := jointAt 3) label)),
      chunkReader J 0 _ (writeValue J.formats 0 _ value) = some value :=
  every (uses := uses) (chunk_back back) fun _ _ none value => (occurrence_empty none value).elim

/-- **What the types of the uses satisfy at the profile 0**, where at the label served the line's
`send` and `receive` admit the commitment and the occurrence, and the commitment is read back. -/
theorem said_of {uses : List Use} [One uses]
    (com : admits (jointAt 3) Core.send [] [(groundsOf uses).com served] = true ∧
      admits (jointAt 3) Core.receive [] [(groundsOf uses).com served] = true)
    (occurrence : admits (jointAt 3) Core.send []
        [(groundsOf uses).occurrence (v := jointAt 3) served] = true ∧
      admits (jointAt 3) Core.receive []
        [(groundsOf uses).occurrence (v := jointAt 3) served] = true)
    (back : Back ((groundsOf uses).com served)) : (groundsOf uses).Said J 0 where
  com := every (uses := uses) (fun _ => com) fun _ none _ has => by
    rw [none] at has
    exact has.elim fun value => nomatch value
  occurrence := every (uses := uses) (fun _ => occurrence) fun _ _ none has =>
    has.elim fun value => (occurrence_empty none value).elim
  written := every (uses := uses) (chunk_back back) fun label none _ com => by
    unfold ComOf at com
    rw [none] at com
    exact nomatch com

/-- A digest of the tree is read back before any bytes. -/
theorem back_digest : Back (HashTree.digestType 1) :=
  HashTree.digest_readsBefore J.formats 0 1

namespace Tree

/-- An occurrence of the tree at every label is read from the chunk of its bytes. -/
theorem exact :
    ∀ label (value : El J.carrier ((groundsOf Run.uses).occurrence (v := jointAt 3) label)),
    chunkReader J 0 _ (writeValue J.formats 0 _ value) = some value :=
  exact_of (back_pair back_nat (back_sequence (length := 2) back_digest))

/-- What the types of the tree satisfy at the profile 0. -/
theorem said : (groundsOf Run.uses).Said J 0 :=
  said_of (by decide +kernel) (by decide +kernel) back_digest

end Tree

namespace Clear

/-- An occurrence of the payload in the clear at every label is read from the chunk of its bytes.
-/
theorem exact :
    ∀ label (value : El J.carrier ((groundsOf Run.clear).occurrence (v := jointAt 3) label)),
    chunkReader J 0 _ (writeValue J.formats 0 _ value) = some value :=
  exact_of (back_pair back_nat back_unit)

/-- What the types of the payload in the clear satisfy at the profile 0. -/
theorem said : (groundsOf Run.clear).Said J 0 :=
  said_of (by decide +kernel) (by decide +kernel) (back_sequence (length := 3) back_nat)

end Clear

/-! ## The library and the line -/

/-- The declarations at the use of the stage: its kind, and the tree's two hashes at the kind's
key. -/
def useDeclarations : Vocabulary :=
  ⟨[], [], [HashTree.leafHash vectorUse 1, HashTree.nodeHash vectorUse 1], [Run.kind]⟩

/-- The unit that owns the declarations at the use of the stage. The library of the tests owns
none of them, and then its assembly is not valid: every declaration of a vocabulary is owned by
one unit. -/
def kindUnit : UnitSpec library.carrier where
  declarations := ⟨⟨key% "vector", 1⟩, useDeclarations, useDeclarations⟩
  functions := ()

/-- The library of the stage, valid. -/
def stage : Library (jointAt 3) where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  units := library.units ++ [kindUnit]
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check (by decide +kernel)
  supplied := by decide +kernel

/-- The interpretation of `stage` is `J`. -/
theorem stage_interpretation : stage.interpretation = J := rfl

/-- Every declaration of the vocabulary is owned by one unit of `stage`. -/
theorem stage_valid : Ownership.valid (jointAt 3) stage.declarations = true := by decide +kernel
/-- The library of the tests does not own every declaration of the vocabulary. -/
theorem library_invalid : Ownership.valid (jointAt 3) library.declarations = false := by
  decide +kernel

/-- The line's installation at the width 1 and the capacity 1, from `stage`. -/
theorem install : QuodLibrary.Transport.LineInstallation J 1 1 :=
  QuodLibrary.Transport.LineInstallation.ofLibrary stage stage_valid (by decide +kernel)
    (List.Mem.head _)

/-- The tree's installation at the use of the stage, at the width 1. -/
theorem tree_installed : HashTree.TreeInstallation J vectorUse 1 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## The programs of the stage: what they perform -/

/-- The hearer of the stage performs only the coin and the `receive` of the kind. -/
theorem hearer_only (stated : Val J.carrier) :
    Effects.Only [Core.coin.key, .ofKind (key% "vector") .receive]
      (meaning J (hearerAt 3) [] [stated]) :=
  Effects.of_checked J true (hearerAt 3) (by decide +kernel) [] [stated]

/-- The decision of the stage performs only the `query` of the kind. -/
theorem decision_only (stated view : Val J.carrier) :
    Effects.Only [.ofKind (key% "vector") .query] (meaning J (decisionAt 3 2) [] [stated, view]) :=
  Effects.of_checked J true (decisionAt 3 2) (by decide +kernel) [] [stated, view]

/-- The speaker of the stage performs only the `send` of the kind and `getCoin`. -/
theorem speaker_only (stated known : Val J.carrier) :
    Effects.Only [.ofKind (key% "vector") .send, Core.getCoin.key]
      (meaning J (speakerAt 3) [] [stated, known]) :=
  Effects.of_checked J true (speakerAt 3) (by decide +kernel) [] [stated, known]

/-! ## The setups -/

/-- The claim of the stage is the unit, and each use takes the unit. -/
abbrev claim : GroundTy := .tuple []

namespace Tree

/-- The setups of the use of the tree: the unit. -/
def setups : SetupsOf J Run.uses := ((), ())

/-- The code that fills the slot of the setups, at a use that takes the unit. -/
def reader : Resolved := .mk ((setupsDef? (jointAt 3) 0 Core.unit Run.uses [none]).get
  (by decide +kernel)) 0 [] [] [] []

/-- The code of the setups at any claim gives the value of the setups. -/
theorem carried (stated : El J.carrier claim) :
    meaning J reader [] [encode J.carrier claim stated] = pure (setupsValue J setups) := by
  kernel_rfl

/-- The vocabulary of the stage holds itself. -/
theorem holds : (jointAt 3).holds (jointAt 3) = true := by decide +kernel
/-- The package that checks the commitments checks. -/
theorem checked : (checkingPackage (jointAt 3) Run.uses).check = .ok () := by decide +kernel
/-- The package that commits checks. -/
theorem commits_checked : (committingPackage (jointAt 3) Run.uses).check = .ok () := by
  decide +kernel
/-- The code of each use serves the use's kind. -/
theorem serves : ∀ use ∈ Run.uses, use.code.serves (jointAt 3) use.kind = true := by decide +kernel
/-- The kind of each use is the kind declared at its key. -/
theorem declared : ∀ use ∈ Run.uses, (jointAt 3).kind? use.kind.key = some use.kind :=
  fun use member => CommitmentCode.serves_declared (serves use member) holds
/-- The keys of the kinds of the uses: `vector` alone. -/
theorem all : Run.uses.map (·.kind.key) = [key% "vector"] := by decide +kernel

/-- The package that checks the commitments is installed at the value of the setups. -/
theorem installed : ∃ handler, evalPackage J
    ⟨[], Run.uses.map fun use => meaning J use.code.check, []⟩
      (checkingPackage (jointAt 3) Run.uses) []
      [setupsValue J setups] = .ok handler := by
  exact evalPackage_installed _ (by decide +kernel) rfl rfl

/-- The package that commits is installed at the value of the setups. -/
theorem commits_installed : ∃ handler, evalPackage J
    ⟨[], Run.uses.flatMap fun use => [meaning J use.code.commit, meaning J use.code.present], []⟩
      (committingPackage (jointAt 3) Run.uses) [] [setupsValue J setups] = .ok handler := by
  exact evalPackage_installed _ (by decide +kernel) rfl rfl

end Tree

namespace Clear

/-- The setups of the use of the payload in the clear: the unit. -/
def setups : SetupsOf J Run.clear := ((), ())

/-- The code that fills the slot of the setups, at a use that takes the unit. -/
def reader : Resolved := .mk ((setupsDef? (jointAt 3) 0 Core.unit Run.clear [none]).get
  (by decide +kernel)) 0 [] [] [] []

/-- The code of the setups at any claim gives the value of the setups. -/
theorem carried (stated : El J.carrier claim) :
    meaning J reader [] [encode J.carrier claim stated] = pure (setupsValue J setups) := by
  kernel_rfl

/-- The package that checks the commitments checks. -/
theorem checked : (checkingPackage (jointAt 3) Run.clear).check = .ok () := by decide +kernel
/-- The package that commits checks. -/
theorem commits_checked : (committingPackage (jointAt 3) Run.clear).check = .ok () := by
  decide +kernel
/-- The code of each use serves the use's kind. -/
theorem serves : ∀ use ∈ Run.clear, use.code.serves (jointAt 3) use.kind = true := by decide +kernel
/-- The kind of each use is the kind declared at its key. -/
theorem declared : ∀ use ∈ Run.clear, (jointAt 3).kind? use.kind.key = some use.kind :=
  fun use member => CommitmentCode.serves_declared (serves use member) Tree.holds
/-- The keys of the kinds of the uses: `vector` alone. -/
theorem all : Run.clear.map (·.kind.key) = [key% "vector"] := by decide +kernel

/-- The package that checks the commitments is installed at the value of the setups. -/
theorem installed : ∃ handler, evalPackage J
    ⟨[], Run.clear.map fun use => meaning J use.code.check, []⟩
      (checkingPackage (jointAt 3) Run.clear) []
      [setupsValue J setups] = .ok handler := by
  exact evalPackage_installed _ (by decide +kernel) rfl rfl

/-- The package that commits is installed at the value of the setups. -/
theorem commits_installed : ∃ handler, evalPackage J
    ⟨[], Run.clear.flatMap fun use => [meaning J use.code.commit, meaning J use.code.present], []⟩
      (committingPackage (jointAt 3) Run.clear) [] [setupsValue J setups] = .ok handler := by
  exact evalPackage_installed _ (by decide +kernel) rfl rfl

end Clear


end QuodLibraryTests.Commitment.Premises

end
