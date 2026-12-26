module

public import QuodSchemes.OpenedEntry.Installation
public import QuodSchemes.OpenedEntry.Tree
public import QuodLibrary.HashTree.Present
public import QuodLibrary.Transport.Line
public import QuodLibrary.Transport.Opening.InHand
public import QuodLibrary.Transport.Opening.Shares
public import Demonstrandum.Bridge.Opening.Cells
public import Demonstrandum.Bridge.World.Coins
public import Demonstrandum.Semantics.Checked.EffectBound
import Quod.Bytes.Natural.Laws

/-!
# An entry opened: what the wrappers in hand rest on

Every condition that the laws of the wrappers ask of a stage holds of the scheme at the library of
its table. The formats of the library accept nothing but what they write (`canonical`), and a
commitment and an occurrence at every label are said by the line and read back from their bytes
(`said`, `exact`). The line's unit is installed (`lineInstalled`). The hearer performs the coin and
the receipts and nothing else (`hears`), and the decision performs the kind's query and nothing else
(`asks`). The code of the setups gives the unit at any claim (`carried`).

So the verifier in hand is the stage under the handler that hears the root and tests the occurrence,
read by the line's reader from the bytes of the proof (`verifier_process`). It performs the hash of
the line and the hashes of the tree and nothing else (`verifier_interface`).

A table of the assembly's two services has a value at every cell of the line and at every query of
the tree's hash (`Answers`). Its fixed functions answer the tree's hashes as the theory's primitive
does at its side of them (`side`, `agrees`), so at every table the test of an occurrence decides
what the rules of the commitment check there (`decides`).
-/

namespace QuodSchemes.OpenedEntry.Stage

open Demonstrandum Demonstrandum.Opening Quod.Datum OracleSpec OracleComp
open QuodLibrary.Commitment QuodLibrary.Transport
open QuodLibrary.HashTree (Digest digestType answersAlong digestIs)
open QuodSchemes.OpenedEntry.Protocol QuodSchemes.OpenedEntry.Generated
open QuodSchemes.OpenedEntry.Tree

/- What projection gives is read through its equations and decided by the kernel; the
elaborator does not compute it. -/
attribute [local irreducible] Generated.hearer decisionCode Generated.verifierCode

@[expose] public section

/-! ## The formats -/

/-- The formats of the library accept nothing but what they write. No unit of the library supplies a
primitive type, so at every key there is one value, which is written and read in no bytes. -/
theorem canonical : L.formats.canonical 0 := SuppliedType.formats_canonical [] 0

/-- A type whose values are read back before any bytes. -/
def Back (type : GroundTy) : Prop := ∀ (value : El L.carrier type) (rest : List UInt8),
  readValue L.formats 0 type (writeValue L.formats 0 type value ++ rest) = some (value, rest)

theorem back_natural : Back .nat := Quod.Datum.Bytes.readNatural_writeNatural

theorem back_digest : Back (digestType 1) := QuodLibrary.HashTree.digest_readsBefore L.formats 0 1

/-- A pair of two types whose values are read back is read back. -/
theorem back_pair {first second : GroundTy} (one : Back first) (two : Back second) :
    Back (.tuple [first, second]) := by
  rintro ⟨left, right, ⟨⟩⟩ rest
  simp only [writeValue, readValue, writeAll, readAll, List.append_nil, List.append_assoc,
    one left, two right]
  rfl

/-- An occurrence of the kind is read back: the natural answered and two siblings. -/
theorem back_occurrence : Back (grounds.occurrence (v := vocabulary) entriesLabel) :=
  back_pair back_natural
    (readValue_writeValue_sequence (length := 2) L.formats 0 fun _ => back_digest)

/-- A value of a type whose values are read back is read from the chunk of its bytes. -/
theorem chunk_back {type : GroundTy} (back : Back type) (value : El L.carrier type) :
    chunkReader L 0 type (writeValue L.formats 0 type value) = some value := by
  have read := back value []
  rw [List.append_nil] at read
  unfold chunkReader
  rw [read]

/-- An occurrence has a value only at the kind's label. -/
theorem occurrence_label {label : OracleLabel}
    (value : El L.carrier (grounds.occurrence (v := vocabulary) label)) : label = entriesLabel :=
  evidence_label (I := L) value.2.1

/-- **An occurrence at every label is read from the chunk of its bytes.** -/
theorem exact (label : OracleLabel)
    (value : El L.carrier (grounds.occurrence (v := vocabulary) label)) :
    chunkReader L 0 _ (writeValue L.formats 0 _ value) = some value := by
  obtain rfl := occurrence_label value
  exact chunk_back back_occurrence value

/-- **What the types of the commitments satisfy**: a commitment and an occurrence are said by the
line, and a commitment is read back from its bytes. -/
theorem said : grounds.Said L 0 where
  com label some := by
    obtain ⟨com⟩ := some
    obtain rfl := com_label (I := L) com
    decide +kernel
  occurrence label some := by
    obtain ⟨value⟩ := some
    obtain rfl := occurrence_label value
    decide +kernel
  written label com := by
    obtain rfl := com_label (I := L) com
    exact chunk_back back_digest com

/-- A Boolean claim is written injectively: one byte, zero or one. -/
theorem written : Function.Injective (writeValue L.formats 0 .bool) := by
  intro first second same
  cases first <;> cases second <;> first | rfl | simp [writeValue] at same

/-! ## The units and the programs -/

theorem library_valid : Ownership.valid vocabulary library.declarations = true := by
  decide +kernel

/-- **The line's unit is installed** at the library, which holds it with the readers of the line and
of commitments. -/
theorem lineInstalled : LineInstallation L 1 3 :=
  .ofReaders library library_valid lineFound [lineReader 1 3, commitmentReader 1 3 served]
    (List.Mem.head _)

theorem vocabulary_holds : vocabulary.holds vocabulary = true := by decide +kernel

/-- The kind of the use is the kind declared at its key. -/
theorem declared : ∀ use ∈ uses, vocabulary.kind? use.kind.key = some use.kind :=
  fun use member => CommitmentCode.serves_declared (serves use member) vocabulary_holds

theorem hearer_checked : Generated.hearer.checked vocabulary true = true := by decide +kernel

/-- **The hearer performs the coin and the receipts and nothing else.** -/
theorem hears (stated : Val L.carrier) :
    Effects.Only ([Core.coin.key, Core.receive.key] ++ uses.map (.ofKind ·.kind.key .receive))
      (meaning L Generated.hearer [] [stated]) :=
  (Effects.of_checked L true _ hearer_checked [] [stated]).mono (by decide +kernel)

/-- **The decision performs the kind's query and nothing else.** -/
theorem asks (stated view : Val L.carrier) :
    Effects.Only (uses.map (.ofKind ·.kind.key .query)) (meaning L decision [] [stated, view]) :=
  (Effects.of_checked L false _ decision_checked [] [stated, view]).mono (by decide +kernel)

/-- The setups of the uses: the unit. -/
def setups : SetupsOf L uses := ((), ())

/-- **The code of the setups gives them**, at any claim. -/
theorem carried (stated : El L.carrier .bool) :
    meaning L setupsReader [] [encode L.carrier .bool stated] = pure (setupsValue L setups) := by
  rfl

/-- The type of the claim is the first that the verifier in hand is made at. -/
theorem typed : ([.bool, transcript, unit].map (Ty.family [] [] [])).head? =
    some fun _ => GroundTy.bool :=
  rfl

/-! ## The verifier in hand -/

theorem verifier_checked : Generated.verifierCode.checked vocabulary false = true := by
  decide +kernel

/-- **The code of the use runs the test that it gives**: the verifier's share of the use, from the
package that checks the commitment, a part of the verifier in hand. -/
theorem checkShares : ∀ entry ∈ withSetups L setups,
    CheckShare L grounds (testOf L setups) entry.1 entry.2 := by
  have checked := verifier_checked
  unfold Generated.verifierCode at checked
  exact checkShares_inHand L vocabulary serves declared setups
    (checking_checked vocabulary _ 0 1 3 _ _ _ 0 _ checked)

/-- **The scheme's verifier is the stage under the handler that hears the root and tests the
occurrence**, read by the line's reader from the bytes of the proof. -/
theorem verifier_process (given : ElAll L.carrier [.bytes, .bool, .bytes]) :
    meaning L Generated.verifierCode [] (encodeAll L.carrier _ given) =
      verifierProcess L 0 (lineDraw L 1 3)
        (lineCell L lineInstalled.admitted (lineRoot purpose).data.toList
          (lineInput L 0 [] .bool given.1 given.2.1))
        grounds (testOf L setups)
        (meaning L Generated.hearer [] [encode L.carrier .bool given.2.1])
        (fun view => meaning L decision [] [encode L.carrier .bool given.2.1, view])
        given.2.2.1.data.toList := by
  unfold Generated.verifierCode
  exact verifierInHand_process L lineInstalled vocabulary vocabulary_holds uses (testOf L setups)
    serves declared setups checkShares (lineRoot purpose) 0 Generated.hearer decision []
    _ .bool typed hears asks given setupsReader (carried given.2.1)

/-- The verifier in hand performs the hash of the line and the hashes of the tree and nothing
else. -/
theorem verifier_interface : Generated.verifierCode.signature.interface.keys ⊆
    table.linePorts.map (·.operation) ++ HashService.operations table.hashes := by
  decide +kernel

/-- No operation that a service of the table answers is an operation of the interaction. -/
theorem services_apart :
    ∀ key ∈ table.linePorts.map (·.operation) ++ HashService.operations table.hashes,
      Core.isInteraction key = false := by
  decide +kernel

/-- The line's port pays for the hash of every line. -/
theorem paid (line : List UInt8) : within (table.linePorts.map (·.operation))
    (hashAt L lineInstalled.admitted line) = true := rfl

/-- The line's port asks the hash of a line at the bytes of the line. -/
theorem projected (line : List UInt8) :
    (table.linePort.project ⟨hashAt L lineInstalled.admitted line, paid line⟩).val =
      ⟨line.toArray⟩ := rfl

/-! ## The answers of a table -/

/-- The coins of the model are drawn by the uniform sampler of every coin type. -/
@[instance_reducible]
noncomputable def coins (type : CoinTypeOf vocabulary) : SampleableType (CoinOf L type) :=
  table.sampling.uniform type

/-- The rules of the scheme's commitment, over the primitive of the table's hashes. -/
noncomputable abbrev policy : Opening.Rules table.prim (ComOf L grounds) (PayloadOf L)
    (QueryPosition L) (AnswerOf L) (EvidenceOf L grounds) :=
  Tree.rules

/-- A table of the assembly's two services: a value at every cell of the line and at every query of
the tree's hash. -/
abbrev Answers := (index : ByteArray ⊕ HashService.Asked table.hashes) → table.Cells.Range index

/-- The answers of the tree's hash that a table gives. -/
noncomputable def side (answers : Answers) : QueryImpl Tree.Family Id :=
  ⟨fun asked => answers (.inr asked)⟩

/-- The fixed functions of a table answer the tree's hashes as the theory's primitive. -/
theorem agrees (answers : Answers) :
    TreeAnswers L entries.key 1 (digestType 1) (table.fixedAt answers)
      (answersAlong (digestIs L 1) (Tree.treeAnswers (side answers))) where
  type := rfl
  leaf bytes := by
    unfold askAt
    rw [QuodLibrary.HashTree.ofValues_leaf Tree.installed]
    rfl
  node left right := by
    unfold askAt
    rw [QuodLibrary.HashTree.ofValues_node Tree.installed]
    rfl

/-- **At every table, the test of an occurrence decides what the rules check there.** -/
theorem decides (answers : Answers) :
    ∃ (valid : Occurrence L grounds → Prop) (_ : DecidablePred valid),
      Tests L grounds (testOf L setups) (table.fixedAt answers) valid ∧
        Opening.Separate policy (side answers) valid :=
  ⟨Tree.valid (side answers), Classical.decPred _,
    Tree.tests setups (side answers) (agrees answers) (table.fixedAt_quiet services_apart answers),
    Tree.separate (side answers)⟩

end

end QuodSchemes.OpenedEntry.Stage
