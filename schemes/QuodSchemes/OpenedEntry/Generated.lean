module

public import QuodSchemes.OpenedEntry.Protocol
public import QuodLibrary.Transport.Opening.Wrapper
public import QuodLibrary.HashTree.Check
public import QuodLibrary.HashTree.Prover.Datum
public import Demonstrandum.Bridge.Goal.Generated

/-!
# The generated programs of the opened entry

Projection of the opening gives three programs: the verifier's live program, which receives a
commitment to the vector and draws two positions and a natural, and which the hearer calls at the
claim; the decision, which takes the four out of the transcript, asks the vector at the sum of the
two positions and runs the check; and the prover's program, which sends the vector of its witness as
the kind's oracle message, hears the three coins and gives the transcript. The hearer, the decision
and the prover's program are defined as what projection gives (`stagePrograms`). No program is
written out: `Code` proves what the hearer and the decision do, and `Speaker` what the prover's
program does.

The scheme's deployment has one use, the kind with the code of the tree at its key (`uses`, `used`),
of which a prover runs the tree's two programs (`runs`, `ran`), and the use takes the unit as its
setup (`setupsReader`). The scheme's verifier and prover are what the reader of commitments reads
the deployment into (`QuodSchemes.OpenedEntry.programs`): the verifier in hand around the hearer and
the decision (`verifierCode`), and the sender in hand around the prover's program and the decision
(`proverCode`), both at that use.
-/

namespace QuodSchemes.OpenedEntry

open Demonstrandum Quod.Datum QuodLibrary.Transport

@[expose] public section

/-! ## The programs that projection gives

The three definitions are irreducible, since the elaborator would run projection wherever it opens
one. A proof decides a fact of the program with the kernel. -/

/-- The hearer of the scheme: the live program of the opening's verifier, called at the claim. -/
@[irreducible] def hearer : Resolved :=
  (Opening.linked.hearer? vocabulary).get (by decide +kernel)

/-- The decision of the scheme. -/
@[irreducible] def decision : Resolved :=
  (Opening.linked.roleProgram? vocabulary .decide).get (by decide +kernel)

/-- The program of the scheme's speaking group, the prover. -/
@[irreducible] def speaker : Resolved :=
  (Opening.linked.roleProgram? vocabulary (.live [0])).get (by decide +kernel)

/-- The hearer draws, and receives a commitment of the kind, and performs nothing else. -/
theorem hearer_keys :
    hearer.signature.interface.keys = [Core.coin.key, .ofKind entries.key .receive] := by
  decide +kernel

/-- The decision asks the kind, and performs nothing else. -/
theorem decision_keys : decision.signature.interface.keys = [.ofKind entries.key .query] := by
  decide +kernel

/-- What the prover's program takes, gives and performs: the claim and the vector, at the addresses
of the two roles; the transcript with its output and the result of its role; the sending of a
message of the kind and the hearing of a coin. -/
theorem speaker_signature : speaker.signature =
    ⟨2, [.bool, vector], .tuple [transcript, unit, .tuple [unit]],
      ⟨[.ofKind entries.key .send, Core.getCoin.key], []⟩⟩ := by
  decide +kernel

/-- **Projection gives these programs** of the opening. -/
theorem stagePrograms : StagePrograms vocabulary Opening.linked hearer decision speaker :=
  ⟨by cbv, by cbv, by cbv⟩

/-! ## The use of the deployment -/

/-- The layout of the tree of the vector. -/
def layout : QuodLibrary.HashTree.Layout :=
  (QuodLibrary.HashTree.shape? entries).get (by decide +kernel)

/-- The tree serves the kind at the layout. -/
theorem shaped : QuodLibrary.HashTree.shape? entries = some layout := (Option.some_get _).symm

/-- The uses of the deployment: the kind with the code of the tree at its key, at the profile 0 and
digests of 32 bytes. -/
def uses : List Use := [⟨entries, QuodLibrary.HashTree.code entries.key 0 digest [] entries layout⟩]

/-- The code of the use serves its kind in the scheme's vocabulary. -/
theorem serves : ∀ use ∈ uses, use.code.serves vocabulary use.kind = true := by decide +kernel

/-- The units that the reader serves give the use for the scheme's providers. -/
theorem used : usesOf served vocabulary 0 providers = some uses := rfl

/-- What a prover runs of the use: the two programs of the tree. -/
def runs (_ : Use) : CommittingCode :=
  QuodLibrary.HashTree.committing entries.key 0 digest [] entries layout

/-- What a prover runs of the use serves its kind beside the code, in the scheme's vocabulary. -/
theorem fits : ∀ use ∈ uses, (runs use).serves use.code vocabulary use.kind = true := by
  decide +kernel

/-- The units that the reader serves give the use with what a prover runs of it. -/
theorem ran : committingUsesOf served vocabulary 0 providers = some (committingUses runs uses) :=
  rfl

/-- The code that fills the slot of the setups, with no vocabulary: the use takes the unit. -/
def setupsCode : Def := (plainSetups 0 .bool uses).get (by decide +kernel)

theorem setupsCode_plain : plainSetups 0 .bool uses = some setupsCode := (Option.some_get _).symm

/-- That code in hand, with the scheme's vocabulary. -/
def setupsReader : Resolved := .mk { setupsCode with vocabulary } 0 [] [] [] []

/-- The header of the verifier's wrapper is the scheme's vocabulary: the deployment uses each of its
declarations. -/
theorem verifier_header : wrapperVocabulary vocabulary slot 3 uses
    (verifierMentions uses (lineRoot purpose) 0 slot 3 setupsCode) = vocabulary := by
  decide +kernel

/-- The header of the sender's wrapper is the scheme's vocabulary too. -/
theorem prover_header : wrapperVocabulary vocabulary slot 3 uses
    (senderMentions (committingUses runs uses) [] (lineRoot purpose) 0 slot 3 setupsCode) =
      vocabulary := by
  decide +kernel

/-! ## The scheme's programs -/

/-- The verifier: the verifier in hand at the use of the kind, one slot of 32 bytes and three coins,
around the hearer and the decision. -/
def verifierCode : Resolved :=
  verifierInHand vocabulary uses (lineRoot purpose) 0 slot 3 hearer decision setupsReader 0
    [.bool, transcript, unit]

theorem verifierCode_inHand :
    committedVerifier vocabulary uses purpose 0 slot 3
        (.ofStage Opening.description.signature hearer decision) =
      some verifierCode := by
  unfold committedVerifier
  rw [show plainSetups (Programs.ofStage Opening.description.signature hearer decision).naturals
      (Programs.ofStage Opening.description.signature hearer decision).claim uses = _
        from setupsCode_plain,
    Option.map_some, verifier_header]
  rfl

/-- The prover: the sender in hand at the sizes of the verifier in hand, around the prover's program
and the decision. -/
def proverCode : Resolved :=
  senderInHand vocabulary (committingUses runs uses) [] (lineRoot purpose) 0 slot 3 speaker decision
    setupsReader 0 [0, 1] [.bool, vector, transcript, unit, .tuple [unit]]

theorem proverCode_inHand :
    committedProver vocabulary (committingUses runs uses) purpose 0 slot 3
        Opening.description.signature decision speaker =
      some proverCode := by
  have own : leftOf speaker = [] := by rw [leftOf, speaker_signature]; decide
  unfold committedProver
  rw [checkedUses_committingUses, show plainSetups Opening.description.signature.naturals
      Opening.description.signature.claim uses = _ from setupsCode_plain,
    Option.bind_some, own, prover_header]
  simp only [committedProverIn, speaker_signature, own]
  rfl

end

end QuodSchemes.OpenedEntry
