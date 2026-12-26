module

public import QuodSchemes.OpenedEntry.Protocol
public import QuodLibrary.Transport.Opening.Generated
public import QuodLibrary.HashTree.Check
public import Demonstrandum.Source.Decision.Tree
public import Demonstrandum.Source.Tally.Bounds
public import Demonstrandum.Semantics.Checked.Law
public import Demonstrandum.Bridge.Program.Restrict
public import Demonstrandum.Bridge.Goal.Generated

/-!
# An entry opened: the programs that projection gives

The scheme's decision is the program that projection gives of the opening, with what it links
that it does not reach taken away, and its hearer is the live program of the opening's public
verifier, called at the claim. The scheme's deployment has one use, the kind with the code of the
tree at its key (`uses`, `used`), and the use takes the unit as its setup (`setupsReader`). At a
registry whose readers read the scheme's deployment with the reader of commitments, the scheme's
verifier is the verifier in hand around these programs (`generated`, from
`QuodLibrary.Transport.generated_committedVerifier`), so the games of the scheme take a Boolean
claim, bytes of a proof and the vector as the witness (`inputs`).

Read at chunks, the hearer is the hearing of the opening (`hearing_same`), since it is the run
of the opening's public verifier (`Demonstrandum.Source.hearing_code`); read as deciding, the
decision gives what the decision fold of the opening gives (`deciding_same`, from
`Demonstrandum.Source.decision_code`). So what the interaction at names hears at a place is
fixed by the values heard before it (`kinds`), and it hears at most one commitment
(`handlesAtMost`). It hears at most one value, by the opening's tally of the values heard
(`heardAtMost`, from `Demonstrandum.Source.StageHears.heard`).

The program of the speaking group, the prover, is the one that projection gives too
(`speakerCode`, restricted as `speaker`): it sends the vector of its witness as the kind's oracle
message, hears the three coins, and gives the transcript. At such a registry the scheme's prover is
the sender in hand around it (`proved`, from
`QuodLibrary.Transport.generated_committedProver`), with the calling convention of the games
(`proverInputs`).
-/

namespace QuodSchemes.OpenedEntry.Generated

open Demonstrandum Demonstrandum.Source Quod.Datum QuodLibrary.Transport OracleSpec OracleComp

open QuodSchemes.OpenedEntry.Protocol

@[expose] public section

/-! ## The programs that projection gives -/

/-- The hearer of the scheme: the live program of the opening's public verifier, called at the
claim. -/
def hearer : Resolved :=
  (Opening.linked.hearer? vocabulary).get (by decide +kernel)

/-- The decision of the opening, as projection gives it. -/
def decisionCode : Resolved :=
  (Opening.linked.program? vocabulary .decide).get (by decide +kernel)

/-- The program of the opening's speaking group, the prover, as projection gives it. -/
def speakerCode : Resolved :=
  (Opening.linked.program? vocabulary (.live [0])).get (by decide +kernel)

/-- The opening has this hearer. -/
theorem hearer_found : Opening.linked.hearer? vocabulary = some hearer :=
  (Option.some_get _).symm

/-- Projection gives the decision of the opening. -/
theorem decisionCode_projected : Opening.linked.program? vocabulary .decide = some decisionCode :=
  (Option.some_get _).symm

/-- Projection gives the program of the opening's speaking group. -/
theorem speakerCode_projected :
    Opening.linked.program? vocabulary (.live [0]) = some speakerCode :=
  (Option.some_get _).symm

/- What projection gives is read through the equations above and decided by the kernel; the
elaborator does not compute it. -/
attribute [local irreducible] hearer decisionCode speakerCode

/-- The decision of the scheme: the projected decision, with what it links that it does not
reach and what its headers declare that nothing in it mentions taken away. -/
def decision : Resolved := decisionCode.restrict

/-- The program of the scheme's speaking group, restricted alike. -/
def speaker : Resolved := speakerCode.restrict

theorem speaker_checked : speaker.checked vocabulary false = true := by decide +kernel

theorem decision_checked : decision.checked vocabulary false = true := by decide +kernel

theorem hearer_stopFree : hearer.stopFree = true := by decide +kernel


/-! ## The scheme's programs -/

theorem relation_checked : Zero.code.check = .ok () := by decide +kernel

/-- The scheme's hearer is the hearer of the opening. -/
theorem heard : scheme.hearer vocabulary = some hearer := by
  simp only [CheckedScheme.hearer, CheckedScheme.claimStage, scheme, Entry.stages,
    List.getLast?_singleton, Option.bind_some, hearer_found]

/-- The scheme's decision is the projected decision, restricted. -/
theorem decided : scheme.decision vocabulary = some decision := by
  simp only [CheckedScheme.decision, CheckedScheme.claimStage, scheme, Entry.stages,
    List.getLast?_singleton, Option.bind_some, ResolvedDescription.roleProgram?,
    decisionCode_projected, Option.map_some, decision]

/-- The scheme's speaking group is the prover alone, and its program is the projected one,
restricted. -/
theorem spoke : scheme.speaker vocabulary = some speaker := by
  simp only [CheckedScheme.speaker, CheckedScheme.claimStage, scheme, Entry.stages,
    List.getLast?_singleton, Option.bind_some,
    show CheckedScheme.speakers Opening.linked.source.signature = [0] from rfl,
    ResolvedDescription.roleProgram?, speakerCode_projected, Option.map_some, speaker]

/-! ## The use of the deployment -/

/-- The layout of the tree of the vector. -/
def layout : QuodLibrary.HashTree.Layout :=
  (QuodLibrary.HashTree.shape? entries).get (by decide +kernel)

/-- The tree serves the kind at the layout. -/
theorem shaped : QuodLibrary.HashTree.shape? entries = some layout := (Option.some_get _).symm

/-- The uses of the deployment: the kind with the code of the tree at its key, at the profile 0 and
digests of one byte. -/
def uses : List Use := [⟨entries, QuodLibrary.HashTree.code entries.key 0 1 [] entries layout⟩]

/-- The code of the use serves its kind in the scheme's vocabulary. -/
theorem serves : ∀ use ∈ uses, use.code.serves vocabulary use.kind = true := by decide +kernel

/-- The units that the reader serves give the use for the scheme's providers. -/
theorem used : usesOf served vocabulary 0 providers = some uses := rfl

/-- The code that fills the slot of the setups, with no vocabulary: the use takes the unit. -/
def setupsCode : Def := (plainSetups 0 .bool uses).get (by decide +kernel)

theorem setupsCode_plain : plainSetups 0 .bool uses = some setupsCode := (Option.some_get _).symm

/-- That code in hand, with the scheme's vocabulary. -/
def setupsReader : Resolved := .mk { setupsCode with vocabulary } 0 [] [] [] []

/-- The header of the verifier's wrapper is the scheme's vocabulary: the deployment uses each of its
declarations. -/
theorem verifier_header : wrapperVocabulary vocabulary 1 3 uses
    (verifierMentions uses (lineRoot purpose) 0 1 3 setupsCode) = vocabulary := by
  decide +kernel

/-- The header of the sender's wrapper is the scheme's vocabulary too. -/
theorem prover_header : wrapperVocabulary vocabulary 1 3 uses
    (senderMentions uses [] (lineRoot purpose) 0 1 3 setupsCode) = vocabulary := by
  decide +kernel

/-- The verifier in hand of the scheme, at the use of the kind, one slot of one byte and three
coins, around the hearer and the decision. -/
def verifierCode : Resolved :=
  verifierInHand vocabulary uses (lineRoot purpose) 0 1 3 hearer decision setupsReader 0
    [.bool, transcript, unit]

theorem verifierCode_inHand :
    committedVerifier vocabulary uses purpose 0 1 3 Opening.description.signature hearer decision =
      some verifierCode := by
  unfold committedVerifier
  rw [show plainSetups Opening.description.signature.naturals
      Opening.description.signature.claim uses = _ from setupsCode_plain,
    Option.map_some, verifier_header]
  rfl

attribute [local irreducible] verifierCode

/-- **The scheme's verifier is generated**: at a registry whose readers read its deployment with
the reader of commitments at one slot of one byte and three coins that serves the tree, it is the
verifier in hand. -/
theorem generated {readers : List DeploymentReader} {sizes : Key → Option Nat}
    (found : readers.find? (·.reads scheme.deployment) = some (commitmentReader 1 3 served)) :
    scheme.verifier vocabulary (.ofReaders readers sizes) = some verifierCode :=
  (generated_committedVerifier scheme readers rfl found rfl rfl decided used heard
    (by decide +kernel)).trans verifierCode_inHand

/-- The games of the scheme take a Boolean claim, bytes of a proof and the vector as the
witness, at such a registry. -/
theorem inputs {readers : List DeploymentReader} {sizes : Key → Option Nat}
    (found : readers.find? (·.reads scheme.deployment) = some (commitmentReader 1 3 served)) :
    scheme.inputs vocabulary (.ofReaders readers sizes) =
      some ⟨.bool, .bytes, vector.eval [] [] []⟩ := by
  unfold CheckedScheme.inputs
  rw [generated found]
  decide +kernel

/-- The prover in hand of the scheme: the sender in hand at the sizes of the verifier in hand,
around the program of the speaking group and the decision. -/
def proverCode : Resolved :=
  senderInHand vocabulary uses [] (lineRoot purpose) 0 1 3 speaker decision setupsReader 0 [0, 1]
    [.bool, vector, transcript, unit, .tuple [unit]]

/-- What the program of the speaking group takes. -/
theorem speaker_takes : speaker.signature.parameters = [.bool, vector] := by decide +kernel

/-- What the program of the speaking group gives: the transcript, the output and the result of the
one speaking role. -/
theorem speaker_gives : speaker.signature.result = .tuple [transcript, unit, .tuple [unit]] := by
  decide +kernel

/-- The program of the speaking group performs no operation that is no interaction. -/
theorem speaker_local : leftOf speaker = [] := by decide +kernel

theorem proverCode_inHand :
    committedProver vocabulary uses purpose 0 1 3 Opening.description.signature decision speaker =
      some proverCode := by
  unfold committedProver
  rw [show plainSetups Opening.description.signature.naturals
      Opening.description.signature.claim uses = _ from setupsCode_plain,
    Option.bind_some, speaker_local, prover_header]
  simp only [committedProverIn, speaker_takes, speaker_gives, speaker_local]
  rfl

attribute [local irreducible] proverCode

/-- **The scheme's prover is generated**: at a registry whose readers read its deployment with the
reader of commitments at one slot of one byte and three coins that serves the tree, it is the
sender in hand. -/
theorem proved {readers : List DeploymentReader} {sizes : Key → Option Nat}
    (found : readers.find? (·.reads scheme.deployment) = some (commitmentReader 1 3 served)) :
    scheme.prover vocabulary (.ofReaders readers sizes) = some proverCode :=
  (generated_committedProver scheme readers rfl found rfl rfl decided used spoke).trans
    proverCode_inHand

/-- The prover of the scheme takes a Boolean claim and the vector as the witness and gives bytes,
as the games take them, at such a registry. -/
theorem proverInputs {readers : List DeploymentReader} {sizes : Key → Option Nat}
    (found : readers.find? (·.reads scheme.deployment) = some (commitmentReader 1 3 served)) :
    scheme.proverInputs vocabulary (.ofReaders readers sizes) =
      some ⟨.bool, .bytes, vector.eval [] [] []⟩ := by
  unfold CheckedScheme.proverInputs
  rw [inputs found, proved found]
  decide +kernel

/-- **The generated verifier and prover of the opened entry**, as the games read them, at such a
registry: the scheme has no setup, the two programs are those in hand, the run is offline, and
the calling convention takes a Boolean claim, bytes of a proof and the vector. -/
theorem programs {readers : List DeploymentReader} {sizes : Key → Option Nat}
    (found : readers.find? (·.reads scheme.deployment) = some (commitmentReader 1 3 served)) :
    scheme.GeneratedProver vocabulary (.ofReaders readers sizes) verifierCode proverCode
      ⟨.bool, .bytes, vector.eval [] [] []⟩ :=
  ⟨rfl, generated found, proved found, by decide, proverInputs found⟩

/-! ## The programs read as the folds of the opening -/

variable {I : Interpretation vocabulary}

/-- The hearer of the scheme, read at chunks, is the hearing of the opening. -/
theorem hearing_same (profile : Nat) (stated : El I.carrier .bool) :
    (namesOf I profile hearer decision [] .bool).hearing stated =
      openingHearing (heardChunk I profile) := by
  show hearingOfBy I (heardChunk I profile) (meaning I hearer [] _) = _
  exact (hearing_code (heardChunk I profile) hearer_found (sizes := []) rfl _).trans
    (opening_hearing _ _)

/-- Read as deciding, the decision of the scheme gives what the decision fold of the opening
gives, at every claim and transcript. -/
theorem deciding_same (claim transcript : Val I.carrier) :
    decidingOf I (meaning I decision [] [claim, transcript]) =
      decidingOf I (linkedDecision I Opening.linked [] claim transcript) := by
  unfold decision
  rw [meaning_restrict I (ResolvedDescription.program_spec.mp decisionCode_projected).2]
  exact decision_code decisionCode_projected (sizes := []) claim transcript

/-! ## What the interaction at names hears -/

/-- What the interaction at names hears at a place: the commitment of the kind first, and then
nothing more. -/
def kindAt (_ : El I.carrier .bool)
    (before : List (Heard (List UInt8) OracleLabel (Name OracleLabel))) :
    Option (Option OracleLabel) :=
  match before with
  | [] => some (some entriesLabel)
  | _ => none

/-- **The kinds of the interaction at names are fixed by place**: it hears the commitment of the
kind, then draws its block and ends. -/
theorem kinds (profile : Nat) :
    (namesOf I profile hearer decision [] .bool).KindsByPlace kindAt := by
  intro stated
  rw [hearing_same]
  refine ⟨some entriesLabel, rfl, fun message => ⟨fun other => ?_, ?_⟩⟩
  · show (match heardChunk I profile handleType message with
      | none => .reject
      | some name => _ : Hearing _ (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier)) = .reject
    have absent : heardChunk I profile handleType message = none :=
      heardChunk_handle I profile entriesLabel message other
    split
    · rfl
    · rename_i found
      exact absurd (absent.symm.trans found) (by simp)
  · show Hearing.KindsByPlace Heard.kind (kindAt stated) [message]
      (match heardChunk I profile handleType message with
        | none => .reject
        | some name => _ : Hearing _ (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier))
    split
    · trivial
    · exact fun _ _ _ => rfl

/-- The interaction at names hears at most one commitment, the one that the opening's
prover sends. -/
theorem handlesAtMost (profile : Nat) (stated : El I.carrier .bool) :
    ((namesOf I profile hearer decision [] .bool).hearing stated).HandlesAtMost 1 := by
  rw [hearing_same]
  refine ⟨fun chunk => ?_, fun label name => ⟨fun zero => absurd zero (by decide), ?_⟩⟩ <;>
  · dsimp only
    split
    · trivial
    · exact fun _ _ _ => trivial

/-- The opening is a checked stage with the scheme's hearer, so the bounds of the hearer are those
of the opening's tallies. -/
theorem stageHears : StageHears vocabulary Opening.linked hearer [] :=
  ⟨by decide +kernel, hearer_found, rfl⟩

/-- The interaction at names hears at most one value: the opening's tally of the values heard. -/
theorem heardAtMost (profile : Nat) (stated : El I.carrier .bool) :
    ((namesOf I profile hearer decision [] .bool).hearing stated).heardAtMost 1 :=
  stageHears.heard _ (by rfl) _

end

end QuodSchemes.OpenedEntry.Generated
