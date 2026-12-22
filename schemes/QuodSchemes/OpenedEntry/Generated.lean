module

public import QuodSchemes.OpenedEntry.Protocol
public import QuodSchemes.OpenedEntry.Spec
public import QuodLibrary.Tree.Goal
public import Demonstrandum.Source.Decision.Tree
public import Demonstrandum.Source.Tally.Bounds
public import Demonstrandum.Semantics.Checked.Law
public import Demonstrandum.Bridge.Program.Restrict

/-!
# An entry opened: the programs that projection gives

The scheme's decision is the program that projection gives of the opening, with what it links
that it does not reach taken away, and its hearer is the live program of the opening's public
verifier, called at the claim. At a registry whose readers read the scheme's
deployment with the reader of the tree provider, the scheme's verifier is the verifier in hand
around them (`generated`, from `QuodLibrary.Tree.generated_providerInHand`), so the games of the
scheme take a Boolean claim, bytes of a proof and the vector as the witness (`inputs`).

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
the prover in hand around it (`proved`, from `QuodLibrary.Tree.generated_proverInHand`), with the
calling convention of the games (`proverInputs`).
-/

namespace QuodSchemes.OpenedEntry.Generated

open Demonstrandum Demonstrandum.Source Quod.Datum QuodLibrary.Tree OracleSpec OracleComp
open QuodLibrary.Provider
open QuodSchemes.OpenedEntry.Protocol

@[expose] public section

/-! ## The programs that projection gives -/

/-- The hearer of the scheme: the live program of the opening's public verifier, called at the
claim. -/
def hearer : Resolved :=
  (openingLinked.hearer? vocabulary).get (by decide +kernel)

/-- The decision of the opening, as projection gives it. -/
def decisionCode : Resolved :=
  (openingLinked.program? vocabulary .decide).get (by decide +kernel)

/-- The program of the opening's speaking group, the prover, as projection gives it. -/
def speakerCode : Resolved :=
  (openingLinked.program? vocabulary (.live [0])).get (by decide +kernel)

/-- The opening has this hearer. -/
theorem hearer_found : openingLinked.hearer? vocabulary = some hearer :=
  (Option.some_get _).symm

/-- Projection gives the decision of the opening. -/
theorem decisionCode_projected : openingLinked.program? vocabulary .decide = some decisionCode :=
  (Option.some_get _).symm

/-- Projection gives the program of the opening's speaking group. -/
theorem speakerCode_projected :
    openingLinked.program? vocabulary (.live [0]) = some speakerCode :=
  (Option.some_get _).symm

/- What projection gives is read through the equations above and decided by the kernel; the
elaborator does not compute it. -/
attribute [local irreducible] hearer decisionCode speakerCode

theorem decisionCode_linked : decisionCode.linked vocabulary = true := by decide +kernel

/-- The decision of the scheme: the projected decision, with what it links that it does not
reach taken away. -/
def decision : Resolved := decisionCode.restrict

/-- The program of the scheme's speaking group, restricted alike. -/
def speaker : Resolved := speakerCode.restrict

theorem speaker_checked : speaker.checked vocabulary false = true := by decide +kernel

theorem decision_checked : decision.checked vocabulary false = true := by decide +kernel

theorem hearer_stopFree : hearer.stopFree = true := by decide +kernel


/-! ## The scheme's programs -/

theorem relation_checked : relation.check = .ok () := by decide +kernel

/-- The scheme's hearer is the hearer of the opening. -/
theorem heard : scheme.hearer vocabulary = some hearer := by
  simp only [CheckedScheme.hearer, CheckedScheme.claimStage, scheme, List.getLast?_singleton,
    Option.bind_some, hearer_found]

/-- The scheme's decision is the projected decision, restricted. -/
theorem decided : scheme.decision vocabulary = some decision := by
  simp only [CheckedScheme.decision, CheckedScheme.claimStage, scheme, List.getLast?_singleton,
    Option.bind_some, ResolvedDescription.roleProgram?, decisionCode_projected, Option.map_some,
    decision]

/-- The scheme's speaking group is the prover alone, and its program is the projected one,
restricted. -/
theorem spoke : scheme.speaker vocabulary = some speaker := by
  simp only [CheckedScheme.speaker, CheckedScheme.claimStage, scheme, List.getLast?_singleton,
    Option.bind_some, show CheckedScheme.speakers openingLinked.source.signature = [0] from rfl,
    ResolvedDescription.roleProgram?, speakerCode_projected, Option.map_some, speaker]

/-- The verifier in hand of the scheme: the tree provider's, at one slot of one byte and three
coins, digests of one byte, one handle and one opening, around the hearer and the decision. -/
def verifierCode : Resolved :=
  (providerInHand (treeCode 0 1 .nat length) purpose 0 1 3 1 1 opening.signature hearer decision
      entries .nat length).get
    (by decide +kernel)

theorem verifierCode_inHand :
    providerInHand (treeCode 0 1 .nat length) purpose 0 1 3 1 1 opening.signature hearer decision
        entries .nat length =
      some verifierCode :=
  (Option.some_get _).symm

attribute [local irreducible] verifierCode

/-- **The scheme's verifier is generated**: at a registry whose readers read its deployment with
the reader of the tree provider at one slot of one byte and three coins, digests of one byte, one
handle and one opening, it is the verifier in hand. -/
theorem generated {readers : List DeploymentReader}
    (found : readers.find? (·.reads scheme.deployment) = some (providerReader 1 3 1 1 1)) :
    scheme.verifier vocabulary (.ofReaders readers) = some verifierCode :=
  (generated_providerInHand scheme readers rfl found rfl rfl heard decided
    (by decide +kernel) (by decide)).trans verifierCode_inHand

/-- The games of the scheme take a Boolean claim, bytes of a proof and the vector as the
witness, at such a registry. -/
theorem inputs {readers : List DeploymentReader}
    (found : readers.find? (·.reads scheme.deployment) = some (providerReader 1 3 1 1 1)) :
    scheme.inputs vocabulary (.ofReaders readers) =
      some ⟨.bool, .bytes, vector.eval [] [] []⟩ := by
  unfold CheckedScheme.inputs
  rw [generated found]
  decide +kernel

/-- The prover in hand of the scheme: the tree provider's, at the sizes of the verifier in hand,
around the hearer, the decision and the program of the speaking group. -/
def proverCode : Resolved :=
  (proverInHand purpose 0 1 3 1 1 1 opening.signature hearer decision speaker entries .nat
    length).get (by decide +kernel)

theorem proverCode_inHand :
    proverInHand purpose 0 1 3 1 1 1 opening.signature hearer decision speaker entries .nat
      length = some proverCode :=
  (Option.some_get _).symm

attribute [local irreducible] proverCode

/-- **The scheme's prover is generated**: at a registry whose readers read its deployment with the
reader of the tree provider at one slot of one byte and three coins, digests of one byte, one
handle and one opening, it is the prover in hand. -/
theorem proved {readers : List DeploymentReader}
    (found : readers.find? (·.reads scheme.deployment) = some (providerReader 1 3 1 1 1)) :
    scheme.prover vocabulary (.ofReaders readers) = some proverCode :=
  (generated_proverInHand scheme readers rfl found rfl rfl heard decided spoke
    (by decide +kernel) (by decide)).trans proverCode_inHand

/-- The prover of the scheme takes a Boolean claim and the vector as the witness and gives bytes,
as the games take them, at such a registry. -/
theorem proverInputs {readers : List DeploymentReader}
    (found : readers.find? (·.reads scheme.deployment) = some (providerReader 1 3 1 1 1)) :
    scheme.proverInputs vocabulary (.ofReaders readers) =
      some ⟨.bool, .bytes, vector.eval [] [] []⟩ := by
  unfold CheckedScheme.proverInputs
  rw [inputs found, proved found]
  decide +kernel

/-- **The generated verifier and prover of the opened entry**, as the games read them, at such a
registry: the scheme has no setup, the two programs are those in hand, the run is offline, and
the calling convention takes a Boolean claim, bytes of a proof and the vector. -/
theorem programs {readers : List DeploymentReader}
    (found : readers.find? (·.reads scheme.deployment) = some (providerReader 1 3 1 1 1)) :
    scheme.GeneratedProver vocabulary (.ofReaders readers) verifierCode proverCode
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
      decidingOf I (linkedDecision I openingLinked [] claim transcript) := by
  unfold decision
  rw [meaning_restrict_of_linked decisionCode decisionCode_linked]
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

/-- The interaction at names hears at most one commitment, as many as the receipt keeps
handles. -/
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
theorem stageHears : StageHears vocabulary openingLinked hearer [] :=
  ⟨by decide +kernel, hearer_found, rfl⟩

/-- The interaction at names hears at most one value: the opening's tally of the values heard. -/
theorem heardAtMost (profile : Nat) (stated : El I.carrier .bool) :
    ((namesOf I profile hearer decision [] .bool).hearing stated).heardAtMost 1 :=
  stageHears.heard _ (by rfl) _

end

end QuodSchemes.OpenedEntry.Generated
