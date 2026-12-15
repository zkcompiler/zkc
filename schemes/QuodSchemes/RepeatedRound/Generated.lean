module

public import QuodSchemes.RepeatedRound.Protocol
public import QuodSchemes.RepeatedRound.Spec
public import QuodLibrary.Transport.Wrapper
public import Demonstrandum.Semantics.Checked.Law
public import Demonstrandum.Semantics.Checked.Reads
public import Demonstrandum.Bridge.Restrict

/-!
# A round repeated: the programs that projection gives

The scheme's hearer and decision are the programs that projection gives of the loop, with what
they link that they do not reach taken away. The registry of a table of the line reads the
scheme's deployment with the line's reader, into the wrapper of the line around them
(`generated`), so the games of the scheme take a Boolean claim, bytes of a proof and the
prover's value below the size as the witness (`inputs`).

Read over universal values, the hearer is the hearing of the loop (`hearing_same`), since it is
the fold of the loop's hearer (`hearing_code`); it asks only `receive` and `coin`, ends with a
verdict on every path (`only`, `total`), and has at most as many blocks as rounds (`atMost`). A
transcript that it reaches reads at the decision's parameters (`decision_reads`), and read as
deciding, the decision gives what the decision fold of the loop gives (`decision_answered`, from
`decision_code`). A claim is valid exactly where the relation holds of it and some value below
the size (`related`). These facts serve the proofs of both goals.
-/

namespace QuodSchemes.RepeatedRound.Generated

open Demonstrandum Demonstrandum.Source Quod.Datum QuodLibrary.Transport OracleSpec OracleComp
open QuodSchemes.RepeatedRound.Protocol

@[expose] public section

/-! ## The programs that projection gives -/

/-- The program that hears the loop, as projection gives it. -/
def hearerCode : Resolved :=
  (repeatedLinked.program? vocabulary (.hear true)).get (by decide +kernel)

/-- The decision of the loop, as projection gives it. -/
def decisionCode : Resolved :=
  (repeatedLinked.program? vocabulary .decide).get (by decide +kernel)

/-- The program of the loop's speaking group, the prover, as projection gives it. -/
def speakerCode : Resolved :=
  (repeatedLinked.program? vocabulary (.live [0])).get (by decide +kernel)

/-- Projection gives the hearer of the loop. -/
theorem hearerCode_projected :
    repeatedLinked.program? vocabulary (.hear true) = some hearerCode :=
  (Option.some_get _).symm

/-- Projection gives the decision of the loop. -/
theorem decisionCode_projected : repeatedLinked.program? vocabulary .decide = some decisionCode :=
  (Option.some_get _).symm

/-- Projection gives the program of the loop's speaking group. -/
theorem speakerCode_projected : repeatedLinked.program? vocabulary (.live [0]) = some speakerCode :=
  (Option.some_get _).symm

/- What projection gives is read through the equations above and decided by the kernel; the
elaborator does not compute it. -/
attribute [local irreducible] hearerCode decisionCode speakerCode

theorem hearerCode_linked : hearerCode.linked vocabulary = true := by decide +kernel

theorem decisionCode_linked : decisionCode.linked vocabulary = true := by decide +kernel

/-- The hearer of the scheme: the projected hearer, with what it links that it does not reach
taken away. -/
def hearer : Resolved := hearerCode.restrict

/-- The decision of the scheme, restricted alike. -/
def decision : Resolved := decisionCode.restrict

/-- The program of the scheme's speaking group, restricted alike. -/
def speaker : Resolved := speakerCode.restrict

theorem hearer_checked : hearer.checked vocabulary false = true := by decide +kernel

theorem decision_checked : decision.checked vocabulary false = true := by decide +kernel

theorem speaker_checked : speaker.checked vocabulary false = true := by decide +kernel

theorem hearer_stopFree : hearer.stopFree = true := by decide +kernel

theorem decision_stopFree : decision.stopFree = true := by decide +kernel

/-- The hearer hears and draws, and performs nothing else. -/
theorem hearer_keys :
    hearer.signature.interface.keys ⊆ [Core.coin.key, Core.receive.key] := by
  decide +kernel

/-- The decision performs nothing: the vocabulary has no kind of oracle message to ask. -/
theorem decision_keys : decision.signature.interface.keys = [] := by decide +kernel

/-- The hearer takes the claim at the two naturals. -/
theorem hearer_shape : hearer.signature.naturals = 2 ∧ hearer.signature.parameters = [.bool] := by
  decide +kernel

/-- The speaker takes the claim and the prover's value below the size, at the two naturals and
the addresses of the two roles, and says values and hears coins. -/
theorem speaker_shape : speaker.signature.naturals = 4 ∧
    speaker.signature.parameters = [.bool, challenge 1] ∧
    speaker.signature.interface.keys = [Core.send.key, Core.getCoin.key] := by
  decide +kernel

/-- The decision takes the claim and what the hearer gives, at the two naturals. -/
theorem decision_shape : decision.signature.naturals = 2 ∧
    decision.signature.parameters = [.bool, hearer.signature.result] := by
  decide +kernel

/-! ## The scheme's programs -/

theorem relation_checked : relation.check = .ok () := by decide +kernel

/-- The scheme's hearer is the projected hearer, restricted, at every count and top value. -/
theorem heard (count top : Nat) : (scheme count top).hearer vocabulary = some hearer := by
  simp only [CheckedScheme.hearer, CheckedScheme.claimStage, scheme, List.getLast?_singleton,
    Option.bind_some, ResolvedDescription.roleProgram?, hearerCode_projected, Option.map_some,
    hearer]

/-- The scheme's decision is the projected decision, restricted, at every count and top value. -/
theorem decided (count top : Nat) : (scheme count top).decision vocabulary = some decision := by
  simp only [CheckedScheme.decision, CheckedScheme.claimStage, scheme, List.getLast?_singleton,
    Option.bind_some, ResolvedDescription.roleProgram?, decisionCode_projected, Option.map_some,
    decision]

/-- The scheme's speaking group is the prover alone, and its program is the projected one,
restricted, at every count and top value. -/
theorem spoke (count top : Nat) : (scheme count top).speaker vocabulary = some speaker := by
  simp only [CheckedScheme.speaker, CheckedScheme.claimStage, scheme, List.getLast?_singleton,
    Option.bind_some, show CheckedScheme.speakers repeatedLinked.source.signature = [0] from rfl,
    ResolvedDescription.roleProgram?, speakerCode_projected, Option.map_some, speaker]

/-- The scheme's verifier, at a registry that reads its deployment with the line's reader, is
the wrapper of the line around the hearer and the decision. -/
theorem generated (count top : Nat) {deployments : Deployments}
    (read : deployments.reader? (lineDeployment purpose 0 1 1) = some (lineReader 1 1)) :
    (scheme count top).verifier vocabulary deployments = some (lineEntry purpose 0 1 1 hearer
      decision 2 [repeated.signature.claim, repeated.signature.transcript,
        repeated.signature.output] []) := by
  unfold CheckedScheme.verifier Deployments.verifier
  rw [heard, decided]
  simp only [show (scheme count top).deployment = lineDeployment purpose 0 1 1 from rfl, read]
  rfl

/-- The games of the scheme take a Boolean claim, bytes of a proof and a value below the size as
the witness, at a registry that reads its deployment with the line's reader. -/
theorem inputs (count top : Nat) {deployments : Deployments}
    (read : deployments.reader? (lineDeployment purpose 0 1 1) = some (lineReader 1 1)) :
    (scheme count top).inputs vocabulary deployments =
      some ⟨.bool, .bytes, .bounded (challengeSize top)⟩ := by
  unfold CheckedScheme.inputs
  rw [generated count top read]
  rfl

/-- The root of the scheme's line: that of its verifier, at which its sender starts the line. -/
def root : ByteArray :=
  lineRoot purpose 0 1 1 hearer decision 2
    [repeated.signature.claim, repeated.signature.transcript, repeated.signature.output] []

/-- The scheme's prover, at a registry that reads its deployment with the line's reader, is the
sender of the line at the root of its verifier, around the program of its speaking group. -/
theorem proved (count top : Nat) {deployments : Deployments}
    (read : deployments.reader? (lineDeployment purpose 0 1 1) = some (lineReader 1 1)) :
    (scheme count top).prover vocabulary deployments = some (senderInstance root 0 1 1 speaker 2 2
      [.bool, challenge 1, speaker.signature.result] []) := by
  unfold CheckedScheme.prover Deployments.prover
  rw [heard, decided, spoke]
  simp only [show (scheme count top).deployment = lineDeployment purpose 0 1 1 from rfl, read]
  show lineProver purpose 0 1 1 repeated.signature hearer decision speaker = _
  unfold lineProver
  rw [speaker_shape.2.1, speaker_shape.2.2]
  rfl

/-- The calling convention of the prover holds at every count and top value: the sender takes
a tag, the Boolean claim and the prover's value below the size, which is the relation's witness,
and gives bytes. -/
theorem proverInputs (count top : Nat) {deployments : Deployments}
    (read : deployments.reader? (lineDeployment purpose 0 1 1) = some (lineReader 1 1)) :
    (scheme count top).proverInputs vocabulary deployments =
      some ⟨.bool, .bytes, .bounded (challengeSize top)⟩ := by
  unfold CheckedScheme.proverInputs
  rw [inputs count top read, proved count top read]
  have given : parametersAt (senderInstance root 0 1 1 speaker 2 2
      [.bool, challenge 1, speaker.signature.result] []) (scheme count top).naturals =
      [.bytes, .bool, .bounded (challengeSize top)] := rfl
  have result : (senderInstance root 0 1 1 speaker 2 2 [.bool, challenge 1,
      speaker.signature.result] []).signature.result.eval (scheme count top).naturals [] [] =
      .bytes := rfl
  have context : (scheme count top).contextAt = [] := rfl
  have positive : (GroundTy.bounded (challengeSize top)).hasValue = true :=
    decide_eq_true (challengeSize_pos top)
  simp only [Option.bind_eq_bind, Option.bind_some, given, context, result, List.length_nil,
    List.drop_zero, List.take_zero, GroundTy.sameAll, GroundTy.same_self, positive, Bool.and_self,
    ↓reduceIte]

variable {I : Interpretation vocabulary}

/-- That a claim is valid: it is true, of some witness. -/
def valid (stated : El I.carrier .bool) : Prop :=
  ∃ witness, holdsTrue (encode I.carrier .bool stated) witness

/-- A claim reads at the hearer's parameters. -/
theorem hearer_reads (count top : Nat) (stated : El I.carrier .bool) :
    ReadsAll I (groundAll [count, top] [] [] hearer.signature.parameters)
      [encode I.carrier .bool stated] := by
  rw [hearer_shape.2]
  exact (readsAll_cons I).mpr ⟨reads_encode I _ _, rfl⟩

/-- The hearer of the scheme, read over universal values, is the hearing of the loop. -/
theorem hearing_same (count top : Nat) (stated : El I.carrier .bool) :
    (valueInteraction I hearer decision [count, top] .bool).hearing stated =
      ((loopInteraction noAnswers count top).comap (encode I.carrier .bool)).hearing stated := by
  unfold valueInteraction hearingOf hearer
  dsimp only
  rw [meaning_restrict_of_linked hearerCode hearerCode_linked]
  exact (hearing_code (decode I.carrier) repeatedExport.supported hearerCode_projected
    (sizes := [count, top]) rfl stated).trans (repeated_hearing noAnswers count top _)

/-- The hearer has at most as many blocks as rounds. -/
theorem atMost (count top : Nat) (stated : El I.carrier .bool) :
    ((valueInteraction I hearer decision [count, top] .bool).hearing stated).blocksAtMost
      count := by
  rw [hearing_same]
  exact Hearing.blocksAtMost_map (bound count) _ (rounds_blocks noAnswers count top _)

/-- A transcript that the hearing of the loop reaches is the one that the loop binds of some
rounds. -/
theorem reached_bound {count top : Nat} {claim : Val I.carrier}
    {path : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)} {transcript : Val I.carrier}
    (reached : ((loopInteraction noAnswers count top).hearing claim).advance path =
      some (.done transcript)) :
    ∃ heard, transcript = bound count heard := by
  change ((rounds noAnswers count top).hearing claim |>.map (bound count)).advance path = _
    at reached
  rw [Hearing.advance_map, Option.map_eq_some_iff] at reached
  obtain ⟨ended, -, changed⟩ := reached
  cases ended with
  | done heard => exact ⟨heard, (Hearing.done.inj changed).symm⟩
  | reject => cases changed
  | hear _ => cases changed
  | coin _ _ => cases changed

/-- The claim and a transcript that the hearer reaches read at the decision's parameters: the
hearer is checked, so the transcript at which it ends reads at its result. -/
theorem decision_reads {count top : Nat} {stated : El I.carrier .bool}
    {path : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)} {transcript : Val I.carrier}
    (reached : ((valueInteraction I hearer decision [count, top] .bool).hearing stated).advance
      path = some (.done transcript)) :
    ReadsAll I (groundAll [count, top] [] [] decision.signature.parameters)
      [encode I.carrier .bool stated, transcript] := by
  have readsTranscript : Reads I (hearer.signature.result.eval [count, top] [] []) transcript :=
    Safe.done_of_advance (decode I.carrier)
      (meaning_safe I false hearer hearer_checked [count, top] _ hearer_shape.1.symm
        (hearer_reads count top stated)) reached
  rw [decision_shape.2]
  exact (readsAll_cons I).mpr ⟨reads_encode I _ _, (readsAll_cons I).mpr ⟨readsTranscript, rfl⟩⟩

/-- Read as deciding, the decision gives what the decision fold of the loop gives, at every
claim and transcript (`decision_code`). -/
theorem decision_answered (count top : Nat) (claim transcript : Val I.carrier) :
    answeredBy I noAnswers (meaning I decision [count, top] [claim, transcript]) =
      answeredBy I noAnswers (linkedDecision I repeatedLinked [count, top] claim transcript) := by
  unfold decision
  rw [meaning_restrict_of_linked decisionCode decisionCode_linked]
  unfold answeredBy
  rw [decision_code decisionCode_projected (sizes := [count, top]) rfl]

/-- The hearer asks only `receive` and `coin`, as its checked interface says. -/
theorem only (count top : Nat) (stated : El I.carrier .bool) :
    Effects.Only [Core.coin.key, Core.receive.key]
      (meaning I hearer [count, top] [encode I.carrier .bool stated]) :=
  (Effects.of_checked I false hearer hearer_checked [count, top] _).mono hearer_keys

/-- The hearer ends with a verdict on every path: it is checked and cannot stop. -/
theorem total (count top : Nat) (stated : El I.carrier .bool) :
    EndsByVerdict (meaning I hearer [count, top] [encode I.carrier .bool stated]) :=
  endsByVerdict_of_safe
    (meaning_safe I false hearer hearer_checked [count, top] _ hearer_shape.1.symm
      (hearer_reads count top stated))
    (meaning_neverStops I false hearer hearer_checked hearer_stopFree [count, top] _
      hearer_shape.1.symm (hearer_reads count top stated))

/-- The relation's meaning is the claim. -/
theorem relation_meaning (count top : Nat) (stated : El I.carrier .bool)
    (witness : Val I.carrier) :
    meaning I relationR [count, top] [.bool stated, witness] = pure (.bool stated) := rfl

/-- A claim is valid exactly where the relation holds of it and some value below the size. -/
theorem related (count top : Nat) (stated : El I.carrier .bool) :
    valid stated ↔ ∃ witnessed : El I.carrier (.bounded (challengeSize top)),
      relates I relationR [count, top] [encode I.carrier .bool stated,
        encode I.carrier (.bounded (challengeSize top)) witnessed] := by
  refine ⟨fun ⟨_, held⟩ => ⟨⟨0, challengeSize_pos top⟩, ?_⟩, fun ⟨_, held⟩ => ⟨(), ?_⟩⟩
  · show meaning I relationR [count, top] [.bool stated, _] = pure (.bool true)
    rw [relation_meaning]
    exact congrArg pure held
  · have same : meaning I relationR [count, top] [.bool stated, _] = pure (.bool true) := held
    rw [relation_meaning, OracleComp.pure_inj] at same
    exact same

end

end QuodSchemes.RepeatedRound.Generated
