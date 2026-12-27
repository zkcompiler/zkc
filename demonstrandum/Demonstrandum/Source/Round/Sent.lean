module

public import Demonstrandum.Source.Round.Prover
public import Demonstrandum.Bridge.Opening.Grounds

/-!
# The prover of a round that commits, at names over chunks

What a scheme deployed over a line with commitments asks of its speaking group
(`QuodLibrary.Transport.accepts_of_inHand`) is about its program **at names**
(`Demonstrandum.Opening.speakingNames`): a value is said as its chunk, a committed message as its
payload in the clear, and a handle is the number of the payloads committed before it. Whatever
answers the group's own operations and whichever coins are chosen along the path, the program ends
the hearing with payloads in the clear at the transcript that it gives, and the ideal decision
accepts there.

**Names over chunks are a writing** (`Round.Writing.sent`), so the prover of a round is at it as it
is over universal values. What it owes of an entry of the wire is what the deployment is asked for:

- a committed message, that a commitment serves its label (`Round.Writing.sent_committed`);
- a value said, that the formats read back what they write of its type
  (`Round.Writing.sent_said`).

Then the statement of the prover at this writing is what the deployment takes
(`Round.Passes.sent`), and it has it from the author's part (`Round.Prover.sent`). Nothing here is
about a commitment, a line or the bytes of a proof.
-/

namespace Demonstrandum.Source.Round

open Quod.Datum OracleSpec OracleComp Demonstrandum.Opening

variable {v : Vocabulary}

@[expose] public section

/-! ## The writing -/

/-- What payloads answer through a function on them is what the payloads that it gives answer. -/
theorem payloads_mapHandle {I : Interpretation v} {Payload Other : OracleLabel → Type}
    (read : (label : OracleLabel) → Other label → QueryPosition I label → AnswerOf I label)
    (change : (label : OracleLabel) → Payload label → Other label)
    (before : Handles OracleLabel Payload) :
    (Behind.payloads fun label payload => read label (change label payload)).answers before =
      (Behind.payloads read).answers (before.mapHandle change) := by
  refine congrArg QueryImpl.mk (funext fun asked => ?_)
  have look : (before.mapHandle change)[asked.2.1]? =
      (before[asked.2.1]?).map fun entry => ⟨entry.1, change entry.1 entry.2⟩ := List.getElem?_map
  rw [look]
  rcases before[asked.2.1]? with _ | ⟨label, payload⟩
  · rfl
  · by_cases same : label = asked.1
    · subst same; simp
    · simp [same]

/-- **At names over chunks**: a value is said as its chunk, and a committed message as its payload
in the clear, one that a commitment serves (`Demonstrandum.Opening.speakingNames`). -/
def Writing.sent (I : Interpretation v) (g : Grounds) (profile : Nat) :
    Writing I (Heard (List UInt8) OracleLabel (Provider.Unsalted (SentOf I g))) (SentOf I g) where
  speak := speakingNames I g profile
  reading := .payloads (fun _ => Unit) (heardChunk I profile)
  behind := .payloads fun label payload => I.read label payload.val
  payloads := Handles.mapHandle fun _ payload => payload.val
  append := Handles.mapHandle_append fun label (payload : SentOf I g label) => payload.val
  answers := payloads_mapHandle I.read fun label (payload : SentOf I g label) => payload.val
  awaits operation coin count hears := by
    obtain ⟨declaration, naturals, types, admitted, arguments⟩ := operation
    have same := declaration_of_key Core.getCoin declaration naturals types admitted rfl
      (by simp only at hears; simp [hears])
    subst same
    show (if _ : _ = true then _ else _) = _
    rw [dite_eq_left_of_eq_true (eq_true coin)]
    rfl

end

public section

variable {I : Interpretation v} {g : Grounds} {profile : Nat}

/-! ## What it owes of the wire -/

/-- **A value said is written**, where the formats read back what they write of its type. -/
theorem Writing.sent_said {type : GroundTy}
    (back : ∀ value : El I.carrier type, ReadsBack (I := I) profile (encode I.carrier type value)) :
    (Writing.sent I g profile).Writes (.said type) := by
  intro data value operation sends given count
  obtain ⟨reply, replied⟩ := sends_reply operation sends
  have sent : sentChunk I profile operation =
      some (writeUniversal I.formats profile (encode I.carrier type value)) := by
    rw [sentChunk_send profile operation sends]
    unfold sentValue
    rw [given]
    rfl
  refine ⟨.plain (writeUniversal I.formats profile (encode I.carrier type value)), reply, ?_, ?_⟩
  · obtain ⟨declaration, naturals, types, admitted, arguments⟩ := operation
    have same := declaration_of_key Core.send declaration naturals types admitted rfl
      (by simp only at sends; simp [sends])
    subst same
    let operation : Operation I := ⟨Core.send, naturals, types, admitted, arguments⟩
    show ((match sentChunk I profile operation, decode I.carrier operation.reply (.tuple []) with
      | some chunk, some reply => Speaking.say (.plain chunk) >>= fun _ => pure (reply, count)
      | _, _ => leave I .fault) : Speaking (signature I) (Heard (List UInt8) OracleLabel
        (Provider.Unsalted (SentOf I g))) (CoinOf I) (El I.carrier operation.reply × Nat)) = _
    rw [sent, replied]
    rfl
  · show (chunkReader I profile type _).filter _ = _
    rw [back value type data value (decode_encode I.carrier type value)]
    simp [holdsHandle_encode I.carrier type data value]

/-- **A committed message is written**, where a commitment serves its label. -/
theorem Writing.sent_committed {label : OracleLabel} (served : g.serves label = true) :
    (Writing.sent I g profile).Writes (.committed label) := by
  intro kind operation sends labelled payload given before
  subst labelled
  refine ⟨.oracle (operation.label kind) ((), ⟨payload, served⟩),
    operation.made sends (by decide) ((Writing.sent I g profile).payloads before).length,
    ⟨payload, served⟩, ?_, operation.encode_made sends _ _, ?_,
    (Handles.length_mapHandle (fun label (payload : SentOf I g label) => payload.val) before).symm,
    rfl⟩
  · have read : sent? I g (operation.label kind) (encode I.carrier _ payload) =
        some ⟨payload, served⟩ := by
      unfold sent?
      rw [dite_eq_left_of_eq_true (eq_true served), decode_encode]
      rfl
    show (match operation.declaration.key with | .ofKind _ .send => _ | _ => _) = _
    rw [sends]
    dsimp only
    rw [given]
    dsimp only
    rw [read, operation.decode_made sends (by decide)]
  · show (if same : operation.label kind = operation.label kind then _ else _) = _
    rw [dite_eq_left_of_eq_true (eq_true rfl)]
    show (decode I.carrier (handleOf (operation.label kind)) (.handle _ _ _ before.length)).map
      _ = _
    rw [show decode I.carrier (handleOf (operation.label kind)) (.handle (operation.label kind).kind
      (operation.label kind).naturals (operation.label kind).types before.length) =
        some ⟨before.length⟩ from decode_encode I.carrier (handleOf (operation.label kind)) ⟨_⟩]
    rfl

/-- **What a wire asks of a deployment**: that a commitment serves each label at which the wire
commits, and that the formats read back what they write of each type at which it says a value. -/
theorem Writing.sent_writes {wire : List Entry}
    (served : ∀ label, .committed label ∈ wire → g.serves label = true)
    (back : ∀ type, .said type ∈ wire → ∀ value : El I.carrier type,
      ReadsBack (I := I) profile (encode I.carrier type value)) :
    ∀ entry ∈ wire, (Writing.sent I g profile).Writes entry
  | .said type, member => sent_said (back type member)
  | .committed label, member => sent_committed (served label member)
  | .drawn _, _ | .row _ _, _ => trivial

/-! ## The use of the statement over a commitment -/

variable [∀ type, SampleableType (CoinOf I type)] {exported : Exported v}
  {sizes addresses : List Nat} {tape : Tape I} {fixed : QueryImpl (signature I) Option}
  {claim : El I.carrier (claimType exported.description sizes)}
  {witnesses : ElAll I.carrier (witnessTypes exported.description sizes)}
  {holds : El I.carrier (outputType exported.description sizes) →
    ElAll I.carrier (resultTypes exported.description sizes) → Prop}

/-- **Over a commitment**: the program that projection gives of the speaking roles, at a tape, read
at names, ends the hearing with payloads in the clear of the hearer and the decision that projection
gives. This is at every fixed answer of the group's own operations and at every chooser of coins, at
the transcript that the program gives, and the ideal decision gives there an output claim that
`holds` relates to the results. It is what the completeness of a scheme deployed over a commitment
asks of its prover. -/
theorem Passes.sent (sized : sizes.length = naturalsOf exported.description)
    (inClass : isRound exported.description = true) {hearer decision speaker : Resolved}
    (heard : exported.description.hearer? v = some hearer)
    (decides : exported.description.roleProgram? v .decide = some decision)
    (spoke : exported.description.roleProgram? v (.live (speakers exported.description)) =
      some speaker)
    (core : Passes (.sent I g profile) exported sizes addresses (fixedly fixed) tape claim
      witnesses holds)
    (choose : Path (Heard (List UInt8) OracleLabel (Provider.Unsalted (SentOf I g)))
      (CoinTypeOf v) (CoinOf I) → (type : CoinTypeOf v) → CoinOf I type) :
    ∃ output results, holds output results ∧
      Ends (((namesOf I profile hearer decision sizes (claimType exported.description sizes)).over
          (Provider.Unsalted (SentOf I g))).hearing claim)
        (fun transcript view => view = transcript.1 ∧
          ((namesOf I profile hearer decision sizes
            (claimType exported.description sizes)).ideal (fun _ => Unit)
              fun label (payload : SentOf I g label) => I.read label payload.val).accepts claim
                transcript (encode I.carrier _ output))
        (Speaking.said fixed (fun path type => some (choose path type))
          ((·.1) <$> (simulateQ (speakingNames I g profile) (givenView I <$> resolved I tape
            (meaning I speaker (sizes ++ addresses)
              (encode I.carrier _ claim :: encodeAll I.carrier _ witnesses)))).run 0) []) := by
  let read := fun label (payload : SentOf I g label) => I.read label payload.val
  let names := namesOf I profile hearer decision sizes (claimType exported.description sizes)
  let ran := exported.description.run I (speakers exported.description) (sizes ++ addresses)
    (encode I.carrier _ claim :: encodeAll I.carrier _ witnesses)
  have stepped := (Code.of_round exported sized inClass).inStep sized
    (keeps_payloads (Salt := fun _ => Unit) (hearsHandles_heardChunk I profile)
      (hearsPlain_heardChunk I profile) read) (claim := (encode I.carrier _ claim, []))
    (before := []) rfl
  have hearing : (names.over (Provider.Unsalted (SentOf I g))).hearing claim =
      ((exported.detailedAt I (heardChunk I profile) (payloadsHeard (List UInt8) (fun _ => Unit)
        read) sizes).hearing (encode I.carrier _ claim, [])).map
          fun ended => (Source.wireOf ended.1, ended.2) := by
    refine (keeping_payloadsHeard (Salt := fun _ => Unit) read _ []).symm.trans ?_
    refine Eq.trans (congrArg _ ((hearing_code (heardChunk I profile) heard _).trans
      (publicHearing_eq _ _ _ _ _))) ?_
    exact Keeping.hearing_map _ _ _ _
  have passed : FailsAtMost (fixedly fixed) uniformly
      ((names.over (Provider.Unsalted (SentOf I g))).hearing claim)
      (givenView I <$> ((·.1) <$> (Writing.sent I g profile).run tape ran 0))
      (fun transcript view => view = transcript.1 ∧ ∃ output results, holds output results ∧
        (names.ideal (fun _ => Unit) read).accepts claim transcript (encode I.carrier _ output))
      0 := by
    rw [hearing]
    refine FailsAtMost.mapResult (givenView I) ?_
    unfold Passes at core
    refine ((FailsAtMost.inStep stepped.swap core).map _).mono ?_ le_rfl
    rintro path transcript mine reached ⟨packet, rfl, values, ⟨said, others, shaped, -, decided,
      -⟩, output, results, rfl, gave, held⟩
    refine ⟨by rw [shaped]; rfl, output, results, held, ?_⟩
    refine (decideWith_byPosition _ packet.2 _ (encode I.carrier _ output)).mpr ?_
    show simulateQ _ (decidingOf I (meaning I decision sizes [encode I.carrier _ claim,
      Source.wireOf packet.1])).run = _
    rw [roleDecision_code decides]
    exact congrArg OptionT.run (decided.trans (outputAt_of_gives (.payloads read) gave))
  obtain ⟨view, path, transcript, said, reached, same, output, results, held, accepted⟩ :=
    passed.chosen choose
  refine ⟨output, results, held, view, path, transcript, ?_, reached, same, accepted⟩
  refine (congrArg (Speaking.said fixed _ · []) ?_).trans said
  rw [ResolvedDescription.roleProgram_run spoke, ← resolved_map]
  refine (congrArg ((·.1) <$> ·)
    ((Writing.sent I g profile).run_map tape (givenView I) ran 0)).trans ?_
  simp only [Functor.map_map]

/-- **The prover of a scheme deployed over a commitment, from the author's part.** Where a
commitment serves the labels at which the round commits, the formats read back the values that it
says, and the round completes at a claim and a witness of each speaking role, the program that
projection gives of the speaking roles, each at the address of its position, ends the hearing at
names at a transcript at which the ideal decision accepts, at every tape
(`Round.Passes.sent`). -/
theorem Prover.sent (prover : Prover I exported sizes)
    (sized : sizes.length = naturalsOf exported.description)
    (inClass : isRound exported.description = true) {hearer decision speaker : Resolved}
    (heard : exported.description.hearer? v = some hearer)
    (decides : exported.description.roleProgram? v .decide = some decision)
    (spoke : exported.description.roleProgram? v (.live (speakers exported.description)) =
      some speaker)
    (served : ∀ label, .committed label ∈ wire exported.description sizes →
      g.serves label = true)
    (back : ∀ type, .said type ∈ wire exported.description sizes →
      ∀ value : El I.carrier type, ReadsBack (I := I) profile (encode I.carrier type value))
    (completes : Completes I exported sizes claim witnesses holds)
    (fixed : QueryImpl (signature I) Option) (tape : Tape I)
    (choose : Path (Heard (List UInt8) OracleLabel (Provider.Unsalted (SentOf I g)))
      (CoinTypeOf v) (CoinOf I) → (type : CoinTypeOf v) → CoinOf I type) :
    ∃ output results, holds output results ∧
      Ends (((namesOf I profile hearer decision sizes (claimType exported.description sizes)).over
          (Provider.Unsalted (SentOf I g))).hearing claim)
        (fun transcript view => view = transcript.1 ∧
          ((namesOf I profile hearer decision sizes
            (claimType exported.description sizes)).ideal (fun _ => Unit)
              fun label (payload : SentOf I g label) => I.read label payload.val).accepts claim
                transcript (encode I.carrier _ output))
        (Speaking.said fixed (fun path type => some (choose path type))
          ((·.1) <$> (simulateQ (speakingNames I g profile) (givenView I <$> resolved I tape
            (meaning I speaker
              (sizes ++ List.range exported.description.source.signature.roles.length)
              (encode I.carrier _ claim :: encodeAll I.carrier _ witnesses)))).run 0) []) :=
  (prover.passes completes (.sent I g profile) (Writing.sent_writes served back) _ List.length_range
    (fixedly fixed) tape).sent sized inClass heard decides spoke choose

end

end Demonstrandum.Source.Round
