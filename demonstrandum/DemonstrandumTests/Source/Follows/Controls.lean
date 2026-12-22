module

public import DemonstrandumTests.Source.Follows.Readers
public import DemonstrandumTests.Source.Follows.Runs
public import DemonstrandumTests.Source.Follows.Caller
public import DemonstrandumTests.Source.Follows.Valued
import Demonstrandum.Bridge.Line.HeardValues

/-!
# Controls of what the rules ask of what is kept

Each condition of the rules on what is kept and on what answers a query refuses what it should. In
hand: the interpretation
`plain`, the reader of values, and two messages, `zero` and `one`, that answer zero and
one at every position.

- **Answers that are not of what was heard** are refused at the check: at answers fixed to zero
  beforehand, the steps of a check of a message that is one follow no part whose check says that
  the message is zero (`fixed_answers_refused`).
- **A frame that keeps what was not heard** is refused at the node that hears
  (`other_message_refused`), at the start of a loop (`start_refused`) and at the end of a round
  (`round_refused`), and at a root (`root_start_refused`).
- **Answers that change** make no keeping (`last_message_refused`): one that keeps the last
  message alone.
- **A message not yet heard** has no verdict (`unheard_refused`): the check of a handle that the
  table does not hold follows no part at all, and the callee's decision there is not settled
  (`callee_unsettled`). With the message heard later the verdict could be either.
- **A reader that takes a handle written in plain** gives the handle of a message that was not
  heard, and its check follows no part (`trusting_handle_refused`); one that reads a natural from an
  oracle message adds to the table where a plain value was to be heard
  (`counting_table_refused`).
-/

namespace DemonstrandumTests.Source.Follows.Controls

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp
open DemonstrandumTests.Layers DemonstrandumTests.ValueReader
open DemonstrandumTests.Source.Follows.Readers DemonstrandumTests.Source.Follows.Runs

@[expose] public section

/-! ## In hand -/

/-- The salts: none. -/
abbrev Plainly : OracleLabel → Type := fun _ => Unit

/-- What the line says in plain: values. -/
abbrev Said : Type := Val plain.carrier

/-- What is heard: values, and messages by their answers. -/
abbrev Messages : Type := Heard Said OracleLabel (Salted Plainly Answering)

/-- A message is its answers. -/
abbrev itself (label : OracleLabel) (message : Answering label) :
    QueryPosition plain label → AnswerOf plain label := message

/-- The table of one message that answers a natural everywhere. -/
abbrev holding (value : Nat) : Handles OracleLabel (Salted Plainly Answering) :=
  [⟨layerLabel, (), constant value⟩]

/-- What a message that answers a natural answers. -/
theorem holds_constant (value : Nat) :
    Handles.Holds (holding value) layerLabel 0 (constant value) :=
  ⟨(), rfl⟩

/-- The tables of two messages differ. -/
theorem holding_injective {first second : Nat} (same : holding first = holding second) :
    first = second := by
  have messages := (holds_constant first).unique (same ▸ holds_constant second)
  exact congrFun messages (positionAt ⟨0, by decide⟩)

/-- The first position. -/
abbrev origin : Fin length := ⟨0, by decide⟩

/-- The handle of the first message heard. -/
abbrev firstHandle : Val plain.carrier := .handle layer.key [] [] 0

/-! ## One reading, one verdict -/

/-- A reading judges one condition. -/
theorem judges_one {α : Type} {reading : OptionT Option α} {first second : Prop} {value other : α}
    (left : Judges reading first value) (right : Judges reading second other) :
    first ↔ second := by
  constructor
  · intro holds
    exact (((right.iff value).mp (left.1 holds))).1
  · intro holds
    exact (((left.iff other).mp (right.1 holds))).1

/-- What a check followed by a constant judges, the check judges. -/
theorem judges_then {α : Type} {reading : OptionT Option Unit} {accepts : Prop} {value : α}
    (judged : Judges (reading >>= fun _ => pure value) accepts value) :
    Judges reading accepts () := by
  rcases reading with _ | _ | ⟨⟩
  · exact absurd rfl judged.settled
  · refine ⟨fun holds => ?_, fun _ => rfl⟩
    exact absurd (congrArg OptionT.run (judged.1 holds)) (by intro no; cases no)
  · refine ⟨fun _ => rfl, fun fails => ?_⟩
    exact absurd (congrArg OptionT.run (judged.2 fails)) (by intro no; cases no)

section Unique

variable {Inner Message Kept Before Transcript After Other : Type}
  {site : Site plain Inner Message Kept} {first : Frame plain Kept Before}
  {last : Frame plain Kept After} {others : Frame plain Kept Other}
  {group reader readers : List Local}
  {part : Part plain Message Before Transcript After}
  {second : Part plain Message Before Transcript Other}
  {next : Before → Transcript → After} {nextOther : Before → Transcript → Other}
  {fields fieldsOther : Before → Transcript → List (Val plain.carrier)} {frame : Before}

/-- Two parts that hear alike and that one run follows keep the same at every end reached. -/
theorem kept_one (follows : FollowsAt site first last group reader part next fields frame)
    (also : FollowsAt site first others group readers second nextOther fieldsOther frame)
    (alike : second.hearing frame = part.hearing frame) {path transcript}
    (reached : (part.hearing frame).advance path = some (.done transcript)) :
    last.kept (next frame transcript) = others.kept (nextOther frame transcript) := by
  obtain ⟨held, along, same, -⟩ := Hearing.InStep.endAt follows path reached
  obtain ⟨held', along', same', -⟩ := Hearing.InStep.endAt also path (alike ▸ reached)
  rw [along] at along'
  cases along'
  exact congrArg Prod.snd (same.symm.trans same')

end Unique

/-- The check of the callee, in the frame after its position. -/
abbrev checkFrame (Kept : Type) (kept : Kept) :
    Frame plain Kept ((Entry plain Plainly Answering) × Entry plain Plainly Answering) :=
  ⟨fun frame => frame.2.1 :: [.tuple [], frame.1.1], fun frame => frame.2.1 :: [frame.1.1],
    fun _ => kept⟩

/-- The site of the callee at a keeping, and at a reader. -/
abbrev calleeSite {Message Kept : Type} (keeping : Keeping plain Line Message Kept)
    (read : Reader plain Line := values) : Site plain Line Message Kept :=
  siteOf plain read keeping probeLinked []

/-- The steps of the callee's check follow a part that checks a condition only where the reading
judges it. -/
theorem check_judged {Message Kept : Type}
    {keeping : Keeping plain Line Message Kept}
    {kept : Kept} {holds : (Entry plain Plainly Answering) × Entry plain Plainly Answering → Prop}
    {frame : (Entry plain Plainly Answering) × Entry plain Plainly Answering}
    {read : Reader plain Line}
    (follows : FollowsAt (calleeSite keeping read) (checkFrame Kept kept) (checkFrame Kept kept)
      [.check 0 [] [2, 0]] [.check 0 [] [1, 0]] (checkPart holds) (fun frame _ => frame)
      (fun _ _ => []) frame) :
    Judges (judgedBy plain (keeping.answers kept)
      (meaning plain Caller.zeroAtR [] [frame.1.1, frame.2.1] >>= checked)) (holds frame) () := by
  obtain ⟨_, _, _, reads⟩ := Hearing.InStep.endAt follows [] rfl
  have here := reads [] []
  simp only [Local.decidesAll, Local.decides, bind_assoc, map_eq_bind_pure_comp, pure_bind,
    Function.comp_apply, List.append_nil, checkPart, and_true] at here
  rw [← bind_assoc, judgedBy_bind] at here
  simp only [judgedBy_pure] at here
  exact judges_then here

/-- The frame of the check at the first message's handle and the first position. -/
abbrev asking (table : Handles OracleLabel (Salted Plainly Answering)) :
    (Entry plain Plainly Answering) × Entry plain Plainly Answering :=
  ((firstHandle, table), (.nat (origin : Fin length).val, table))

/-! ## Answers that are not of what was heard -/

/-- What the callee's check says at one answer to its query. -/
theorem check_at (known : Known plain) (answer : Nat)
    (answered : known ⟨layerLabel, 0, positionAt origin⟩ =
      some (show AnswerOf plain layerLabel from answer)) :
    Judges (judgedBy plain known
      (meaning plain Caller.zeroAtR [] [firstHandle, .nat (origin : Fin length).val] >>= checked))
      (answer = 0) () := by
  rw [show meaning plain Caller.zeroAtR [] [firstHandle, .nat (origin : Fin length).val] = _ from
    Caller.zeroAt_meaning (I := plain) ⟨0⟩ origin, bind_assoc]
  simp only [pure_bind]
  rw [judgedBy_queryNode (I := plain) (known := known) ⟨0⟩ origin answered
    fun answer => checked (.bool (decide (answerNat answer = 0)))]
  exact (checked_judges _ _).congr decide_eq_true_iff

/-- **Answers that are not of what was heard are refused.** The message heard is one everywhere,
and what is kept answers zero: the steps of the check do not follow the part whose check says
that the message heard is zero. -/
theorem wrong_answer_refused {Message Kept : Type}
    {keeping : Keeping plain Line Message Kept}
    {kept : Kept} (answered : keeping.answers kept ⟨layerLabel, 0, positionAt origin⟩ =
      some (show AnswerOf plain layerLabel from (0 : Nat))) :
    ¬ FollowsAt (calleeSite keeping) (checkFrame Kept kept) (checkFrame Kept kept)
      [.check 0 [] [2, 0]] [.check 0 [] [1, 0]]
      (checkPart fun frame => Caller.Zero itself frame.1.1 frame.2.1 frame.2.2)
      (fun frame _ => frame) (fun _ _ => []) (asking (holding 1)) := by
  intro follows
  have zero := (judges_one (check_at _ 0 answered) (check_judged follows)).mp rfl
  exact absurd ((Caller.zero_iff itself origin (holds_constant 1)).mp zero) (by decide)

/-- The same steps follow that part at the payloads heard, whatever the message. -/
theorem heard_answer_followed (value : Nat) :
    FollowsAt (calleeSite (payloadsHeard Said Plainly itself))
      (checkFrame _ (holding value)) (checkFrame _ (holding value))
      [.check 0 [] [2, 0]] [.check 0 [] [1, 0]]
      (checkPart fun frame => Caller.Zero itself frame.1.1 frame.2.1 frame.2.2)
      (fun frame _ => frame) (fun _ _ => []) (asking (holding value)) :=
  FollowsAt.check _ _ 0 [] [2, 0] [1, 0] _ _
    (Caller.zeroAt_judges itself 0 (constant value) origin (holding value) (holds_constant value))

/-- A reading of the messages that answers zero for every layer, whatever the layer is. -/
def forged (label : OracleLabel) (message : Answering label) :
    QueryPosition plain label → AnswerOf plain label :=
  if same : label = layerLabel then same ▸ constant 0 else message

/-- The forged reading is refused where the message heard is one. -/
theorem forged_refused :
    ¬ FollowsAt (calleeSite (payloadsHeard Said Plainly forged))
      (checkFrame _ (holding 1)) (checkFrame _ (holding 1))
      [.check 0 [] [2, 0]] [.check 0 [] [1, 0]]
      (checkPart fun frame => Caller.Zero itself frame.1.1 frame.2.1 frame.2.2)
      (fun frame _ => frame) (fun _ _ => []) (asking (holding 1)) :=
  wrong_answer_refused (((holds_constant 1).answers forged (positionAt origin)).trans rfl)

/-- So is every reading fixed beforehand that answers zero there. -/
theorem fixed_refused (answers : QueryImpl (Asks plain) Id)
    (zero : answers ⟨layerLabel, 0, positionAt origin⟩ =
      (show AnswerOf plain layerLabel from (0 : Nat))) :
    ¬ FollowsAt (calleeSite (fixedAnswers Line
        answers)) (checkFrame Unit ()) (checkFrame Unit ())
      [.check 0 [] [2, 0]] [.check 0 [] [1, 0]]
      (checkPart fun frame => Caller.Zero itself frame.1.1 frame.2.1 frame.2.2)
      (fun frame _ => frame) (fun _ _ => []) (asking (holding 1)) :=
  wrong_answer_refused (congrArg some zero)

/-! ## A message not yet heard -/

/-- **A check of a message that is not kept follows no part**: whatever condition it is said to
check. -/
theorem unheard_refused (read : Reader plain Line)
    (holds : (Entry plain Plainly Answering) × Entry plain Plainly Answering → Prop) :
    ¬ FollowsAt (calleeSite (payloadsHeard Said Plainly itself) read)
      (checkFrame _ []) (checkFrame _ []) [.check 0 [] [2, 0]] [.check 0 [] [1, 0]]
      (checkPart holds) (fun frame _ => frame) (fun _ _ => []) (asking []) := by
  intro follows
  have settled := (check_judged follows).settled
  rw [show meaning plain Caller.zeroAtR [] [firstHandle, .nat (origin : Fin length).val] = _ from
    Caller.zeroAt_meaning (I := plain) ⟨0⟩ origin, bind_assoc] at settled
  exact judgedBy_queryNode_none (I := plain) ⟨0⟩ origin rfl _ settled

/-- **A reader that takes a handle written in plain is refused where the handle is asked.** The line
says the handle of the first message in plain, the reader takes it, and no message is in the table:
the step does not end as one that hears a handle does (`handle_heard`), and the check of that
handle follows no part. -/
theorem trusting_handle_refused :
    (∃ path, ((payloadsHeard Said Plainly itself).hearing []
        (nodeHearing (trustingReader plain) handleNode)).advance path =
          some (.done (firstHandle, []))) ∧
      ∀ holds : (Entry plain Plainly Answering) × Entry plain Plainly Answering → Prop,
        ¬ FollowsAt (calleeSite (payloadsHeard Said Plainly itself) (trustingReader plain))
          (checkFrame _ []) (checkFrame _ []) [.check 0 [] [2, 0]] [.check 0 [] [1, 0]]
          (checkPart holds) (fun frame _ => frame) (fun _ _ => []) (asking []) := by
  refine ⟨⟨[.heard (.plain firstHandle)], ?_⟩, unheard_refused _⟩
  unfold nodeHearing
  rw [hearingAtBy_hears (trustingReader plain) handleNode _ rfl]
  have found : trustingReader plain (handleNode (I := plain)).reply (.plain firstHandle) =
      some (show Handle _ _ _ from ⟨0⟩) :=
    decode_encode plain.carrier handleType (show Handle _ _ _ from ⟨0⟩)
  simp only [Keeping.hearing, Hearing.keeping, payloadsHeard, Hearing.advance, Heard.named, found]
  rfl

/-- **A reader that reads a natural from an oracle message is refused where the natural is heard**:
the message is in the table after the step, which does not end as one that hears a plain value
does (`plain_heard`). -/
theorem counting_table_refused :
    ∃ path table, ((payloadsHeard Said Plainly itself).hearing []
        (nodeHearing (countingReader plain) Valued.valueNode)).advance path =
          some (.done (.nat 0, table)) ∧ table ≠ [] := by
  refine ⟨[.heard (.oracle layerLabel ((), constant 0))], holding 0, ?_, by simp⟩
  unfold nodeHearing
  rw [hearingAtBy_hears (countingReader plain) Valued.valueNode _ rfl]
  rfl

/-- The callee's decision at a table of one message: the packet of its run is one at every
message, and the decision accepts where the message is zero. -/
theorem callee_judged (value : Nat) :
    ∃ accepts : Prop, (accepts ↔ value = 0) ∧
      Judges (judgedBy plain ((payloadsHeard Said Plainly itself).answers (holding value))
        (linkedDecision plain probeLinked [] firstHandle (.tuple [.nat (origin : Fin length).val])))
        accepts (.tuple []) := by
  obtain ⟨path, along⟩ := coin_reached (Plain := Said) (Salt := Plainly) itself values
    (holding value) origin
  have ended : ∃ path, ((Caller.probePart (Salt := Plainly) values itself).hearing
      (firstHandle, holding value)).advance path = some (.done
        ((.nat (origin : Fin length).val, holding value), (), (.tuple [], holding value))) :=
    reach_bind ⟨path, along⟩ ⟨[], rfl⟩
  obtain ⟨path, along⟩ := ended
  obtain ⟨packet, -, rfl, judged⟩ := (Caller.probe_root (Salt := Plainly) values itself 0
    (constant value) (holding value) (holds_constant value)).endAt path along
  refine ⟨_, ?_, judged⟩
  exact (Caller.probePart_accepts values itself _ _).trans
    (Caller.zero_iff itself origin (holds_constant value))

/-- **The callee's decision is not settled at a handle that is not held**: after one message it
accepts and after another it rejects. This is what the rule of a linked call asks
(`Exported.SettledAt`). -/
theorem callee_unsettled :
    ¬ Settled (judgedBy plain ((payloadsHeard Said Plainly itself).answers [])
      (linkedDecision plain probeLinked [] firstHandle
        (.tuple [.nat (origin : Fin length).val]))) := by
  intro settled
  have grows : ∀ value, ((payloadsHeard Said Plainly itself).answers []).Grows
      ((payloadsHeard Said Plainly itself).answers (holding value)) := fun value =>
    (payloadsHeard Said Plainly itself).grows []
      (.oracle layerLabel ((), constant value))
  obtain ⟨zero, zeroIff, zeroJudged⟩ := callee_judged 0
  obtain ⟨one, oneIff, oneJudged⟩ := callee_judged 1
  have accepted := zeroJudged.1 (zeroIff.mpr rfl)
  rw [judgedBy_mono (grows 0) settled, ← judgedBy_mono (grows 1) settled] at accepted
  exact absurd (oneIff.mp ((oneJudged.iff _).mp accepted).1) (by decide)

/-! ## A frame that keeps what was not heard -/

/-- The claims of the loop, from no message. -/
abbrev fromNone (claim : Val plain.carrier) : Entry plain Plainly Answering := (claim, [])

/-- **A frame that keeps another message than the one heard is refused**, at the node that
hears. -/
theorem other_message_refused (claim : Val plain.carrier) :
    ¬ FollowsAt (siteAt (Salt := Plainly) values itself callerLinked []) start
      { start.with with kept := fun _ => holding 0 }
      [.hearHandle layer.key ⟨[], []⟩] [.hearHandle layer.key ⟨[], []⟩]
      (valuePart fun claim => (payloadsHeard Said Plainly itself).hearing claim.2
        (nodeHearing values handleNode))
      (fun claim heard => (claim, heard)) (fun _ heard => [heard.1]) (fromNone claim) := by
  intro follows
  obtain ⟨path, along⟩ := handle_reached (Plain := Said) (Salt := Plainly) itself values
    values_reads [] () (constant 1)
  have same := kept_one (FollowsAt.hearHandle (siteAt (Salt := Plainly) values itself
    callerLinked []) start layer.key ⟨[], []⟩ handleNode (handle_at _ _ _) (fromNone claim))
    follows rfl along
  exact absurd (holding_injective (first := 1) (second := 0) same) (by decide)

/-- A state of the loop that keeps a table whatever was heard. -/
abbrev stuck (table : Handles OracleLabel (Salted Plainly Answering)) :
    Frame plain (Handles OracleLabel (Salted Plainly Answering))
      (Handles OracleLabel (Salted Plainly Answering)) :=
  ⟨fun _ => [], fun _ => [], fun _ => table⟩

/-- **A loop whose state starts at messages that were not heard is refused**: at no round. -/
theorem start_refused (claim : Val plain.carrier) :
    ¬ FollowsAt (siteAt (Salt := Plainly) values itself layeredLinked [0]) start
      (start.looped (stuck (holding 0)))
      (Layered.layeredView.body.steps.take 1) (Layered.layeredDecision.body.steps.take 1)
      (Layered.layersPart itself values 0) (Layered.layersNext 0)
      (fun claim transcript => [(Layered.layersNext 0 claim transcript).2]) (fromNone claim) := by
  intro follows
  have same := kept_one (Layered.layers_follow (Salt := Plainly) itself values 0
    (fromNone claim)) follows rfl (path := []) (transcript := ()) rfl
  exact absurd (show (0 : Nat) = 1 from congrArg List.length same) (by decide)

/-- **A loop whose state forgets the message of a round is refused**: at one round. -/
theorem round_refused (claim : Val plain.carrier) :
    ¬ FollowsAt (siteAt (Salt := Plainly) values itself layeredLinked [1]) start
      (start.looped (stuck []))
      (Layered.layeredView.body.steps.take 1) (Layered.layeredDecision.body.steps.take 1)
      (Layered.layersPart itself values 1) (Layered.layersNext 1)
      (fun claim transcript => [(Layered.layersNext 1 claim transcript).2]) (fromNone claim) := by
  intro follows
  obtain ⟨transcript, ⟨path, along⟩, ended, -⟩ := rounds_reached (Plain := Said)
    (Salt := Plainly) itself values values_reads (fromNone claim) (rounds 1 1) 0 []
  have same := kept_one (Layered.layers_follow (Salt := Plainly) itself values 1
    (fromNone claim)) follows rfl (path := path) (transcript := transcript) along
  have kept : (Layered.layersNext 1 (fromNone claim) transcript).1.2 =
      [] ++ Layered.tableOf (rounds 1 1) := congrArg Prod.snd ended
  exact absurd (show (1 : Nat) = 0 from congrArg List.length (kept.symm.trans same)) (by decide)

/-- The part of the description at no round, heard from no message whatever its claim says was
heard. -/
abbrev fromNothing : Part plain Messages
    (Entry plain Plainly Answering)
    (Rounds (Entry plain Plainly Answering × Entry plain Plainly Answering) 0 ×
      Entry plain Plainly Answering × Unit × Entry plain Plainly Answering)
    ((Layered.AfterLoop plain Plainly Answering × Entry plain Plainly Answering) ×
      Entry plain Plainly Answering) where
  hearing claim := (Layered.layeredPart itself values 0).hearing (fromNone claim.1)
  accepts claim := (Layered.layeredPart itself values 0).accepts (fromNone claim.1)

/-- **A root whose first frame keeps other messages than its claim says is refused**: the steps
follow the part from no message, and the export's interaction from a claim with a message is not
in step with it. -/
theorem root_start_refused (claim : Val plain.carrier) :
    FollowsAt (siteAt (Salt := Plainly) values itself layeredLinked [0])
        { start with kept := fun _ => [] } (start.looped Layered.heardState).with.with
        Layered.layeredView.body.steps Layered.layeredDecision.body.steps fromNothing
        (fun claim => Layered.layeredNext 0 (fromNone claim.1))
        (fun claim => Layered.layeredFields 0 (fromNone claim.1)) (claim, holding 0) ∧
      ¬ Hearing.InStep (fun packet transcript => packet.2 =
          (Layered.layeredNext 0 (fromNone claim) transcript).2.2)
        ((layeredExport.detailedAt plain values (payloadsHeard Said Plainly itself)
          [0]).hearing (claim, holding 0))
        (fromNothing.hearing (claim, holding 0)) := by
  refine ⟨Layered.layered_follows (Salt := Plainly) itself values values_hears 0
    (fromNone claim), fun inStep => ?_⟩
  obtain ⟨path, along⟩ := coin_drawn_along (Plain := Said) (Salt := Plainly) itself
    values origin
  have reached : ∀ table, ((Layered.layeredPart (Plain := Said) (Salt := Plainly) itself
      values 0).hearing (claim, table)).advance path = some (.done ((),
        ((.nat (origin : Fin length).val, table), (), (.tuple [], table)))) := by
    intro table
    have last : ((Layered.lastPart (Plain := Said) (Salt := Plainly) itself
        values).hearing (Layered.layersNext 0 (claim, table) ())).advance path =
          some (.done ((.nat (origin : Fin length).val, table), (), (.tuple [], table))) :=
      (Hearing.advance_bind_of_advance ((payloadsHeard Said Plainly itself).hearing table
        (nodeHearing values positionNode)) _ (along table)).trans rfl
    refine (Hearing.advance_map _ _ _).trans ?_
    rw [last]
    rfl
  obtain ⟨packet, found, same, -⟩ := (Layered.layered_root (Salt := Plainly) itself values
    values_hears 0 (claim, holding 0)).endAt path (reached (holding 0))
  obtain ⟨other, found', kept⟩ := inStep.endAt path (reached [])
  rw [found] at found'
  cases found'
  rw [same] at kept
  exact absurd (show (1 : Nat) = 0 from congrArg List.length kept) (by decide)

/-! ## Answers that change -/

/-- **What keeps the last message alone is no keeping**: the answer at a name would change when
the next message is heard. -/
theorem last_message_refused :
    ¬ ∃ keeping : Keeping plain Line
        Messages
        (Handles OracleLabel (Salted Plainly Answering)),
      (∀ table, keeping.answers table = tableAnswers itself table) ∧
        ∀ table message, keeping.after table message = Heard.handles [message] := by
  rintro ⟨keeping, answers, after⟩
  have grows := keeping.grows (holding 0) (.oracle layerLabel ((), constant 1))
    ⟨layerLabel, 0, positionAt origin⟩ (show AnswerOf plain layerLabel from (0 : Nat))
  rw [answers, answers, after] at grows
  have before := (holds_constant 0).answers (Plain := Said) itself (positionAt origin)
  have later := (holds_constant 1).answers (Plain := Said) itself (positionAt origin)
  have changed := (grows before).symm.trans later
  exact absurd (show (0 : Nat) = 1 from Option.some.inj changed) (by decide)

end

end DemonstrandumTests.Source.Follows.Controls
