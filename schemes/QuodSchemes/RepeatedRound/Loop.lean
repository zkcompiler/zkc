module

public import QuodSchemes.RepeatedRound.Protocol
public import Demonstrandum.Source.LoopCalls
public import Demonstrandum.Theory.Compose.InStep

/-!
# A round repeated: the loop through its blocks

The protocol's description is three blocks: the loop of rounds, the told check of the last claim
and the shared computation of the output (`loopBlock`, `lastCheck`, `sharedBlock`). Its
interaction is the sequence of its blocks from the frame of its claim (`whole_agree_blocks`, by
the laws of a description and of two blocks in turn), and the loop, at a frame whose decision
holds the claim first, as every frame of a claim does, is the rounds of the round, each the round
carried in its round's frame (`loop_agreeAt_rounds`, by the law of a loop of calls): the round's
hearing is the linked one whatever its claim, its acceptance the linked decision's, and its output
function is fixed by acceptance. So the protocol agrees with the sequence in which the loop is the
rounds of the round (`whole_agree_framed`).

The records come from the round's, the round not unfolded:

- **the export** (`repeatedEvidence`): from the claim that is true to acceptance, the rounds'
  export (`Demonstrandum.Source.Export.callRounds`) at the relation that the value carried is true
  at every round, between entering the frame of the claim and the told check of the last claim,
  whose acceptance settles that the last value carried is true. Its error is the error of that
  sequence at the frame of the claim (`repeatedEvidence_error`), and at every position it is at
  most the round's, one in the size, since a round starts by hearing (`repeatedEvidence_error_le`);
- **the record of completeness** (`repeatedComplete`): at a true claim and a value below the size,
  with no error, the rounds' record (`Demonstrandum.Source.Complete.callRounds`) from the round's,
  whose last value carried is true and so passes the told check. Its prover and what it carries
  are those of that sequence (`repeatedComplete_speak_carry`), and every value that its prover says
  is a natural below the size, a round's value (`repeatedComplete_says`).

The hearing of the protocol is in step with that sequence, so it has the shape of the rounds: at
most as many blocks as rounds (`repeated_blocks`), each round hearing a value before it draws.
-/

namespace QuodSchemes.RepeatedRound.Loop

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp
open QuodSchemes.RepeatedRound.Protocol

@[expose] public section

/-! ## The blocks -/

/-- The body of the loop of rounds: the round called at no claim of the hearer, and decided at the
value that the loop carries. -/
abbrev repeatedBody : Block :=
  Block.callBody 0 [.parameter 1] [0, 1] (roundTranscript 1) 0 [.parameter 1] [0, 1] []
    [false, false] .bool (roundTranscript 1) []

/-- The loop of rounds, carrying the claim. -/
abbrev loopBlock : Block := Block.loop (.parameter 0) [(.bool, 0)] [] repeatedBody [0]

/-- The told check of the last claim, the second value that the decision holds after the loop. -/
def lastCheck : Block := ⟨[], [.check 0 [] [1]]⟩

/-- The shared computation of the output, the empty tuple. -/
def sharedBlock : Block := ⟨[], [.shared (.compute unit (.tuple []))]⟩

/-- The protocol's hearer is its blocks' steps of the hearer. -/
theorem repeated_hearer :
    repeated.hearer = .ok (loopBlock.append (lastCheck.append sharedBlock)).hears :=
  rfl

/-- The view of no role of the protocol is its blocks' steps of the decision, its output the first
value. -/
theorem repeated_view : (repeated.view []).map View.body =
    .ok (.mk (loopBlock.append (lastCheck.append sharedBlock)).decides [0]) :=
  rfl

variable {I : Interpretation vocabulary} (answers : QueryImpl (Asks I) Id)

/-- The place of the protocol's hearer, at the count of rounds and the top value. -/
abbrev place (count top : Nat) : Place I (Val I.carrier) :=
  linkedPlace I (decode I.carrier) repeatedLinked [count, top]

/-- The bench of the protocol's decision, at the count of rounds and the top value. -/
abbrev bench (count top : Nat) : Bench I := linkedBench I repeatedLinked [count, top]

/-- The hearer's naturals are the count of rounds and the top value. -/
theorem place_naturals (count top : Nat) : (place (I := I) count top).naturals = [count, top] :=
  rfl

/-- The decision's naturals are the count of rounds and the top value. -/
theorem bench_naturals (count top : Nat) : (bench (I := I) count top).naturals = [count, top] :=
  rfl

/-- The interaction of a block of the protocol. -/
abbrev blockOf (count top : Nat) (block : Block) :=
  Block.interaction I (place count top) (bench count top) answers [] block

/-- The frame after a block of the protocol. -/
abbrev afterOf (count top : Nat) (block : Block) :=
  Block.after I (bench (I := I) count top) answers [] block

/-- The end of the protocol: the first value that the decision holds. -/
abbrev leave := Block.leave (Message := Val I.carrier) I 0

/-- What follows the loop: the told check of the last claim, the shared computation and the end. -/
abbrev rest (count top : Nat) :=
  (blockOf answers count top lastCheck).seq (afterOf answers count top lastCheck)
    ((blockOf answers count top sharedBlock).seq (afterOf answers count top sharedBlock)
      (leave (I := I)))

/-- The protocol's blocks in sequence, from the frame of its claim. -/
def blocks (count top : Nat) :=
  (Block.enter (Message := Val I.carrier) I).seq (fun claim _ => Frame.ofClaim claim)
    ((blockOf answers count top loopBlock).seq (afterOf answers count top loopBlock)
      (rest answers count top))

/-- The rounds of the round, each carried in its round's frame, its output carried. -/
abbrev rounds (count top : Nat) :=
  Block.callRounds (roundInteraction answers top) (roundOutput answers top) count .bool

/-- The frame after the rounds of the round. -/
def roundsAfter (count top : Nat) (frame : Frame I.carrier)
    (heard : Rounds (Val I.carrier × Unit) count) : Frame I.carrier :=
  Block.afterRounds I count frame (Block.callEntries count heard)
    (Interaction.iterateOutput
      (fun round => Block.roundOutputOf I [] [0] round (Block.callAfter (roundOutput answers top)))
      count 0 (frame, (valuesAt frame.decision [0]).getD []) heard)

/-- The protocol's sequence with the loop the rounds of the round. -/
def framed (count top : Nat) :=
  (Block.enter (Message := Val I.carrier) I).seq (fun claim _ => Frame.ofClaim claim)
    ((rounds answers count top).seq (roundsAfter answers count top) (rest answers count top))

/-! ## The protocol is the rounds of the round -/

/-- **The protocol is the sequence of its blocks**: the law of a description, and the head block
split off twice. -/
theorem whole_agree_blocks (count top : Nat) :
    (repeatedExport.interaction I (decode I.carrier) answers [count, top]).Agree
      (blocks answers count top) := by
  refine (Exported.interaction_agree (decode I.carrier) answers repeatedExport [count, top]
    (hears := (loopBlock.append (lastCheck.append sharedBlock)).hears)
    (decides := (loopBlock.append (lastCheck.append sharedBlock)).decides) (output := 0)
    (results := []) repeated_hearer repeated_view).trans (Interaction.Agree.seq_after _ ?_)
  have split := fun (head tail : Block) (aligned : Local.reads head.decides = head.hears.length) =>
    Block.append_seq_agree (place (I := I) count top) (bench count top) answers [] head tail
      aligned (leave (I := I)) fun _ _ _ => rfl
  exact (split loopBlock (lastCheck.append sharedBlock) rfl).trans
    (Interaction.Agree.seq_after _ (split lastCheck sharedBlock rfl))

/-- **The loop is the rounds of the round**, at a frame whose decision holds a value first: the law
of a loop of calls at the protocol's place and bench. -/
theorem loop_agreeAt_rounds (count top : Nat) {frame : Frame I.carrier} {value : Val I.carrier}
    (claimed : frame.decision[0]? = some value) :
    (blockOf answers count top loopBlock).AgreeAt frame (rounds answers count top) :=
  Block.loop_agreeAt_callRounds (place count top) (bench count top) answers []
    (sizes := [top]) (sizesDecided := [top])
    (by simp [place_naturals, sized_eq, Size.wellScoped_parameter, Size.eval_parameter])
    (by simp [bench_naturals, sized_eq, Size.wellScoped_parameter, Size.eval_parameter])
    (linkedHearings_getElem? (decode I.carrier) [] _ 0 (child := roundLinked) (lead := []) rfl rfl)
    (fun _ => by simp [place_naturals, sized_eq, Size.wellScoped_parameter, Size.eval_parameter])
    (linkedDecisions_getElem? [] _ 0 (child := roundLinked) (lead := []) rfl rfl)
    (fun _ => by simp [bench_naturals, sized_eq, Size.wellScoped_parameter, Size.eval_parameter])
    (fun claim => (roundInteraction_hearing answers top claim).trans
      (round_hearing top _ none).symm)
    (fun _ _ _ => Iff.rfl) (Exported.output_fixes (decode I.carrier) answers roundExport [top])
    claimed

/-- The loop and what follows it are the rounds of the round and what follows them, at a frame
whose decision holds a value first. -/
theorem fromLoop_agreeAt (count top : Nat) {frame : Frame I.carrier} {value : Val I.carrier}
    (claimed : frame.decision[0]? = some value) :
    ((blockOf answers count top loopBlock).seq (afterOf answers count top loopBlock)
        (rest answers count top)).AgreeAt
      frame ((rounds answers count top).seq (roundsAfter answers count top)
        (rest answers count top)) :=
  Interaction.AgreeAt.seq (loop_agreeAt_rounds answers count top claimed)
    (Block.after_fixes (place count top) (bench count top) answers [] loopBlock).selects
    (Interaction.inFrame_fixes (fun _ _ _ accepted =>
      (Interaction.iterate_accepts _ _ count 0 _ _ _ accepted).symm) _ _).selects
    (fun _ _ _ _ _ => .refl _ _) fun _ _ _ _ _ _ => rfl

/-- The protocol's blocks are the sequence with the rounds of the round, at every claim: the frame
of a claim holds the claim first. -/
theorem blocks_agree_framed (count top : Nat) :
    (blocks answers count top).Agree (framed answers count top) :=
  Interaction.agree_of_agreeAt fun claim => Interaction.AgreeAt.seq (.refl _ claim)
    Block.enter_fixes.selects Block.enter_fixes.selects
    (fun _ _ _ _ _ => fromLoop_agreeAt answers count top (value := claim) rfl)
    fun _ _ _ _ _ refuses => absurd rfl (refuses (Frame.ofClaim claim))

/-- **The protocol is the sequence with the rounds of the round.** -/
theorem whole_agree_framed (count top : Nat) :
    (repeatedExport.interaction I (decode I.carrier) answers [count, top]).Agree
      (framed answers count top) :=
  (whole_agree_blocks answers count top).trans (blocks_agree_framed answers count top)

/-! ## The told check of the last claim -/

/-- Where the told check of the last claim gives values, the second value is true and the values
are unchanged. -/
theorem last_decides_some (count top : Nat) {values : List (Val I.carrier)}
    {result : Nat × List (Val I.carrier)}
    (decided : answeredBy I answers (Local.decidesAll (bench count top) lastCheck.decides []
      (.tuple []) 0 values) = some result) :
    values[1]? = some (.bool true) ∧ result = (0, values) := by
  rcases values with _ | ⟨first, _ | ⟨value, rest⟩⟩
  iterate 2 exact absurd (decided.symm.trans rfl) (Option.some_ne_none result)
  have checked : answeredBy I answers (Local.decidesAll (bench count top) lastCheck.decides []
      (.tuple []) 0 (first :: value :: rest)) =
      (match value with
        | .bool true => some (0, first :: value :: rest)
        | _ => none) := by
    cases value with
    | bool held => cases held <;> rfl
    | _ => rfl
  rw [checked] at decided
  cases value with
  | bool held =>
    cases held
    · cases decided
    · exact ⟨rfl, (Option.some.inj decided).symm⟩
  | _ => cases decided

/-- The told check of the last claim passes, with the values unchanged, where the second value is
true. -/
theorem last_decides_true (count top : Nat) {values : List (Val I.carrier)}
    (holds : values[1]? = some (.bool true)) :
    answeredBy I answers (Local.decidesAll (bench count top) lastCheck.decides [] (.tuple []) 0
      values) = some (0, values) := by
  rcases values with _ | ⟨first, _ | ⟨value, rest⟩⟩ <;>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem?_nil, reduceCtorEq,
      Option.some.injEq] at holds
  subst holds
  rfl

/-- A block of the protocol that hears nothing ends only with no entry. -/
theorem nothing_reached (count top : Nat) {block : Block} (none : block.hears = [])
    {frame : Frame I.carrier} {path : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)}
    {entries : List (Val I.carrier)}
    (reached : ((blockOf answers count top block).hearing frame).advance path =
      some (.done entries)) :
    entries = [] := by
  have length := Block.entries_length (place count top) (bench count top) answers [] block frame
    reached
  rw [none] at length
  exact List.eq_nil_of_length_eq_zero length

/-! ## The export -/

section Soundness

variable [∀ type, SampleableType (CoinOf I type)] (same : SameBytes I)

/-- What the rounds ask of the frame that they start from: the relation of the first round, that
the value carried is true. -/
def roundsHold (frame : Frame I.carrier) (known : Unit × Unit × Unit × Unit) : Prop :=
  True ∧ Block.callHolds (fun _ => holdsTrue) 0 (frame, (valuesAt frame.decision [0]).getD [])
    known.2

/-- Entering the frame of the claim: where the rounds' relation holds of the frame of a claim, the
claim is true. -/
noncomputable def enterExport :
    Export (Block.enter (Message := Val I.carrier) I) holdsTrue roundsHold :=
  Export.ofAccepts (fun _ _ known => known.2.2.2) fun claim _ _ frame _ _ entered related => by
    have same : frame = Frame.ofClaim claim := entered
    subst same
    exact related.2.2.2

/-- The export of the rounds of the round, from the round's at every round, at the relation that
the value carried is true. -/
noncomputable def roundsExport (count top : Nat) :=
  Export.callRounds (roundOutput answers top) (fun _ => holdsTrue) count .bool
    fun _ => roundEvidence answers same top

/-- The told check of the last claim: where it accepts, the last value carried is true. -/
noncomputable def lastExport (count top : Nat) :
    Export (blockOf answers count top lastCheck)
      (fun after (known : Unit × Unit × Unit × Unit) =>
        holdsTrue (Frame.decidedAt 1 after) known.2.2.2)
      (fun _ (_ : Unit) => True) :=
  Export.ofAccepts (fun _ _ _ => ((), (), (), ())) fun frame _ entries _ _ reached accepted _ => by
    obtain rfl := nothing_reached answers count top rfl reached
    obtain ⟨-, decided⟩ := accepted
    obtain ⟨result, answered, -⟩ := Option.map_eq_some_iff.mp decided
    obtain ⟨holds, -⟩ := last_decides_some answers count top answered
    simp only [holdsTrue, Frame.decidedAt, holds, Option.getD_some]

/-- A part of the protocol that owes nothing. -/
noncomputable def freeExport {Claim Transcript Output : Type}
    (interaction : Interaction (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) Claim
      Transcript Output) :
    Export interaction (fun _ (_ : Unit) => True) (fun _ (_ : Unit) => True) :=
  Export.ofAccepts (fun _ _ known => known) fun _ _ _ _ _ _ _ _ => trivial

/-- **The export of the protocol's sequence with the loop the rounds of the round**, from the
round's export at every round and the protocol's own steps. -/
noncomputable def framedExport (count top : Nat) :
    Export (framed answers count top) holdsTrue (fun _ (_ : Unit) => True) :=
  Export.seq (fun claim _ => Frame.ofClaim claim) enterExport
    (Export.seq (roundsAfter answers count top) (roundsExport answers same count top)
      (Export.seq (afterOf answers count top lastCheck) (lastExport answers count top)
        (Export.seq (afterOf answers count top sharedBlock) (freeExport _) (freeExport _))))

/-- **The export of the protocol**, from the round's at every round: where the protocol accepts,
its claim is true. -/
noncomputable def repeatedEvidence (count top : Nat) :
    Export (repeatedExport.interaction I (decode I.carrier) answers [count, top]) holdsTrue
      (fun _ (_ : Unit) => True) :=
  (framedExport answers same count top).ofInside (whole_agree_framed answers count top).1

/-- **The error of the protocol** is the error of its sequence with the loop the rounds of the
round (`framedExport`): the error of the exports in sequence of entering the frame of the claim,
of the rounds, of the told check and of the end, of which only the rounds' is not none. -/
theorem repeatedEvidence_error (count top : Nat) :
    (repeatedEvidence answers same count top).error = (framedExport answers same count top).error :=
  rfl

/-- **The error of the protocol is at most the round's**, one in the size: a round starts by
hearing, so a position is charged the error of its own round alone. -/
theorem repeatedEvidence_error_le (count top : Nat) (claim : Val I.carrier)
    (path : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)) :
    (repeatedEvidence answers same count top).error claim path ≤
      1 / (challengeSize top : ENNReal) := by
  rw [repeatedEvidence_error]
  refine le_trans (Export.seq_error_le enterExport _ (fun _ _ => le_refl 0)
    (Export.seq_error_le (roundsExport answers same count top) _
      (Export.callRounds_error_le (roundOutput answers top) (fun _ => holdsTrue) count .bool _
        (largest := 1 / (challengeSize top : ENNReal)) (fun _ _ _ => le_rfl)
        fun claim => by rw [roundInteraction_hearing]; rfl)
      (Export.seq_error_le (lastExport answers count top) _ (fun _ _ => le_refl 0)
        (Export.seq_error_le (freeExport _) (freeExport _) (fun _ _ => le_refl 0)
          fun _ _ => le_refl 0))) claim path) (le_of_eq ?_)
  simp only [zero_add, add_zero]

end Soundness

/-! ## The record of completeness -/

section Completeness

variable [∀ type, SampleableType (CoinOf I type)]

/-- What the rounds' record asks of the frame that they start from: one value carried, true. -/
def roundsComplete (top : Nat) (frame : Frame I.carrier)
    (known : Unit × Unit × Unit × Fin (challengeSize top)) : Prop :=
  True ∧ Block.callCompletes (fun _ => holdsWith top) 0
    (frame, (valuesAt frame.decision [0]).getD []) known.2

/-- Entering the frame of a true claim, which carries the claim. -/
noncomputable def enterComplete (top : Nat) :
    Complete (Block.enter (Message := Val I.carrier) I) (fun claim _ => Frame.ofClaim claim)
      (holdsWith top) (roundsComplete top) 0 :=
  Complete.ofDone (fun _ => ()) (fun _ => rfl) (fun _ known => ((), (), (), known))
    fun claim _ related => ⟨rfl, trivial, ⟨claim, rfl⟩, trivial, related⟩

/-- The record of the rounds of the round, from the round's at every round. -/
noncomputable def roundsRecord (count top : Nat) :=
  Complete.callRounds (childOutput := roundOutput answers top) (fun _ => holdsWith top) count .bool
    fun _ _ => roundComplete answers top

/-- The told check of the last claim passes where the last value carried is true, and keeps the
frame. -/
noncomputable def lastComplete (count top : Nat) :
    Complete (blockOf answers count top lastCheck) (afterOf answers count top lastCheck)
      (fun after (known : Unit × Unit × Unit × Fin (challengeSize top)) => ∃ value,
        after.decision[1]? = some value ∧ holdsWith top value known.2.2.2)
      (fun _ (_ : Unit) => True) 0 :=
  Complete.ofDone (fun _ => []) (fun _ => rfl) (fun _ _ => ())
    fun frame _ ⟨value, found, related⟩ => by
      have held : value = .bool true := related
      rw [held] at found
      simp [Block.interaction, Block.after, last_decides_true answers count top found]

/-- The shared computation, which puts the output in front of the decision's values. -/
noncomputable def sharedComplete (count top : Nat) :
    Complete (blockOf answers count top sharedBlock) (afterOf answers count top sharedBlock)
      (fun _ (_ : Unit) => True)
      (fun frame (_ : Unit) => ∃ output, frame.decision[0]? = some output) 0 :=
  Complete.ofDone (fun _ => []) (fun _ => rfl) (fun _ known => known) fun frame _ _ => by
    have shared : answeredBy I answers (Local.decidesAll (bench count top) sharedBlock.decides
        [] (.tuple []) 0 frame.decision) = some (0, .tuple [] :: frame.decision) := rfl
    simp [Block.interaction, Block.after, shared]

/-- Leaving with the decision's first value. -/
noncomputable def leaveComplete :
    Complete (leave (I := I)) (fun frame _ => Frame.decidedAt 0 frame)
      (fun frame (_ : Unit) => ∃ output, frame.decision[0]? = some output)
      (fun _ (_ : Unit) => True) 0 :=
  Complete.ofDone (fun _ => ()) (fun _ => rfl) (fun _ known => known)
    fun frame _ ⟨output, found⟩ => by
      simp only [Frame.decidedAt, found, Option.getD_some]
      exact ⟨found, trivial⟩

/-- **The record of completeness of the protocol's sequence with the loop the rounds of the
round**, from the round's at every round and the protocol's own steps, with no error. -/
noncomputable def framedComplete (count top : Nat) :=
  (Complete.seq (enterComplete top)
    (Complete.seq (roundsRecord answers count top)
      (Complete.seq (lastComplete answers count top)
        (Complete.seq (sharedComplete answers count top) leaveComplete)))).mono
    (le_of_eq (show (0 : ENNReal) + (count * (0 + 0) + (0 + (0 + 0))) = 0 by simp))

/-- **The record of completeness of the protocol**, from the round's at every round, with no
error: at a true claim and a value below the size, the honest run passes, its output read by the
protocol's own output function. -/
noncomputable def repeatedComplete (count top : Nat) :
    Complete (repeatedExport.interaction I (decode I.carrier) answers [count, top])
      (repeatedExport.output answers [count, top]) (holdsWith top) (fun _ (_ : Unit) => True) 0 :=
  (framedComplete answers count top).ofInsideSelects (whole_agree_framed answers count top).2
    (Exported.output_fixes (decode I.carrier) answers repeatedExport [count, top]).selects

/-- **What the protocol's prover says and carries** is what the record of its sequence does. -/
theorem repeatedComplete_speak_carry (count top : Nat) :
    (repeatedComplete answers count top).speak = (framedComplete answers count top).speak ∧
      (repeatedComplete answers count top).carry = (framedComplete answers count top).carry :=
  ⟨rfl, rfl⟩

/-- **Every value that the protocol's prover says is a natural below the size**: a round's
value. -/
theorem repeatedComplete_says (count top : Nat) (claim : Val I.carrier)
    (known : Fin (challengeSize top))
    (path : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)) (message : Val I.carrier)
    (said : (repeatedComplete answers count top).speak claim known path = some message) :
    ∃ value : Fin (challengeSize top), message = .nat value.val := by
  have silent : ∀ {Claim Transcript Output Known OutputKnown : Type}
      {interaction : Interaction (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) Claim
        Transcript Output}
      {read : Claim → Transcript → Output} {relationIn : Claim → Known → Prop}
      {relationOut : Output → OutputKnown → Prop}
      (record : Complete interaction read relationIn relationOut 0),
      record.speak = (fun _ _ _ => none) → ∀ claim known path message,
        record.speak claim known path = some message →
          ∃ value : Fin (challengeSize top), message = .nat value.val :=
    fun _ silent _ _ _ _ spoken => by rw [silent] at spoken; cases spoken
  simp only [repeatedComplete, framedComplete, Complete.ofInsideSelects, Complete.ofInside,
    Complete.mono] at said
  refine Complete.speak_seq (silent _ rfl) ?_ claim known path message said
  refine Complete.speak_seq (Complete.callRounds_says (fun _ => holdsWith top) count .bool
    (fun _ _ => roundComplete answers top) (fun _ _ _ value path message spoken => ?_)) ?_
  · cases path with
    | nil => exact ⟨value, (Option.some.inj spoken).symm⟩
    | cons _ _ => cases spoken
  refine Complete.speak_seq (silent _ rfl) ?_
  exact Complete.speak_seq (silent _ rfl) (silent _ rfl)

end Completeness

/-! ## The shape of the hearing -/

/-- A block of the protocol that hears nothing is done at once. -/
theorem nothing_heard (count top : Nat) {block : Block} (none : block.hears = [])
    (frame : Frame I.carrier) :
    (blockOf answers count top block).hearing frame = .done [] := by
  simp only [Block.interaction, none, Hears.hearings]
  rfl

/-- What follows the loop hears nothing. -/
theorem rest_hearing (count top : Nat) (frame : Frame I.carrier) :
    (rest answers count top).hearing frame = .done ([], [], ()) := by
  simp [Interaction.seq, nothing_heard answers count top (rfl : lastCheck.hears = []),
    nothing_heard answers count top (rfl : sharedBlock.hears = []), Block.leave, Hearing.map,
    Hearing.bind]

/-- **The protocol has at most as many blocks as rounds**: a round hears before it draws, and
draws in one block. -/
theorem repeated_blocks (count top : Nat) (claim : Val I.carrier) :
    ((repeatedExport.interaction I (decode I.carrier) answers [count, top]).hearing
      claim).blocksAtMost count := by
  refine ((whole_agree_framed answers count top).1 claim).blocksAtMost ?_
  have rounds : ∀ frame, ((rounds answers count top).hearing frame).blocksAtMost count := by
    intro frame
    have atMost := Interaction.iterate_blocksAtMost (blocks := 1)
      (body := fun round => Block.roundOf I [] [0] round
        (Block.callInFrame (roundInteraction answers top))
        (Block.callAfter (roundOutput answers top)))
      (output := fun round => Block.roundOutputOf I [] [0] round
        (Block.callAfter (roundOutput answers top)))
      (fun round start => Interaction.seq_blocksAtMost (former := 1) (latter := 0)
        (first := (Block.callInFrame (roundInteraction answers top)).inFrame (Frame.round [] round)
          fun start _ after => (start.1, after))
        (output := fun start transcript => (start.1, Block.callAfter (roundOutput answers top)
          (Frame.round [] round start) transcript))
        (second := Block.carry I [0])
        (fun start => by
          change ((roundInteraction answers top).hearing _).blocksAtMost 1
          rw [roundInteraction_hearing]
          exact roundHearing_blocks _ _)
        (fun _ => trivial) start)
      count 0 (frame, (valuesAt frame.decision [0]).getD [])
    rwa [Nat.mul_one] at atMost
  exact Hearing.blocksAtMost_mono _ (Interaction.seq_blocksAtMost (former := 0)
    (latter := count + 0) (first := Block.enter (Message := Val I.carrier) I)
    (output := fun claim _ => Frame.ofClaim claim) (fun _ => trivial)
    (Interaction.seq_blocksAtMost rounds fun frame => by rw [rest_hearing]; trivial) claim)
    (by omega)

end

end QuodSchemes.RepeatedRound.Loop
