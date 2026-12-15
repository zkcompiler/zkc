module

public import Demonstrandum.Source.LoopRounds
public import Demonstrandum.Theory.Compose.Decided

/-!
# The records of a loop of calls

A loop of calls calls a child in each round at the value that the loop carries, and carries the
child's output to the next round. Its rounds are the child carried in each round's frame
(`Block.callRounds`): the child in the frame of a call at the value that the decision holds
first (`Block.callInFrame`), its transcript and output put in front (`Block.callAfter`), in the
round's frame, followed by the choice of the value carried. **The law of a loop of calls**
(`Block.loop_agreeAt_callRounds`), from the law of a loop with another body
(`Block.loop_agreeAt_roundsOf`), gives them a loop of calls of a child whose hearing does not
turn on its claim, at a frame whose decision holds a value first: the body's hearing is the
child's in the frame of a call at any two frames of the same hearer's values
(`Block.callBody_inStep`), and the loop's entry of each round is the child's transcript. Their records come from the child's, the child not unfolded:

- **the export** (`Export.callRounds`): from an export of the child at each round, from the
  relation of the round to the relation of the next, an export of the rounds, from the relation
  of the first round at the value that the decision holds first to the relation after the last
  round at the value that the decision holds second after the loop, the last value carried. A
  round is the child's export in the frame of a call and in the round's frame (`Export.inFrame`
  twice) and then the choice of the value carried (`Export.ofAccepts`): `Export.callRound`. The
  rounds are their iteration (`Export.iterate`), carried in the frame of the loop, whose output,
  the frame before the loop beside the last value carried, is read back off the frame before and
  the frame after at the accepted ends (`Block.callOutput`, `Block.callOutput_reads`). The error
  is the iteration's of the rounds' errors, each the child's at the value carried and nothing for
  the choice (`Export.callRounds_error`); where no round starts at a coin, a position is charged
  the error of its own round alone, so it is at most a bound of the child's error
  (`Export.callRounds_error_le`);
- **the record of completeness** (`Complete.callRounds`): from a record of the child at each
  round that is run, at one error, the record of the rounds at the number of rounds times that error, at a
  frame whose decision holds a value first. A round's record asks, beside the child's relation,
  that one value is carried, since the frame after the loop holds what is carried and the
  record's output is any; its prover is the child's at each round at the value carried, and
  every value that it says is one that the child's prover says (`Complete.callRounds_says`).
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v} {Message : Type}

/-! ## The rounds of calls -/

section Calls

variable
  (child : Interaction Message (CoinTypeOf v) (CoinOf I) (Val I.carrier) (Val I.carrier)
    (Val I.carrier))
  (childOutput : Val I.carrier → Val I.carrier → Val I.carrier)

/-- **A child in the frame of a call**, at the value that the decision holds first: its
transcript and output put in front of the frame. -/
abbrev Block.callInFrame :
    Interaction Message (CoinTypeOf v) (CoinOf I) (Frame I.carrier) (Val I.carrier)
      (Frame I.carrier) :=
  child.inFrame (Frame.decidedAt 0) Frame.afterCall

/-- The frame after a call: the child's output read off the value that the decision holds first
and the transcript. -/
def Block.callAfter (frame : Frame I.carrier) (transcript : Val I.carrier) : Frame I.carrier :=
  frame.afterCall transcript (childOutput (Frame.decidedAt 0 frame) transcript)

/-- The entries of rounds of calls: each round's transcript alone. -/
def Block.callEntries (count : Nat) (heard : Rounds (Val I.carrier × Unit) count) :
    Rounds (List (Val I.carrier) × Unit) count :=
  Rounds.map (fun one => ([one.1], ())) count heard

/-- **The rounds of a loop of calls** that carries one value of a type: the child in the frame
of a call, in each round's frame, its output carried. -/
abbrev Block.callRounds (count : Nat) (type : Ty) :
    Interaction Message (CoinTypeOf v) (CoinOf I) (Frame I.carrier)
      (Rounds (Val I.carrier × Unit) count) (Frame I.carrier) :=
  Block.roundsOf I count [] [0] [(type, 0)] (fun _ => Block.callInFrame child)
    (fun _ => Block.callAfter childOutput) (Block.callEntries count)

/-- The rounds of calls, at their start, as an iteration of rounds. -/
abbrev Block.callIterate (count : Nat) :
    Interaction Message (CoinTypeOf v) (CoinOf I) (Frame I.carrier × List (Val I.carrier))
      (Rounds (Val I.carrier × Unit) count) (Frame I.carrier × List (Val I.carrier)) :=
  Interaction.iterate (fun round => Block.roundOf I [] [0] round (Block.callInFrame child)
    (Block.callAfter childOutput))
    (fun round => Block.roundOutputOf I [] [0] round (Block.callAfter childOutput)) count 0

/-- The value that the frame of a round holds first is the value carried, where one is. -/
theorem Frame.decidedAt_round (round : Nat) (frame : Frame I.carrier) (value : Val I.carrier) :
    Frame.decidedAt 0 (Frame.round [] round (frame, [value])) = value :=
  rfl

/-- The frame of a round from a frame and the values that its decision holds first holds first
the value that the frame's decision holds first. -/
theorem Frame.decidedAt_round_initial (round : Nat) (frame : Frame I.carrier) :
    Frame.decidedAt 0 (Frame.round [] round (frame, (valuesAt frame.decision [0]).getD [])) =
      Frame.decidedAt 0 frame := by
  rcases frame with ⟨hearer, _ | ⟨first, rest⟩⟩ <;> rfl

/-- The output of rounds of calls: the frame before the loop, beside the values carried before
them or, after a round, the one output of the last round. -/
theorem Block.callOutput (rounds first : Nat) (start : Frame I.carrier × List (Val I.carrier))
    (heard : Rounds (Val I.carrier × Unit) rounds) :
    ∃ last, Interaction.iterateOutput (fun round => Block.roundOutputOf I [] [0] round
        (Block.callAfter childOutput)) rounds first start heard = (start.1, last) ∧
      (last = start.2 ∨ ∃ value, last = [value]) := by
  induction rounds generalizing first start with
  | zero => exact ⟨start.2, rfl, .inl rfl⟩
  | succ rounds inner =>
    obtain ⟨last, found, shape⟩ := inner (first + 1)
      (Block.roundOutputOf I [] [0] first (Block.callAfter childOutput) start heard.1) heard.2
    refine ⟨last, found, .inr ?_⟩
    rcases shape with same | single
    · exact ⟨_, same⟩
    · exact single

variable {child childOutput}

/-- The frame after rounds of calls reads back, at its second value, the last value carried, at
an output that the rounds accept from the frame and the values that its decision carries in. -/
theorem Block.callOutput_reads {count : Nat} {frame : Frame I.carrier}
    {heard : Rounds (Val I.carrier × Unit) count}
    {last : Frame I.carrier × List (Val I.carrier)}
    (accepted : (Block.callIterate child childOutput count).accepts
      (frame, (valuesAt frame.decision [0]).getD []) heard last) :
    last.1 = frame ∧ (last.2.reverse ++ frame.decision)[0]?.toList = last.2 := by
  rw [Interaction.iterate_accepts _ _ count 0 _ heard last accepted]
  obtain ⟨found, equal, shape⟩ := Block.callOutput childOutput count 0
    (frame, (valuesAt frame.decision [0]).getD []) heard
  rw [equal]
  refine ⟨rfl, ?_⟩
  rcases shape with same | ⟨value, rfl⟩
  · subst same
    rcases frame with ⟨hearer, _ | ⟨first, rest⟩⟩ <;> rfl
  · rfl

end Calls

/-! ## The export -/

section Loop

variable (place : Place I Message) (bench : Bench I) (answers : QueryImpl (Asks I) Id)
  (indices : List Nat) {count : Nat} {protocol protocolDecided : Nat}
  {naturals naturalsDecided : List Size} {players playersDecided witnesses : List Nat}
  {played : List Bool} {transcript outputType transcriptType : Ty} {results : List Ty}
  {hearing : ChildHearing I Message} {decision : ChildDecision I} {sizes sizesDecided : List Nat}
  {child : Interaction Message (CoinTypeOf v) (CoinOf I) (Val I.carrier) (Val I.carrier)
    (Val I.carrier)}

/-- Transcripts of rounds related round by round, each loop's entry the child's transcript
alone, are the entries of the child's rounds. -/
theorem Block.callEntries_of_related : ∀ {heard : List (List (Val I.carrier) × Unit)}
    {heardOther : List (Val I.carrier × Unit)},
    List.Forall₂ (fun one another => one.1 = [another.1]) heard heardOther →
      heard = heardOther.map fun one => ([one.1], ())
  | _, _, .nil => rfl
  | (_, ()) :: _, _ :: _, .cons same rest => by
    simp only at same
    rw [List.map_cons, ← same, ← Block.callEntries_of_related rest]

/-- **The hearing of a round's body of calls** is the child's in the frame of a call, at any two
frames of the same hearer's values, where the child's hearing is the linked one at no claim. -/
theorem Block.callBody_inStep (hearsLinked : place.children[protocol]? = some hearing)
    (hearsSized : ∀ round, naturals.mapM
      (sized place.naturals (Block.roundIndices indices count round)) = .ok sizes)
    (unheard : ∀ claim, child.hearing claim = hearing sizes none) (round : Nat)
    (start start' : Frame I.carrier × List (Val I.carrier))
    (same : start.1.hearer = start'.1.hearer) :
    Hearing.InStep (fun entries entry => entries = [entry])
      ((Block.interaction I place bench answers (Block.roundIndices indices count round)
        (Block.callBody protocol naturals players transcript protocolDecided naturalsDecided
          playersDecided witnesses played outputType transcriptType results)).hearing
          (Frame.round [] round start))
      ((Block.callInFrame child).hearing (Frame.round [] round start')) := by
  rw [Block.hearing_hearer place bench answers _ _ (frame := Frame.round [] round start)
    (other := Frame.round [] round start') same]
  exact Block.call_inStep_unheard place bench answers _ _ child hearsLinked (hearsSized round)
    unheard _ _

/-- **The law of a loop of calls.** The block of a loop that calls a child at the value that it
carries and carries the child's output agrees, at a frame whose decision holds a value first,
with the rounds of the child (`Block.callRounds`), where the hearer and the decision count the
same rounds, the child's hearing is the linked one at no claim and its acceptance the linked
decision's, and its output function is fixed by acceptance. -/
theorem Block.loop_agreeAt_callRounds [DecidableEq (CoinTypeOf v)] {bound : Size}
    {type : Ty} {childOutput : Val I.carrier → Val I.carrier → Val I.carrier}
    (counted : sized place.naturals indices bound = .ok count)
    (decidedCount : sized bench.naturals indices bound = .ok count)
    (hearsLinked : place.children[protocol]? = some hearing)
    (hearsSized : ∀ round, naturals.mapM
      (sized place.naturals (Block.roundIndices indices count round)) = .ok sizes)
    (decidesLinked : bench.children[protocolDecided]? = some decision)
    (decidesSized : ∀ round, naturalsDecided.mapM
      (sized bench.naturals (Block.roundIndices indices count round)) = .ok sizesDecided)
    (unheard : ∀ claim, child.hearing claim = hearing sizes none)
    (accepts : ∀ claim entry output, child.accepts claim entry output ↔
      answeredBy I answers (decision sizesDecided claim entry) = some output)
    (fixes : child.Fixes childOutput) {frame : Frame I.carrier} {value : Val I.carrier}
    (claimed : frame.decision[0]? = some value) :
    (Block.interaction I place bench answers indices
        (Block.loop bound [(type, 0)] []
          (Block.callBody protocol naturals players transcript protocolDecided naturalsDecided
            playersDecided witnesses played outputType transcriptType results) [0])).AgreeAt
      frame (Block.callRounds child childOutput count type) := by
  have carried : valuesAt frame.decision ([(type, 0)].map (·.2)) = some [value] := by
    simp [valuesAt, claimed]
  exact Block.loop_agreeAt_roundsOf place bench answers indices counted decidedCount carried rfl
    (fun _ _ => rfl) (fun entries entry => entries = [entry])
    (fun _ start => ∃ value, start.2 = [value])
    (fun _ => (Interaction.inFrame_fixes fixes _ _).selects)
    (fun round start ⟨held, holds⟩ => Block.call_agreeAt_unheard place bench answers _ child
      hearsLinked (hearsSized round) decidesLinked (decidesSized round) unheard accepts _
      (claim := held) (by simp [Frame.round, holds]))
    (fun round start heard next _ accepted => by
      rw [Block.round_accepts] at accepted
      obtain ⟨values, stepped, rfl⟩ := Option.map_eq_some_iff.mp accepted
      obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp stepped
      exact List.length_eq_one_iff.mp (valuesAt_length found))
    (Block.callBody_inStep place bench answers indices hearsLinked hearsSized unheard)
    (fun heard heardOther related => by
      rw [Block.callEntries, Rounds.toList_map]
      exact Block.callEntries_of_related related) ⟨value, rfl⟩

end Loop

section Export

variable
  {child : Interaction Message (CoinTypeOf v) (CoinOf I) (Val I.carrier) (Val I.carrier)
    (Val I.carrier)}
  (childOutput : Val I.carrier → Val I.carrier → Val I.carrier)
  [DecidableEq (CoinTypeOf v)] [∀ type, SampleableType (CoinOf I type)]
  {Witness : Type} (relation : Nat → Val I.carrier → Witness → Prop)

/-- **What a round of calls asks of its start**: the relation of the round at the value that the
round's frame holds first, the value carried. -/
def Block.callHolds (round : Nat) (start : Frame I.carrier × List (Val I.carrier))
    (witness : Unit × Unit × Witness) : Prop :=
  True ∧ True ∧ relation round (Frame.decidedAt 0 (Frame.round [] round start)) witness.2.2

/-- What a call owes the next round at the frame after it: a value that the decision holds
first, in the relation of the next round. -/
def Block.calledHolds (round : Nat) (after : Frame I.carrier) (witness : Unit × Witness) : Prop :=
  ∃ value, after.decision[0]? = some value ∧ relation (round + 1) value witness.2

/-- What a round owes before the value carried is chosen: a value that the decision holds first
after the call, at which the next round's start is related. -/
def Block.callCarried (round : Nat) (ended : Frame I.carrier × Frame I.carrier)
    (witness : Unit × Unit × Witness) : Prop :=
  ∃ value, ended.2.decision[0]? = some value ∧
    Block.callHolds relation (round + 1) (ended.1, [value]) witness

/-- The values at one position are the value there alone. -/
theorem valuesAt_single {α : Type} {values found : List α} {position : Nat}
    (at_ : valuesAt values [position] = some found) :
    ∃ value, values[position]? = some value ∧ found = [value] := by
  simp only [valuesAt] at at_
  cases valueAt : values[position]? with
  | none => simp [valueAt] at at_
  | some value =>
    simp only [valueAt, Option.some.injEq] at at_
    exact ⟨value, rfl, at_.symm⟩

/-- **The export of a round of calls**, from the child's export at the round: the child in the
frame of a call and in the round's frame, and the choice of the value carried, which settles
the next round's relation. -/
noncomputable def Export.callRound (round : Nat)
    (evidence : Export child (relation round) (relation (round + 1))) :
    Export (Block.roundOf I [] [0] round (Block.callInFrame child) (Block.callAfter childOutput))
      (Block.callHolds relation round) (Block.callHolds relation (round + 1)) :=
  Export.seq
    (fun start transcript => (start.1, Block.callAfter childOutput (Frame.round [] round start)
      transcript))
    ((evidence.inFrame (Frame.decidedAt 0) Frame.afterCall (fun _ => Frame.decidedAt 0)
        (fun _ _ _ _ _ _ => rfl) (fun _ _ => True) (Block.calledHolds relation round) id
        fun _ _ _ _ _ _ _ ⟨_, found, related⟩ => ⟨trivial, by cases found; exact related⟩).inFrame
      (Frame.round [] round) (fun start _ after => (start.1, after)) (fun _ ended => ended.2)
      (fun _ _ _ _ _ _ => rfl) (fun _ _ => True) (Block.callCarried relation round) id
      fun _ _ _ _ _ _ _ ⟨value, found, _, _, related⟩ => ⟨trivial, value, found, related⟩)
    (Export.ofAccepts (fun _ _ witness => witness)
      fun ended _ _ next _ _ ⟨kept, carried⟩ related => by
        obtain ⟨start, after⟩ := ended
        obtain ⟨frame, values⟩ := next
        obtain ⟨value, found, same⟩ := valuesAt_single carried
        simp only at kept same
        subst kept same
        exact ⟨value, found, related⟩)

/-- **The export of the rounds of a loop of calls**, from the child's export at each round: the
relation of the first round at the value that the decision holds first, and after the rounds the
relation after the last round at the value that the decision holds second, the last value
carried. -/
noncomputable def Export.callRounds (count : Nat) (type : Ty)
    (each : ∀ round, Export child (relation round) (relation (round + 1))) :
    Export (Block.callRounds child childOutput count type)
      (fun frame (witness : Unit × Unit × Unit × Witness) => True ∧
        Block.callHolds relation 0 (frame, (valuesAt frame.decision [0]).getD []) witness.2)
      (fun after (witness : Unit × Unit × Unit × Witness) =>
        relation (roundAfter 0 count) (Frame.decidedAt 1 after) witness.2.2.2) :=
  (Export.iterate (fun round => Block.roundOutputOf I [] [0] round (Block.callAfter childOutput))
      (Block.callHolds relation) (fun round => Export.callRound childOutput relation round (each round)) count
      0).inFrame
    (fun frame => (frame, (valuesAt frame.decision [0]).getD []))
    (fun frame heard => Block.afterRounds I count frame (Block.callEntries count heard))
    (fun frame after => (frame, after.decision[1]?.toList))
    (fun frame _ _ last _ accepted => by
      obtain ⟨same, reads⟩ := Block.callOutput_reads accepted
      obtain ⟨start, values⟩ := last
      simp only at same reads
      subst same
      exact congrArg (Prod.mk _) reads)
    (fun _ _ => True)
    (fun after (witness : Unit × Unit × Unit × Witness) =>
      relation (roundAfter 0 count) (Frame.decidedAt 1 after) witness.2.2.2) id
    fun frame _ _ last _ _ accepted related => by
      obtain ⟨same, -⟩ := Block.callOutput_reads accepted
      obtain ⟨start, values⟩ := last
      simp only at same
      subst same
      exact ⟨trivial, trivial, trivial, by simpa [Frame.decidedAt, Block.afterRounds, Frame.round,
        Frame.roundItems, valuesAt, itemsAt] using related⟩

/-- **The error of the rounds of calls** is the iteration's of the rounds' errors from the frame
and the value carried in, each the child's at the value carried and nothing for the choice. -/
theorem Export.callRounds_error (count : Nat) (type : Ty)
    (each : ∀ round, Export child (relation round) (relation (round + 1)))
    (frame : Frame I.carrier) :
    (Export.callRounds childOutput relation count type each).error frame =
      Interaction.iterateError
        (fun round => Block.roundOf I [] [0] round (Block.callInFrame child)
          (Block.callAfter childOutput))
        (fun round => Block.roundOutputOf I [] [0] round (Block.callAfter childOutput))
        (fun round => ((Block.callInFrame child).inFrame (Frame.round [] round)
            fun start _ after => (start.1, after)).seqError
          (fun start transcript => (start.1, Block.callAfter childOutput (Frame.round [] round start)
            transcript)) (Block.carry I [0])
          (fun start => (each round).error (Frame.decidedAt 0 (Frame.round [] round start)))
          fun _ _ => 0)
        count 0 (frame, (valuesAt frame.decision [0]).getD []) :=
  rfl

/-- **The error of the rounds of calls is at most a bound of the child's error**, where the
child's hearing never starts at a coin: no block holds coins of two rounds, and a position is
charged the error of its own round alone, the child's. -/
theorem Export.callRounds_error_le (count : Nat) (type : Ty)
    (each : ∀ round, Export child (relation round) (relation (round + 1))) {largest : ENNReal}
    (below : ∀ round claim path, (each round).error claim path ≤ largest)
    (starts : ∀ claim, (child.hearing claim).atCoin = false)
    (frame : Frame I.carrier) (path : Path Message (CoinTypeOf v) (CoinOf I)) :
    (Export.callRounds childOutput relation count type each).error frame path ≤ largest := by
  rw [Export.callRounds_error]
  refine Interaction.iterateError_le_of_start _ _
    (fun round start path => (Interaction.seqError_le (fun _ _ => below round _ _)
      (fun _ _ => le_refl (0 : ENNReal)) start path).trans (le_of_eq (add_zero _)))
    (fun round start => ?_) count 0 _ path
  have starts := starts (Frame.decidedAt 0 (Frame.round [] round start))
  change ((child.hearing (Frame.decidedAt 0 (Frame.round [] round start))).bind fun heard =>
    ((Block.carry I [0]).hearing _).map fun later => (heard, later)).atCoin = false
  cases found : child.hearing (Frame.decidedAt 0 (Frame.round [] round start)) with
  | done heard => rfl
  | reject => rfl
  | hear _ => rfl
  | coin _ _ =>
    rw [found] at starts
    cases starts

end Export

/-! ## The record of completeness -/

section Complete

variable
  {child : Interaction Message (CoinTypeOf v) (CoinOf I) (Val I.carrier) (Val I.carrier)
    (Val I.carrier)}
  {childOutput : Val I.carrier → Val I.carrier → Val I.carrier}
  [DecidableEq (CoinTypeOf v)] [∀ type, SampleableType (CoinOf I type)]
  {Witness : Type} (relation : Nat → Val I.carrier → Witness → Prop)

/-- **What the record of completeness of a round of calls asks of its start**: one value
carried, and the relation of the round at it. -/
def Block.callCompletes (round : Nat) (start : Frame I.carrier × List (Val I.carrier))
    (witness : Unit × Unit × Witness) : Prop :=
  (∃ value, start.2 = [value]) ∧ True ∧
    relation round (Frame.decidedAt 0 (Frame.round [] round start)) witness.2.2

/-- **The record of completeness of a round of calls**, from the child's at the round: the
child's prover at the value carried, the child's output carried. -/
noncomputable def Complete.callRound (round : Nat) {failure : ENNReal}
    (complete : Complete child childOutput (relation round) (relation (round + 1)) failure) :
    Complete (Block.roundOf I [] [0] round (Block.callInFrame child) (Block.callAfter childOutput))
      (Block.roundOutputOf I [] [0] round (Block.callAfter childOutput))
      (Block.callCompletes relation round) (Block.callCompletes relation (round + 1))
      (failure + 0) :=
  Complete.seq
    (output := fun start transcript => (start.1, Block.callAfter childOutput
      (Frame.round [] round start) transcript))
    ((complete.inFrame (Frame.decidedAt 0) Frame.afterCall (fun _ _ => True)
        (Block.calledHolds relation round) Prod.mk
        fun _ _ output _ _ _ related => ⟨output, rfl, related⟩).inFrame
      (Frame.round [] round) (fun start _ after => (start.1, after))
      (fun start (_ : Unit) => ∃ value, start.2 = [value]) (Block.callCarried relation round)
      Prod.mk fun _ _ _ _ _ _ ⟨value, found, related⟩ => ⟨value, found, trivial, trivial, related⟩)
    (Complete.ofDone (read := Block.carryOutput I [0]) (fun _ => ()) (fun _ => rfl)
      (fun _ witness => witness) fun ended _ ⟨value, found, _, _, related⟩ => by
        have carried : valuesAt ended.2.decision [0] = some [value] := by
          simp [valuesAt, found]
        have output : Block.carryOutput I [0] ended () = (ended.1, [value]) := by
          simp [Block.carryOutput, carried]
        rw [output]
        exact ⟨⟨rfl, carried⟩, ⟨value, rfl⟩, trivial, related⟩)

/-- **The record of completeness of the rounds of a loop of calls**, from the child's record at
each round that is run, at one error: at a frame whose decision holds a value first, in the
relation of the first round, the honest run fails at most the number of rounds times that error,
and the frame after holds second a value in the relation after the last round. The child need
not be complete from the relation after the last round. -/
noncomputable def Complete.callRounds (count : Nat) (type : Ty) {failure : ENNReal}
    (each : ∀ round, round < count →
      Complete child childOutput (relation round) (relation (round + 1)) failure) :
    Complete (Block.callRounds child childOutput count type)
      (fun frame heard => Block.afterRounds I count frame (Block.callEntries count heard)
        (Interaction.iterateOutput
          (fun round => Block.roundOutputOf I [] [0] round (Block.callAfter childOutput)) count 0
          (frame, (valuesAt frame.decision [0]).getD []) heard))
      (fun frame (witness : Unit × Unit × Unit × Witness) => True ∧
        Block.callCompletes relation 0 (frame, (valuesAt frame.decision [0]).getD []) witness.2)
      (fun after (witness : Unit × Unit × Unit × Witness) => ∃ value,
        after.decision[1]? = some value ∧ relation (roundAfter 0 count) value witness.2.2.2)
      (count * (failure + 0)) :=
  (Complete.iterate (Block.callCompletes relation) count 0
      (fun round _ high => Complete.callRound relation round
        (each round (by omega)))).inFrame
    (fun frame => (frame, (valuesAt frame.decision [0]).getD []))
    (fun frame heard => Block.afterRounds I count frame (Block.callEntries count heard))
    (fun _ _ => True)
    (fun after (witness : Unit × Unit × Unit × Witness) => ∃ value,
      after.decision[1]? = some value ∧ relation (roundAfter 0 count) value witness.2.2.2)
    Prod.mk fun _ _ output _ _ _ ⟨⟨value, single⟩, _, related⟩ => by
      obtain ⟨start, values⟩ := output
      simp only at single
      subst single
      exact ⟨value, rfl, related⟩

/-- **What the prover of the rounds of calls says**: where every value that the child's prover
says at each round passes a test, so does every value that the rounds' prover says. -/
theorem Complete.callRounds_says (count : Nat) (type : Ty) {failure : ENNReal}
    (each : ∀ round, round < count →
      Complete child childOutput (relation round) (relation (round + 1)) failure)
    {good : Message → Prop}
    (eachGood : ∀ round high claim witness path message,
      (each round high).speak claim witness path = some message → good message)
    (frame : Frame I.carrier) (witness : Unit × Unit × Unit × Witness)
    (path : Path Message (CoinTypeOf v) (CoinOf I)) (message : Message)
    (said : (Complete.callRounds relation count type each).speak frame witness path =
      some message) :
    good message :=
  Complete.speak_iterate (relation := Block.callCompletes relation) count 0
    (fun round _ high => Complete.callRound relation round (each round (by omega)))
    (fun round _ high start witness path message said => by
      refine Complete.speak_seq ?_ ?_ start witness path message said
      · exact fun _ _ _ _ spoken => eachGood round (by omega) _ _ _ _ spoken
      · exact fun _ _ _ _ spoken => by cases spoken)
    _ witness.2 path message said

end Complete

end

end Demonstrandum.Source
