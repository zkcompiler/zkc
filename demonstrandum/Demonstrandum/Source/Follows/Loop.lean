module

public import Demonstrandum.Source.Follows.Call
public import Demonstrandum.Theory.Compose.Iterate
import Demonstrandum.Bridge.Line.HeardValues

/-!
# A loop that follows the rounds of its body

A loop that reads no sequence is one step. The group runs the body's steps a round after
another, the carried values passed on, and puts the sequence of the rounds' fields on the wire;
the reader takes that sequence and reads a round's fields at each round. What a group does at a
round (`groupRound`) and the run of its loop (`Local.run_loop`) are stated of a loop that reads
sequences too, at the items of the round.

The rule (`FollowsAt.loop`) is stated over a logical state of the loop, of which the group and
the reader each hold the carried values. A round starts at the loop's frame with a state
(`Frame.carried`), at the round's two indices (`Site.atRound`). The body's steps are owed at
the rounds below the count alone, and at the states of an invariant of the rounds, which holds
of the state that the loop starts with and is kept along every round that a path reaches. They
follow a part of the round whose frame after is the body's own; the claim that the next round
starts at is read off that frame, and the values that the body yields are the next state's.
The loop follows the rounds of that part in turn (`loopPart`, by `Interaction.iterate`), each
closed with the claim that the next starts at; the frame after holds the last state and the
sequence (`Frame.looped`).

Where the body is a call, the part is the rounds of the child in the frame of a round
(`loopPart_inFrame`).
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v} {Heard Message Kept Before State Transcript : Type}
  {Inner : Type}

/-- **Where a round stands**: the site of the loop with the rounds done and the rounds after
before the naturals in scope. -/
def Site.atRound (site : Site I Heard Message Kept) (count round : Nat) :
    Site I Heard Message Kept :=
  { site with indices := round :: (count - round - 1) :: site.indices }

/-- **The frame of a round**: the carried values of a state, the last first, before what the
loop's frame holds; what is kept is the state's. -/
def Frame.carried (first : Frame I Kept Before) (state : Frame I Kept State) :
    Frame I Kept (Before × State) where
  live held := (state.live held.2).reverse ++ first.live held.1
  shown held := (state.shown held.2).reverse ++ first.shown held.1
  kept held := state.kept held.2

/-- **The frame after a loop**: the sequence of the rounds' fields before the frame of a round
at the last state; what is kept is the last state's. -/
def Frame.looped (first : Frame I Kept Before) (state : Frame I Kept State) :
    Frame I Kept ((Before × State) × Val I.carrier) where
  live after := after.2 :: (first.carried state).live after.1
  shown after := after.2 :: (first.carried state).shown after.1
  kept after := state.kept after.1.2

/-- The fields of rounds from a first one, a tuple a round, each at the claim that the round
before gives. -/
def roundItems {Claim : Type} (fields : Nat → Claim → Transcript → List (Val I.carrier))
    (output : Nat → Claim → Transcript → Claim) :
    (rounds first : Nat) → Claim → Rounds Transcript rounds → List (Val I.carrier)
  | 0, _, _, _ => []
  | rounds + 1, first, claim, transcript =>
    .tuple (fields first claim transcript.1) ::
      roundItems fields output rounds (first + 1) (output first claim transcript.1) transcript.2

/-- The claim that the next round starts at: what is read off the body's frame after a round. -/
def loopOutput (next : Nat → Before × State → Transcript → Inner) (keep : Inner → Before × State)
    (round : Nat) (claim : Before × State) (heard : Transcript) : Before × State :=
  keep (next round claim heard)

/-- The sequence that a loop puts on the wire: the fields of its rounds from the first. -/
def loopWire (fields : Nat → Before × State → Transcript → List (Val I.carrier))
    (next : Nat → Before × State → Transcript → Inner) (keep : Inner → Before × State)
    (start : Before → State) (count : Nat) (frame : Before)
    (transcript : Rounds Transcript count) : Val I.carrier :=
  .sequence (roundItems fields (loopOutput next keep) count 0 (frame, start frame)
    transcript).toArray

/-- **The part of a loop**: the rounds of the body's part in turn from the state that the loop
starts with, each closed with the claim that the next round starts at; the frame after is the
last claim with the sequence of the rounds' fields. -/
def loopPart (body : Nat → Part I Message (Before × State) Transcript Inner)
    (next : Nat → Before × State → Transcript → Inner)
    (fields : Nat → Before × State → Transcript → List (Val I.carrier))
    (keep : Inner → Before × State) (start : Before → State) (count : Nat) :
    Part I Message Before (Rounds Transcript count) ((Before × State) × Val I.carrier) :=
  (Interaction.iterate (fun round => (body round).observed (next round) keep)
      (loopOutput next keep) count 0).inFrame
    (fun frame => (frame, start frame))
    fun frame transcript last => (last, loopWire fields next keep start count frame transcript)

/-- The frame after a loop at a transcript of its rounds. -/
def loopNext (next : Nat → Before × State → Transcript → Inner)
    (fields : Nat → Before × State → Transcript → List (Val I.carrier))
    (keep : Inner → Before × State) (start : Before → State) (count : Nat) (frame : Before)
    (transcript : Rounds Transcript count) : (Before × State) × Val I.carrier :=
  (Interaction.iterateOutput (loopOutput next keep) count 0 (frame, start frame) transcript,
    loopWire fields next keep start count frame transcript)

end

variable {v : Vocabulary} {I : Interpretation v} {Heard Message Kept Before State Transcript : Type}
  {Inner : Type}

/-- What the group does at one round of a loop, at the items of the round of the sequences that the
loop reads, of the tuple of the carried values: the body's steps at the round's indices, and then
the tuple of the next carried values and the tuple of the round's fields. -/
@[expose] public def groupRound (place : LocalPlace I) (steps : List Local) (positions : List Nat)
    (width : Nat) (indices : List Nat) (held : List (Val I.carrier)) (count round : Nat)
    (items : List (Val I.carrier)) (state : Val I.carrier) :
    Process I (Val I.carrier × Val I.carrier) :=
  (orEnd (partsOf width state) >>= fun current =>
      Local.runs place steps (round :: (count - round - 1) :: indices)
          (current.reverse ++ items.reverse ++ held) >>= fun inner =>
        (fun next => Val.tuple [.tuple next, .tuple inner.2]) <$>
          orEnd (inScope (valuesAt inner.1 positions))) >>= fun
    | .tuple [next, item] => pure (next, item)
    | _ => exit .fault

/-- A round of the group at carried values and items: the body's steps before the items and the
loop's values, and then the next carried values with the round's fields. -/
public theorem groupRound_eq (place : LocalPlace I) (steps : List Local)
    (positions indices : List Nat) (held : List (Val I.carrier)) (count round : Nat)
    (items current : List (Val I.carrier)) :
    groupRound place steps positions current.length indices held count round items
        (.tuple current) =
      Local.runs place steps (round :: (count - round - 1) :: indices)
          (current.reverse ++ items.reverse ++ held) >>= fun inner =>
        match valuesAt inner.1 positions with
        | some next => pure (.tuple next, .tuple inner.2)
        | none => exit .fault := by
  simp only [groupRound, partsOf_all, orEnd, pure_bind, bind_assoc]
  refine bind_congr fun inner => ?_
  cases valuesAt inner.1 positions with
  | none => simp [inScope, map_eq_bind_pure_comp]
  | some next => simp [inScope]

/-- **The run of a loop** is the rounds of the group from zero, each at its items of the sequences
that the loop reads, and then the sequence of their fields before the last carried values. The
sequences are held at the positions that the loop names (`reads`), and every round below the count
has its items (`aligned`). -/
public theorem Local.run_loop (place : LocalPlace I) (bound : Size) (carried : List (Ty × Nat))
    (over : List Nat) (steps : List Local) (positions : List Nat) (indices : List Nat)
    (held initial read : List (Val I.carrier)) (count : Nat)
    (items : Nat → List (Val I.carrier))
    (sizedHere : sized place.naturals indices bound = .ok count)
    (found : valuesAt held (carried.map (·.2)) = some initial)
    (reads : valuesAt held over = some read)
    (aligned : ∀ round, round < count → itemsAt read round = some (items round)) :
    Local.run place (.loop bound carried over (.mk steps positions)) indices held =
      roundsFrom (fun round => groupRound place steps positions carried.length indices held
          count round (items round)) count 0 (.tuple initial) >>= fun out =>
        orEnd (do
          let finals ← partsOf carried.length out.1
          pure (.sequence out.2.toArray :: finals.reverse ++ held,
            [.sequence out.2.toArray])) := by
  have start : (pure (Val.tuple initial, count, read) :
      Except Ending (Val I.carrier × Nat × List (Val I.carrier))) =
        .ok (Val.tuple initial, count, read) := rfl
  rw [← rounds_eq_roundsFrom]
  simp only [Local.run, found, inScope, orEnd, pure_bind, loopMeaning, loopRounds, valuesAt_succ,
    reads, List.getElem?_cons_zero, sizedHere, except_bind_ok, start, bind_map_left]
  refine congrArg₂ (· >>= ·) ?_ (funext fun result => ?_)
  · refine congrArg (fun body => rounds count (ι := fun _ => Val I.carrier) body
      (Val.tuple initial)) (funext fun index => funext fun state => ?_)
    simp only [aligned index.val index.isLt, groupRound, inScope, orEnd]
    refine bind_congr fun x => ?_
    split
    · rfl
    · rename_i other
      split
      · exact absurd rfl (other _ _)
      · rfl
  · simp
    rfl

/-- The hearing of a round of the group at carried values, in a loop that reads no sequence: the
hearing of the body's steps before the loop's values, and then the next carried values with the
round's fields. -/
public theorem groupRound_hearing (read : Reader I Heard) (place : LocalPlace I)
    (steps : List Local) (positions indices : List Nat) (held : List (Val I.carrier))
    (count round : Nat) (current : List (Val I.carrier)) :
    hearingOfBy I read (groupRound place steps positions current.length indices held count
        round [] (.tuple current)) =
      (hearingOfBy I read (Local.runs place steps (round :: (count - round - 1) :: indices)
        (current.reverse ++ held))).bind fun inner =>
          match valuesAt inner.1 positions with
          | some next => .done (.tuple next, .tuple inner.2)
          | none => .reject := by
  simp only [groupRound, partsOf_all, orEnd, pure_bind, List.reverse_nil, List.append_nil,
    bind_assoc, hearingOfBy_bind]
  refine congrArg _ (funext fun inner => ?_)
  cases valuesAt inner.1 positions with
  | none =>
    simp only [inScope, map_eq_bind_pure_comp, hearingOfBy_bind, hearingOfBy_exit, Hearing.bind]
  | some next => simp [inScope, Hearing.bind]

/-- What the reader does at one round of a loop that reads no sequence, of the sequence on the
wire and the carried values: the body's steps on the round's item, and then the next carried
values. -/
@[expose] public def readerRound (bench : Bench I) (steps : List Local) (results : List Nat)
    (indices : List Nat) (values : List (Val I.carrier)) (count : Nat) (sequence : Val I.carrier)
    (round : Nat) (state : List (Val I.carrier)) : Process I (List (Val I.carrier) × Unit) :=
  match itemsAt ([] ++ [sequence]) round with
  | some items =>
    Local.decidesAll bench steps (round :: (count - round - 1) :: indices)
        (items.getLastD (.tuple [])) 0
        (state.reverse ++ items.dropLast.reverse ++ values) >>= fun after =>
      (fun next => (next, ())) <$> at? after.2 results
  | none => exit .fault

/-- **The decision of a loop that reads no sequence**, read with answers, is the rounds of the
reader from zero on the sequence that is its entry of the transcript, and then that sequence
before the last carried values. -/
public theorem Local.decides_loop (known : Known I) (bench : Bench I) (bound : Size)
    (shown : List (Ty × Nat)) (steps : List Local) (results indices : List Nat)
    (before after : List (Val I.carrier)) (sequence : Val I.carrier)
    (values initial : List (Val I.carrier)) (count : Nat)
    (sizedHere : sized bench.naturals indices bound = .ok count)
    (found : valuesAt values (shown.map (·.2)) = some initial) :
    judgedBy I known (Local.decides bench (.loop bound shown [] (.mk steps results)) indices
        (.tuple (before ++ [sequence] ++ after)) before.length values) =
      (roundsFrom (fun round state => judgedBy I known
          (readerRound bench steps results indices values count sequence round state)) count 0
        initial) >>= fun out =>
          pure (before.length + 1, sequence :: out.1.reverse ++ values) := by
  have unrolled := rounds_eq_roundsFrom (m := OptionT Option) count (fun round state =>
    judgedBy I known (readerRound bench steps results indices values count sequence round
      state)) initial
  rw [← unrolled]
  simp only [Local.decides, entryAt_slice, pure_bind, sizedHere, at?, valuesAt, found, inScope,
    orEnd, judgedBy_bind]
  rw [rounds_map (fun {_} => judgedBy I known) (fun _ => judgedBy_pure _)
    (fun x f => judgedBy_bind x f)]
  simp only [readerRound, at?, inScope, orEnd, judgedBy_pure, bind_map_left]
  rfl

/-! ## The rounds of the two folds -/

section Induction

variable (site : Site I Heard Message Kept) (first : Frame I Kept Before)
  (state : Frame I Kept State) (inner : Frame I Kept Inner) (steps readerSteps : List Local)
  (positions results : List Nat)
  (count : Nat) (body : Nat → Part I Message (Before × State) Transcript Inner)
  (next : Nat → Before × State → Transcript → Inner)
  (fields : Nat → Before × State → Transcript → List (Val I.carrier))
  (keep : Inner → Before × State) (holds : Nat → State → Prop) (frame : Before)

/-- What the reader has of rounds from a first one, each at the claim that the round before
gives, at what is kept at a point after them: it takes the round's fields as the body's part
accepts, its steps yield the carried values of the next state, and the next claim is in the
loop's frame. -/
def RoundsRead (kept : Kept) : (left round : Nat) → Before × State → Rounds Transcript left → Prop
  | 0, _, _, _ => True
  | left + 1, round, claim, transcript =>
    Reads (site.atRound count round) kept readerSteps ((first.carried state).shown claim)
        (fields round claim transcript.1) (inner.shown (next round claim transcript.1))
        ((body round).accepts claim transcript.1 (next round claim transcript.1)) ∧
      valuesAt (inner.shown (next round claim transcript.1)) results =
        some (state.shown (loopOutput next keep round claim transcript.1).2) ∧
      (loopOutput next keep round claim transcript.1).1 = claim.1 ∧
      RoundsRead kept left (round + 1) (loopOutput next keep round claim transcript.1) transcript.2

variable (width : Nat) (wide : positions.length = width)
  (follows : ∀ round held, round < count → holds round held →
    FollowsAt (site.atRound count round) (first.carried state) inner steps readerSteps
      (body round) (next round) (fields round) (frame, held))
  (keeps : ∀ round held path transcript, round < count → holds round held →
    ((body round).hearing (frame, held)).advance path = some (.done transcript) →
    ∃ after, keep (next round (frame, held) transcript) = (frame, after) ∧
      valuesAt (inner.live (next round (frame, held) transcript)) positions =
        some (state.live after) ∧
      valuesAt (inner.shown (next round (frame, held) transcript)) results =
        some (state.shown after) ∧
      state.kept after = inner.kept (next round (frame, held) transcript) ∧
      holds (round + 1) after)

include wide follows keeps in
/-- **The rounds of the group are in step with the rounds of the body's part**: at each end,
the group holds the carried values of the last state and the rounds' fields, what is kept is the
last state's, the last claim is in the loop's frame, and the reader has the rounds at what is
kept there. -/
theorem rounds_inStep : (left round : Nat) → (held : State) → round + left = count →
    holds round held → (state.live held).length = width →
    Hearing.InStep (fun out transcript =>
        out.1.1 = .tuple (state.live (Interaction.iterateOutput (loopOutput next keep) left round
          (frame, held) transcript).2) ∧
        (Interaction.iterateOutput (loopOutput next keep) left round (frame, held)
          transcript).1 = frame ∧
        out.1.2 = roundItems fields (loopOutput next keep) left round (frame, held) transcript ∧
        out.2 = state.kept (Interaction.iterateOutput (loopOutput next keep) left round
          (frame, held) transcript).2 ∧
        RoundsRead site first state inner readerSteps results count body next fields keep out.2
          left round (frame, held) transcript ∧
        (state.live (Interaction.iterateOutput (loopOutput next keep) left round (frame, held)
          transcript).2).length = width)
      (site.keeping.hearing (state.kept held)
        (roundsFrom (fun round value => hearingOfBy I site.read (groupRound site.place steps
          positions width site.indices (first.live frame) count round [] value)) left round
          (.tuple (state.live held))))
      ((Interaction.iterate (fun round => (body round).observed (next round) keep)
        (loopOutput next keep) left round).hearing (frame, held))
  | 0, _, _, _, _, lengthEq => .done ⟨rfl, rfl, rfl, rfl, trivial, lengthEq⟩
  | left + 1, round, held, total, invariant, lengthEq => by
    have followed := (follows round held (by omega) invariant).reached
    change Hearing.InStep _
      (site.keeping.hearing (state.kept held)
        ((hearingOfBy I site.read (groupRound site.place steps positions width site.indices
          (first.live frame) count round [] (.tuple (state.live held)))).bind fun out =>
            Hearing.bind (roundsFrom (fun round value => hearingOfBy I site.read (groupRound
              site.place steps positions width site.indices (first.live frame) count round []
                value))
              left (round + 1) out.1) fun rest => .done (rest.1, out.2 :: rest.2)))
      (((body round).hearing (frame, held)).bind fun heard =>
        ((Interaction.iterate (fun round => (body round).observed (next round) keep)
          (loopOutput next keep) left (round + 1)).hearing
            (loopOutput next keep round (frame, held) heard)).map fun later => (heard, later))
    have heard := groupRound_hearing site.read site.place steps positions site.indices
      (first.live frame) count round (state.live held)
    rw [lengthEq] at heard
    rw [heard, Hearing.bind_assoc, Keeping.hearing_bind]
    refine Hearing.InStep.bind followed ?_
    rintro ended transcript ⟨⟨rfl, reads⟩, path, -, reached⟩
    obtain ⟨after, kept, liveNext, shownNext, keptNext, invariantNext⟩ :=
      keeps round held path transcript (by omega) invariant reached
    have kept' : loopOutput next keep round (frame, held) transcript = (frame, after) := kept
    have lengthNext : (state.live after).length = width := by
      rw [valuesAt_length _ _ _ liveNext, wide]
    rw [← keptNext] at reads ⊢
    simp only [liveNext, Hearing.bind, kept', Hearing.map_eq_bind, Keeping.hearing_bind]
    refine ((site.keeping.grows_hearing _ _).trans
      (rounds_inStep left (round + 1) after (by omega) invariantNext lengthNext)
      (joined := fun out later => _ ∧ _) fun _ _ _ ⟨same, grown⟩ found =>
        ⟨same ▸ found, grown⟩).bind ?_
    rintro out later ⟨⟨last, inFrame, items, keptLast, read, wideLast⟩, grown⟩
    refine .done ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Interaction.iterateOutput, kept'] using last
    · simpa only [Interaction.iterateOutput, kept'] using inFrame
    · simp only [roundItems, kept', items]
    · simpa only [Interaction.iterateOutput, kept'] using keptLast
    · exact ⟨reads.mono grown, by rw [kept']; exact shownNext, by rw [kept'],
        by rw [kept']; exact read⟩
    · simpa only [Interaction.iterateOutput, kept'] using wideLast

/-- **The rounds of the reader judge as the rounds of the body's part**, on the sequence of
the rounds' fields, at what is kept after them: from a round on, at the items of the rounds from
it, they end with the carried values of the last state where the rounds from it accept, and
reject where they do not. -/
theorem rounds_read (kept : Kept) (all : List (Val I.carrier)) :
    (left round : Nat) → (held : State) →
    (transcript : Rounds Transcript left) → (pre : List (Val I.carrier)) → pre.length = round →
    all = pre ++ roundItems fields (loopOutput next keep) left round (frame, held) transcript →
    RoundsRead site first state inner readerSteps results count body next fields keep kept left
      round (frame, held) transcript →
    Judges ((·.1) <$> roundsFrom (fun round shownState => judgedBy I (site.keeping.answers kept)
          (readerRound site.bench readerSteps results site.indices (first.shown frame) count
            (.sequence all.toArray) round shownState)) left round (state.shown held))
        ((Interaction.iterate (fun round => (body round).observed (next round) keep)
            (loopOutput next keep) left round).accepts (frame, held) transcript
          (Interaction.iterateOutput (loopOutput next keep) left round (frame, held)
            transcript))
        (state.shown (Interaction.iterateOutput (loopOutput next keep) left round
          (frame, held) transcript).2)
  | 0, _, held, _, _, _, _, _ => (Judges.pure _).congr (iff_of_true trivial rfl)
  | left + 1, round, held, transcript, pre, lengthPre, whole, read => by
    obtain ⟨reads, shownNext, inFrame, rest⟩ := read
    obtain ⟨after, kept'⟩ : ∃ after,
        loopOutput next keep round (frame, held) transcript.1 = (frame, after) :=
      ⟨(loopOutput next keep round (frame, held) transcript.1).2, Prod.ext inFrame rfl⟩
    rw [kept'] at shownNext rest
    have item : all.toArray[round]? = some (.tuple (fields round (frame, held) transcript.1)) := by
      simp [whole, roundItems, ← lengthPre]
    have taken := reads [] []
    simp only [List.nil_append, List.append_nil, List.length_nil] at taken
    have ih := rounds_read kept all left (round + 1) after transcript.2
      (pre ++ [.tuple (fields round (frame, held) transcript.1)]) (by simp [lengthPre])
      (by rw [whole]; simp [roundItems, kept']) rest
    have last : [Val.tuple (fields round (frame, held) transcript.1)].getLastD
        (.tuple [] : Val I.carrier) = .tuple (fields round (frame, held) transcript.1) := rfl
    have none : [(Val.tuple (fields round (frame, held) transcript.1) : Val I.carrier)].dropLast =
        [] := rfl
    have step : Judges (judgedBy I (site.keeping.answers kept) (readerRound site.bench readerSteps
          results site.indices (first.shown frame) count (.sequence all.toArray) round
          (state.shown held)))
        ((body round).accepts (frame, held) transcript.1
          (next round (frame, held) transcript.1)) (state.shown after, ()) := by
      simp only [readerRound, itemsAt, List.nil_append, List.mapM_cons, List.mapM_nil,
        item, Option.pure_def, Option.bind_eq_bind, Option.bind_some, last, none,
        List.reverse_nil, List.append_nil, judgedBy_bind]
      refine (taken.bind (other := True) fun _ => ?_).congr (iff_of_eq (and_true _))
      simp only [at?, shownNext, inScope, orEnd, judgedBy_pure, map_pure]
      exact .pure _
    simp only [roundsFrom, map_bind]
    refine ((step.bind (other := (Interaction.iterate (fun round =>
        (body round).observed (next round) keep) (loopOutput next keep) left
          (round + 1)).accepts (frame, after) transcript.2
        (Interaction.iterateOutput (loopOutput next keep) left (round + 1) (frame, after)
          transcript.2)) fun _ => ?_)).congr ?_
    · rw [Functor.map_map]
      simpa only [Interaction.iterateOutput, kept'] using ih
    · change _ ↔ ((body round).accepts (frame, held) transcript.1
            (next round (frame, held) transcript.1) ∧
          loopOutput next keep round (frame, held) transcript.1 =
            keep (next round (frame, held) transcript.1)) ∧
        (Interaction.iterate (fun round => (body round).observed (next round) keep)
            (loopOutput next keep) left (round + 1)).accepts
          (loopOutput next keep round (frame, held) transcript.1) transcript.2
          (Interaction.iterateOutput (loopOutput next keep) left (round + 1)
            (loopOutput next keep round (frame, held) transcript.1) transcript.2)
      rw [kept']
      exact and_congr_left' (and_iff_left kept'.symm).symm

end Induction

public section

/-- **The part of a loop of children in the frame** is the rounds of the children in the frame
of a round, each at the claim that the next round starts at: a round whose body is a call is a
put of the child, so the records of the child cross the loop by the theory's rules of a frame
and of rounds. -/
theorem loopPart_inFrame {Claim Output : Type}
    (child : Nat → Part I Message Claim Transcript Output) (claimOf : Before × State → Claim)
    (next : Nat → Before × State → Transcript → Inner)
    (fields : Nat → Before × State → Transcript → List (Val I.carrier))
    (keep : Inner → Before × State) (start : Before → State) (count : Nat) :
    loopPart (fun round => (child round).inFrame claimOf fun frame heard _ =>
        next round frame heard) next fields keep start count =
      (Interaction.iterate (fun round => (child round).inFrame claimOf fun frame heard _ =>
          keep (next round frame heard)) (loopOutput next keep) count 0).inFrame
        (fun frame => (frame, start frame))
        fun frame transcript last =>
          (last, loopWire fields next keep start count frame transcript) := by
  simp only [loopPart, Interaction.observed_inFrame]

/-- **A loop follows the rounds of its body.** At a frame at which both folds give the loop the
count of its rounds and the carried values of a first state, where at every round below the
count and every state of an invariant the body's steps follow the round's part, and at every end
that a path reaches the claim read off the body's frame is the loop's frame with a state of the
invariant whose carried values the body's two folds yield, and which keeps what the body's frame
does. What is kept is a part of the state, so the messages of every round are kept after the
loop, and the invariant says of them what a later decision needs. -/
theorem FollowsAt.loop (site : Site I Heard Message Kept) (first : Frame I Kept Before)
    (state : Frame I Kept State) (inner : Frame I Kept Inner) (bound : Size)
    (carried shown : List (Ty × Nat))
    (steps readerSteps : List Local) (positions results : List Nat) (count : Nat)
    (body : Nat → Part I Message (Before × State) Transcript Inner)
    (next : Nat → Before × State → Transcript → Inner)
    (fields : Nat → Before × State → Transcript → List (Val I.carrier))
    (keep : Inner → Before × State) (start : Before → State) (holds : Nat → State → Prop)
    (frame : Before)
    (sizedLive : sized site.place.naturals site.indices bound = .ok count)
    (sizedShown : sized site.bench.naturals site.indices bound = .ok count)
    (width : positions.length = carried.length)
    (startsLive : valuesAt (first.live frame) (carried.map (·.2)) =
      some (state.live (start frame)))
    (startsShown : valuesAt (first.shown frame) (shown.map (·.2)) =
      some (state.shown (start frame)))
    (startsKept : state.kept (start frame) = first.kept frame)
    (starts : holds 0 (start frame))
    (follows : ∀ round held, round < count → holds round held →
      FollowsAt (site.atRound count round) (first.carried state) inner steps readerSteps
        (body round) (next round) (fields round) (frame, held))
    (keeps : ∀ round held path transcript, round < count → holds round held →
      ((body round).hearing (frame, held)).advance path = some (.done transcript) →
      ∃ after, keep (next round (frame, held) transcript) = (frame, after) ∧
        valuesAt (inner.live (next round (frame, held) transcript)) positions =
          some (state.live after) ∧
        valuesAt (inner.shown (next round (frame, held) transcript)) results =
          some (state.shown after) ∧
        state.kept after = inner.kept (next round (frame, held) transcript) ∧
        holds (round + 1) after) :
    FollowsAt site first (first.looped state)
      [.loop bound carried [] (.mk steps positions)]
      [.loop bound shown [] (.mk readerSteps results)]
      (loopPart body next fields keep start count)
      (loopNext next fields keep start count)
      (fun frame transcript => [loopWire fields next keep start count frame transcript])
      frame := by
  have widthLive : (state.live (start frame)).length = carried.length := by
    rw [valuesAt_length _ _ _ startsLive, List.length_map]
  have inStep := rounds_inStep site first state inner steps readerSteps positions results count
    body next fields keep holds frame carried.length width follows keeps count 0 (start frame)
    (by omega) starts widthLive
  unfold FollowsAt
  simp only [Local.runs, Local.run_loop site.place bound carried [] steps positions site.indices
    (first.live frame) (state.live (start frame)) [] count (fun _ => []) sizedLive startsLive rfl
    (fun _ _ => rfl), bind_assoc, hearingOfBy_bind]
  rw [roundsFrom_map (fun {_} => hearingOfBy I site.read) (fun _ => rfl)
    (fun x f => hearingOfBy_bind site.read x f), ← startsKept]
  change Hearing.InStep _ (site.keeping.hearing _ (Hearing.bind _ _))
    ((Interaction.iterate (fun round =>
      (body round).observed (next round) keep) (loopOutput next keep) count 0).hearing
        (frame, start frame))
  rw [Keeping.hearing_bind, ← Hearing.bind_done ((Interaction.iterate (fun round =>
    (body round).observed (next round) keep) (loopOutput next keep) count 0).hearing
      (frame, start frame))]
  refine inStep.bind ?_
  rintro ⟨⟨last, items⟩, kept⟩ transcript ⟨rfl, inFrame, rfl, rfl, read, wideLast⟩
  have unpack := partsOf_all (I := I) (state.live (Interaction.iterateOutput
    (loopOutput next keep) count 0 (frame, start frame) transcript).2)
  rw [wideLast] at unpack
  simp only [unpack, except_bind_ok, orEnd, hearingOfBy_pure, map_pure]
  refine .done ⟨?_, ?_⟩
  · simp only [Frame.looped, Frame.carried, loopNext, loopWire, inFrame, List.append_nil]
    rfl
  · intro before after
    have taken := rounds_read site first state inner readerSteps results count body next fields
      keep frame _ (roundItems fields (loopOutput next keep) count 0 (frame, start frame)
        transcript) count 0 (start frame) transcript [] rfl rfl read
    simp only [Local.decidesAll]
    rw [bind_congr (g := pure) fun _ => rfl, bind_pure]
    rw [Local.decides_loop _ site.bench bound shown readerSteps results site.indices before
      after _ (first.shown frame) (state.shown (start frame)) count sizedShown startsShown]
    have whole := (taken.map fun last => (before.length + 1,
      loopWire fields next keep start count frame transcript :: last.reverse ++
        first.shown frame))
    rw [Functor.map_map, map_eq_bind_pure_comp] at whole
    have exits : (before.length + 1, loopWire fields next keep start count frame transcript ::
        (state.shown (Interaction.iterateOutput (loopOutput next keep) count 0
          (frame, start frame) transcript).2).reverse ++ first.shown frame) =
        ((before ++ [loopWire fields next keep start count frame transcript]).length,
          (first.looped state).shown (loopNext next fields keep start count frame transcript)) := by
      simp only [Frame.looped, Frame.carried, loopNext, inFrame, List.length_append,
        List.length_cons, List.length_nil]
      rfl
    rw [exits] at whole
    refine whole.congr ?_
    change _ ↔ ∃ output, (Interaction.iterate (fun round =>
          (body round).observed (next round) keep)
          (loopOutput next keep) count 0).accepts (frame, start frame) transcript output ∧
        loopNext next fields keep start count frame transcript =
          (output, loopWire fields next keep start count frame transcript)
    refine ⟨fun accepted => ⟨_, accepted, rfl⟩, ?_⟩
    rintro ⟨output, accepted, -⟩
    exact Interaction.iterate_accepts _ _ count 0 _ transcript output accepted ▸ accepted

section Ends

variable (body : Nat → Part I Message (Before × State) Transcript Inner)
  (next : Nat → Before × State → Transcript → Inner)
  (fields : Nat → Before × State → Transcript → List (Val I.carrier))
  (keep : Inner → Before × State) (count : Nat) (frame : Before)
  (holds : Nat → State → List (Val I.carrier) → Prop)
  (keeps : ∀ round held items path transcript, round < count → holds round held items →
    ((body round).hearing (frame, held)).advance path = some (.done transcript) →
    ∃ after, keep (next round (frame, held) transcript) = (frame, after) ∧
      holds (round + 1) after (items ++ [.tuple (fields round (frame, held) transcript)]))

include keeps in
/-- What every end of the rounds from one on satisfies, with the items of the rounds before. -/
theorem rounds_ends : (left round : Nat) → (held : State) → (items : List (Val I.carrier)) →
    round + left = count → holds round held items →
    Hearing.InStep (fun transcript other => transcript = other ∧ ∃ last more,
        Interaction.iterateOutput (loopOutput next keep) left round (frame, held) transcript =
          (frame, last) ∧
        roundItems fields (loopOutput next keep) left round (frame, held) transcript = more ∧
        holds count last (items ++ more))
      ((Interaction.iterate (fun round => (body round).observed (next round) keep)
        (loopOutput next keep) left round).hearing (frame, held))
      ((Interaction.iterate (fun round => (body round).observed (next round) keep)
        (loopOutput next keep) left round).hearing (frame, held))
  | 0, round, held, items, total, invariant => .done ⟨rfl, held, [], rfl, rfl, by
      rw [List.append_nil, ← total]
      exact invariant⟩
  | left + 1, round, held, items, total, invariant => by
    refine Hearing.InStep.bind (Hearing.InStep.refl ((body round).hearing (frame, held))).reached
      ?_
    rintro heard _ ⟨rfl, path, -, reached⟩
    obtain ⟨after, kept, invariantNext⟩ :=
      keeps round held items path heard (by omega) invariant reached
    have kept' : loopOutput next keep round (frame, held) heard = (frame, after) := kept
    rw [kept']
    refine (rounds_ends left (round + 1) after _ (by omega) invariantNext).map ?_
    rintro later _ ⟨rfl, last, more, ended, wires, holdsLast⟩
    refine ⟨rfl, last, .tuple (fields round (frame, held) heard) :: more, ?_, ?_, ?_⟩
    · simpa only [Interaction.iterateOutput, kept'] using ended
    · simp only [roundItems, kept', wires]
    · simpa using holdsLast

include keeps in
/-- **What a loop keeps of its rounds.** Where a condition of the rounds done, the state and the
items on the wire holds at the start and is kept along every round that a path reaches, every end
of the loop has a last state in the loop's frame and a sequence of items of which it holds. So a
later decision that asks a message of each round finds it kept, at the handle in the sequence. -/
theorem loopPart_ends (start : Before → State) (starts : holds 0 (start frame) []) :
    Hearing.InStep (fun transcript other => transcript = other ∧ ∃ last items,
        loopNext next fields keep start count frame transcript =
          ((frame, last), .sequence items.toArray) ∧ holds count last items)
      ((loopPart body next fields keep start count).hearing frame)
      ((loopPart body next fields keep start count).hearing frame) := by
  refine (rounds_ends body next fields keep count frame holds keeps count 0 (start frame) []
    (by omega) starts).weaken ?_
  rintro transcript _ ⟨rfl, last, more, ended, wires, holdsLast⟩
  exact ⟨rfl, last, more, by simp only [loopNext, loopWire, ended, wires], by simpa using holdsLast⟩

end Ends

end

end Demonstrandum.Source
