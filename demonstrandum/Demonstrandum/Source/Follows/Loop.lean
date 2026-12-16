module

public import Demonstrandum.Source.Follows.Call
public import Demonstrandum.Theory.Compose.Iterate

/-!
# A loop that follows the rounds of its body

A loop that reads no sequence is one step. The group runs the body's steps a round after
another, the carried values passed on, and puts the sequence of the rounds' fields on the wire;
the reader takes that sequence and reads a round's fields at each round.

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

variable {v : Vocabulary} {I : Interpretation v} {Message Before State Transcript Inner : Type}

/-- **Where a round stands**: the site of the loop with the rounds done and the rounds after
before the naturals in scope. -/
def Site.atRound (site : Site I Message) (count round : Nat) : Site I Message :=
  { site with indices := round :: (count - round - 1) :: site.indices }

/-- **The frame of a round**: the carried values of a state, the last first, before what the
loop's frame holds. -/
def Frame.carried (first : Frame I Before) (state : Frame I State) :
    Frame I (Before × State) where
  live held := (state.live held.2).reverse ++ first.live held.1
  shown held := (state.shown held.2).reverse ++ first.shown held.1

/-- **The frame after a loop**: the sequence of the rounds' fields before the frame of a round
at the last state. -/
def Frame.looped (first : Frame I Before) (state : Frame I State) :
    Frame I ((Before × State) × Val I.carrier) where
  live after := after.2 :: (first.carried state).live after.1
  shown after := after.2 :: (first.carried state).shown after.1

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

/-! ## The interpreter's loop a round after another -/

section Rounds

variable {m : Type → Type} [Monad m] {σ B : Type}

/-- The rounds of a body from a first one, the state passed on, with the list of their
values. -/
def roundsFrom (body : Nat → σ → m (σ × B)) : (rounds first : Nat) → σ → m (σ × List B)
  | 0, _, state => pure (state, [])
  | rounds + 1, first, state =>
    body first state >>= fun out =>
      (fun rest => (rest.1, out.2 :: rest.2)) <$> roundsFrom body rounds (first + 1) out.1

/-- The body at each round of a range, the state passed on, is the rounds from its first. -/
theorem mapM_range'_eq_roundsFrom [LawfulMonad m] (body : Nat → σ → m (σ × B)) :
    (rounds first : Nat) → (state : σ) →
    Prod.swap <$> ((List.range' first rounds).mapM fun round =>
        (StateT.mk fun state => Prod.swap <$> body round state : StateT σ m B)).run state =
      roundsFrom body rounds first state
  | 0, _, _ => by simp [roundsFrom]
  | rounds + 1, first, state => by
    have ih := fun next => mapM_range'_eq_roundsFrom body rounds (first + 1) next
    simp only [List.range'_succ, List.mapM_cons, StateT.run_bind, StateT.run_mk, map_bind,
      bind_map_left, roundsFrom, bind_pure_comp, StateT.run_map, Functor.map_map, ← ih]
    rfl

/-- The interpreter's loop is the rounds from zero, its values as a list. -/
theorem rounds_eq_roundsFrom [LawfulMonad m] (count : Nat) (body : Nat → σ → m (σ × B))
    (initial : σ) :
    (fun result => (result.1, List.ofFn result.2)) <$>
        rounds count (ι := fun _ => B) (fun round state => body round.val state) initial =
      roundsFrom body count 0 initial := by
  rw [rounds_eq_mapM, mapM_range'_eq_roundsFrom]

/-- A map of monads commutes with the rounds from a first one. -/
theorem roundsFrom_map {n : Type → Type} [Monad n] [LawfulMonad m] [LawfulMonad n]
    (φ : ∀ {α : Type}, m α → n α) (φ_pure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
    (φ_bind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a => φ (f a))
    (body : Nat → σ → m (σ × B)) : (rounds first : Nat) → (state : σ) →
    φ (roundsFrom body rounds first state) =
      roundsFrom (fun round state => φ (body round state)) rounds first state
  | 0, _, _ => φ_pure _
  | rounds + 1, first, state => by
    simp only [roundsFrom, φ_bind, map_eq_bind_pure_comp, Function.comp_apply, φ_pure,
      roundsFrom_map φ φ_pure φ_bind body rounds (first + 1)]
    rfl

end Rounds

variable {v : Vocabulary} {I : Interpretation v} {Message Before State Transcript Inner : Type}

/-- What the group does at one round of a loop that reads no sequence, of the tuple of the
carried values: the body's steps at the round's indices, and then the tuple of the next carried
values and the tuple of the round's fields. -/
def groupRound (place : LocalPlace I) (steps : List Local) (positions : List Nat) (width : Nat)
    (indices : List Nat) (held : List (Val I.carrier)) (count round : Nat)
    (state : Val I.carrier) : Process I (Val I.carrier × Val I.carrier) :=
  (orEnd (partsOf width state) >>= fun current =>
      Local.runs place steps (round :: (count - round - 1) :: indices)
          (current.reverse ++ ([] : List (Val I.carrier)).reverse ++ held) >>= fun inner =>
        (fun next => Val.tuple [.tuple next, .tuple inner.2]) <$>
          orEnd (inScope (valuesAt inner.1 positions))) >>= fun
    | .tuple [next, item] => pure (next, item)
    | _ => exit .fault

theorem ok_bind {ε α β : Type} (value : α) (next : α → Except ε β) :
    (Except.ok value >>= next) = next value := rfl

/-- **The run of a loop that reads no sequence** is the rounds of the group from zero, and then
the sequence of their fields before the last carried values. -/
theorem Local.run_loop (place : LocalPlace I) (bound : Size) (carried : List (Ty × Nat))
    (steps : List Local) (positions : List Nat) (indices : List Nat)
    (held initial : List (Val I.carrier)) (count : Nat)
    (sizedHere : sized place.naturals indices bound = .ok count)
    (found : valuesAt held (carried.map (·.2)) = some initial) :
    Local.run place (.loop bound carried [] (.mk steps positions)) indices held =
      roundsFrom (groupRound place steps positions carried.length indices held count) count 0
          (.tuple initial) >>= fun out =>
        orEnd (do
          let finals ← partsOf carried.length out.1
          pure (.sequence out.2.toArray :: finals.reverse ++ held,
            [.sequence out.2.toArray])) := by
  have start : (pure (Val.tuple initial, count, ([] : List (Val I.carrier))) :
      Except Ending (Val I.carrier × Nat × List (Val I.carrier))) =
        .ok (Val.tuple initial, count, []) := rfl
  rw [← rounds_eq_roundsFrom]
  simp only [Local.run, found, inScope, orEnd, pure_bind, loopMeaning, List.map_nil, valuesAt,
    List.getElem?_cons_zero, sizedHere, ok_bind, start, bind_map_left]
  refine congrArg₂ (· >>= ·) ?_ (funext fun result => ?_)
  · refine congrArg (fun body => rounds count (ι := fun _ => Val I.carrier) body
      (Val.tuple initial)) (funext fun index => funext fun state => ?_)
    have items : itemsAt ([] : List (Val I.carrier)) index.val = some [] := rfl
    simp only [items, groupRound, inScope, orEnd]
    refine bind_congr fun x => ?_
    split
    · rfl
    · rename_i other
      split
      · exact absurd rfl (other _ _)
      · rfl
  · simp
    rfl

/-- The hearing of a round of the group at carried values: the hearing of the body's steps
before the loop's values, and then the next carried values with the round's fields. -/
theorem groupRound_hearing (read : Reader I Message) (place : LocalPlace I) (steps : List Local)
    (positions indices : List Nat) (held : List (Val I.carrier)) (count round : Nat)
    (current : List (Val I.carrier)) :
    hearingOfBy I read (groupRound place steps positions current.length indices held count
        round (.tuple current)) =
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
def readerRound (bench : Bench I) (steps : List Local) (results : List Nat) (indices : List Nat)
    (values : List (Val I.carrier)) (count : Nat) (sequence : Val I.carrier) (round : Nat)
    (state : List (Val I.carrier)) : Process I (List (Val I.carrier) × Unit) :=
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
theorem Local.decides_loop (answers : QueryImpl (Asks I) Id) (bench : Bench I) (bound : Size)
    (shown : List (Ty × Nat)) (steps : List Local) (results indices : List Nat)
    (before after : List (Val I.carrier)) (sequence : Val I.carrier)
    (values initial : List (Val I.carrier)) (count : Nat)
    (sizedHere : sized bench.naturals indices bound = .ok count)
    (found : valuesAt values (shown.map (·.2)) = some initial) :
    answeredBy I answers (Local.decides bench (.loop bound shown [] (.mk steps results)) indices
        (.tuple (before ++ [sequence] ++ after)) before.length values) =
      (roundsFrom (fun round state => answeredBy I answers
          (readerRound bench steps results indices values count sequence round state)) count 0
        initial).map fun out => (before.length + 1, sequence :: out.1.reverse ++ values) := by
  have unrolled := rounds_eq_roundsFrom (m := Option) count (fun round state =>
    answeredBy I answers (readerRound bench steps results indices values count sequence round
      state)) initial
  rw [← unrolled]
  simp only [Local.decides, entryAt_slice, pure_bind, sizedHere, at?, valuesAt, found, inScope,
    orEnd, answeredBy_bind]
  rw [rounds_map (fun {_} => answeredBy I answers) (fun _ => answeredBy_pure _)
    (fun x f => answeredBy_bind x f)]
  simp only [readerRound, at?, inScope, orEnd, answeredBy_pure, Option.map_eq_map,
    Option.map_map]
  rw [Option.map_eq_bind]
  rfl

/-! ## The rounds of the two folds -/

section Induction

variable (site : Site I Message) (first : Frame I Before) (state : Frame I State)
  (inner : Frame I Inner) (steps readerSteps : List Local) (positions results : List Nat)
  (count : Nat) (body : Nat → Part I Message (Before × State) Transcript Inner)
  (next : Nat → Before × State → Transcript → Inner)
  (fields : Nat → Before × State → Transcript → List (Val I.carrier))
  (keep : Inner → Before × State) (holds : Nat → State → Prop) (frame : Before)

/-- What the reader has of rounds from a first one, each at the claim that the round before
gives: it takes the round's fields as the body's part accepts, its steps yield the carried
values of the next state, and the next claim is in the loop's frame. -/
def RoundsRead : (left round : Nat) → Before × State → Rounds Transcript left → Prop
  | 0, _, _, _ => True
  | left + 1, round, claim, transcript =>
    Reads (site.atRound count round) readerSteps ((first.carried state).shown claim)
        (fields round claim transcript.1) (inner.shown (next round claim transcript.1))
        ((body round).accepts claim transcript.1 (next round claim transcript.1)) ∧
      valuesAt (inner.shown (next round claim transcript.1)) results =
        some (state.shown (loopOutput next keep round claim transcript.1).2) ∧
      (loopOutput next keep round claim transcript.1).1 = claim.1 ∧
      RoundsRead left (round + 1) (loopOutput next keep round claim transcript.1) transcript.2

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
      holds (round + 1) after)

include wide follows keeps in
/-- **The rounds of the group are in step with the rounds of the body's part**: at each end,
the group holds the carried values of the last state and the rounds' fields, the last claim is
in the loop's frame, and the reader has the rounds. -/
theorem rounds_inStep : (left round : Nat) → (held : State) → round + left = count →
    holds round held → (state.live held).length = width →
    Hearing.InStep (fun out transcript =>
        out.1 = .tuple (state.live (Interaction.iterateOutput (loopOutput next keep) left round
          (frame, held) transcript).2) ∧
        (Interaction.iterateOutput (loopOutput next keep) left round (frame, held)
          transcript).1 = frame ∧
        out.2 = roundItems fields (loopOutput next keep) left round (frame, held) transcript ∧
        RoundsRead site first state inner readerSteps results count body next fields keep left
          round (frame, held) transcript ∧
        (state.live (Interaction.iterateOutput (loopOutput next keep) left round (frame, held)
          transcript).2).length = width)
      (roundsFrom (fun round value => hearingOfBy I site.read (groupRound site.place steps
        positions width site.indices (first.live frame) count round value)) left round
        (.tuple (state.live held)))
      ((Interaction.iterate (fun round => (body round).observed (next round) keep)
        (loopOutput next keep) left round).hearing (frame, held))
  | 0, _, _, _, _, lengthEq => .done ⟨rfl, rfl, rfl, trivial, lengthEq⟩
  | left + 1, round, held, total, invariant, lengthEq => by
    have followed := (follows round held (by omega) invariant).reached
    change Hearing.InStep _
      ((hearingOfBy I site.read (groupRound site.place steps positions width site.indices
        (first.live frame) count round (.tuple (state.live held)))).bind fun out =>
          Hearing.bind (roundsFrom (fun round value => hearingOfBy I site.read (groupRound
            site.place steps positions width site.indices (first.live frame) count round value))
            left (round + 1) out.1) fun rest => .done (rest.1, out.2 :: rest.2))
      (((body round).hearing (frame, held)).bind fun heard =>
        ((Interaction.iterate (fun round => (body round).observed (next round) keep)
          (loopOutput next keep) left (round + 1)).hearing
            (loopOutput next keep round (frame, held) heard)).map fun later => (heard, later))
    have heard := groupRound_hearing site.read site.place steps positions site.indices
      (first.live frame) count round (state.live held)
    rw [lengthEq] at heard
    rw [heard, Hearing.bind_assoc]
    refine Hearing.InStep.bind followed ?_
    rintro ended transcript ⟨⟨rfl, reads⟩, path, -, reached⟩
    obtain ⟨after, kept, liveNext, shownNext, invariantNext⟩ :=
      keeps round held path transcript (by omega) invariant reached
    have kept' : loopOutput next keep round (frame, held) transcript = (frame, after) := kept
    have lengthNext : (state.live after).length = width := by
      rw [valuesAt_length _ _ _ liveNext, wide]
    simp only [liveNext, Hearing.bind, kept', Hearing.map_eq_bind]
    refine (rounds_inStep left (round + 1) after (by omega) invariantNext lengthNext).bind ?_
    rintro out later ⟨last, inFrame, items, read, wideLast⟩
    refine .done ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Interaction.iterateOutput, kept'] using last
    · simpa only [Interaction.iterateOutput, kept'] using inFrame
    · simp only [roundItems, kept', items]
    · exact ⟨reads, by rw [kept']; exact shownNext, by rw [kept'], by rw [kept']; exact read⟩
    · simpa only [Interaction.iterateOutput, kept'] using wideLast

/-- **The rounds of the reader accept as the rounds of the body's part**, on the sequence of
the rounds' fields: from a round on, at the items of the rounds from it, they end with carried
values exactly where the rounds from it accept, and with those of the last state. -/
theorem rounds_read (all : List (Val I.carrier)) : (left round : Nat) → (held : State) →
    (transcript : Rounds Transcript left) → (pre : List (Val I.carrier)) → pre.length = round →
    all = pre ++ roundItems fields (loopOutput next keep) left round (frame, held) transcript →
    RoundsRead site first state inner readerSteps results count body next fields keep left round
      (frame, held) transcript →
    ∀ final,
      (roundsFrom (fun round shownState => answeredBy I site.answers (readerRound site.bench
          readerSteps results site.indices (first.shown frame) count (.sequence all.toArray)
          round shownState)) left round (state.shown held)).map (·.1) = some final ↔
        (Interaction.iterate (fun round => (body round).observed (next round) keep)
            (loopOutput next keep) left round).accepts (frame, held) transcript
          (Interaction.iterateOutput (loopOutput next keep) left round (frame, held)
            transcript) ∧
        final = state.shown (Interaction.iterateOutput (loopOutput next keep) left round
          (frame, held) transcript).2
  | 0, _, held, _, _, _, _, _ => fun final => by
    constructor
    · intro same
      cases same
      exact ⟨rfl, rfl⟩
    · rintro ⟨-, rfl⟩
      rfl
  | left + 1, round, held, transcript, pre, lengthPre, whole, read => fun final => by
    obtain ⟨reads, shownNext, inFrame, rest⟩ := read
    obtain ⟨after, kept⟩ : ∃ after,
        loopOutput next keep round (frame, held) transcript.1 = (frame, after) :=
      ⟨(loopOutput next keep round (frame, held) transcript.1).2, Prod.ext inFrame rfl⟩
    rw [kept] at shownNext rest
    have item : all.toArray[round]? = some (.tuple (fields round (frame, held) transcript.1)) := by
      simp [whole, roundItems, ← lengthPre]
    have judged : ∀ result, answeredBy I site.answers (Local.decidesAll site.bench readerSteps
        (round :: (count - round - 1) :: site.indices)
        (.tuple (fields round (frame, held) transcript.1)) 0
        ((state.shown held).reverse ++ first.shown frame)) = some result ↔
        (body round).accepts (frame, held) transcript.1 (next round (frame, held) transcript.1) ∧
          result = ((fields round (frame, held) transcript.1).length,
            inner.shown (next round (frame, held) transcript.1)) := fun result => by
      have taken := reads [] [] result
      simp only [List.nil_append, List.append_nil, List.length_nil] at taken
      exact taken
    have ih := rounds_read all left (round + 1) after transcript.2
      (pre ++ [.tuple (fields round (frame, held) transcript.1)]) (by simp [lengthPre])
      (by rw [whole]; simp [roundItems, kept]) rest final
    change _ ↔ (((body round).accepts (frame, held) transcript.1
            (next round (frame, held) transcript.1) ∧
          loopOutput next keep round (frame, held) transcript.1 =
            keep (next round (frame, held) transcript.1)) ∧
        (Interaction.iterate (fun round => (body round).observed (next round) keep)
            (loopOutput next keep) left (round + 1)).accepts
          (loopOutput next keep round (frame, held) transcript.1) transcript.2
          (Interaction.iterateOutput (loopOutput next keep) left (round + 1)
            (loopOutput next keep round (frame, held) transcript.1) transcript.2)) ∧
      final = state.shown (Interaction.iterateOutput (loopOutput next keep) left (round + 1)
        (loopOutput next keep round (frame, held) transcript.1) transcript.2).2
    rw [kept, and_assoc, ← ih]
    have last : [Val.tuple (fields round (frame, held) transcript.1)].getLastD
        (.tuple [] : Val I.carrier) = .tuple (fields round (frame, held) transcript.1) := rfl
    have none : [(Val.tuple (fields round (frame, held) transcript.1) : Val I.carrier)].dropLast =
        [] := rfl
    simp only [roundsFrom, readerRound, itemsAt, List.nil_append, List.mapM_cons, List.mapM_nil,
      item, Option.pure_def, Option.bind_eq_bind, Option.bind_some, last, none,
      List.reverse_nil, List.append_nil, answeredBy_bind]
    cases decided : answeredBy I site.answers (Local.decidesAll site.bench readerSteps
        (round :: (count - round - 1) :: site.indices)
        (.tuple (fields round (frame, held) transcript.1)) 0
        ((state.shown held).reverse ++ first.shown frame)) with
    | none =>
      refine ⟨fun found => (by cases found), fun ⟨⟨accepted, _⟩, _⟩ => ?_⟩
      have := (judged _).mpr ⟨accepted, rfl⟩
      rw [decided] at this
      cases this
    | some result =>
      obtain ⟨accepted, rfl⟩ := (judged result).mp decided
      simp only [Option.bind_some, at?, shownNext, inScope, orEnd, answeredBy_map,
        answeredBy_pure, Option.map_eq_map, Option.map_some, Option.map_map]
      refine ⟨fun found => ⟨⟨accepted, kept.symm⟩, ?_⟩, fun found => ?_⟩
      · rw [← found]
        cases roundsFrom (m := Option) _ left (round + 1) (state.shown after) <;> rfl
      · rw [← found.2]
        cases roundsFrom (m := Option) _ left (round + 1) (state.shown after) <;> rfl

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
invariant whose carried values the body's two folds yield. -/
theorem FollowsAt.loop (site : Site I Message) (first : Frame I Before) (state : Frame I State)
    (inner : Frame I Inner) (bound : Size) (carried shown : List (Ty × Nat))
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
  simp only [Local.runs, Local.run_loop site.place bound carried steps positions site.indices
    (first.live frame) (state.live (start frame)) count sizedLive startsLive, bind_assoc,
    hearingOfBy_bind]
  rw [roundsFrom_map (fun {_} => hearingOfBy I site.read) (fun _ => rfl)
    (fun x f => hearingOfBy_bind site.read x f)]
  change Hearing.InStep _ _ ((Interaction.iterate (fun round =>
    (body round).observed (next round) keep) (loopOutput next keep) count 0).hearing
      (frame, start frame))
  rw [← Hearing.bind_done ((Interaction.iterate (fun round =>
    (body round).observed (next round) keep) (loopOutput next keep) count 0).hearing
      (frame, start frame))]
  refine inStep.bind ?_
  rintro ⟨last, items⟩ transcript ⟨rfl, inFrame, rfl, read, wideLast⟩
  have unpack := partsOf_all (I := I) (state.live (Interaction.iterateOutput
    (loopOutput next keep) count 0 (frame, start frame) transcript).2)
  rw [wideLast] at unpack
  simp only [unpack, ok_bind, orEnd, hearingOfBy_pure, map_pure]
  refine .done ⟨?_, ?_⟩
  · simp only [Frame.looped, Frame.carried, loopNext, loopWire, inFrame, List.append_nil]
    rfl
  · intro before after result
    have taken : ∀ final, (roundsFrom (fun round shownState => answeredBy I site.answers
        (readerRound site.bench readerSteps results site.indices (first.shown frame) count
          (loopWire fields next keep start count frame transcript) round shownState)) count 0
        (state.shown (start frame))).map (·.1) = some final ↔ _ :=
      fun final => rounds_read site first state inner readerSteps results count body next fields
        keep frame (roundItems fields (loopOutput next keep) count 0 (frame, start frame)
          transcript) count 0 (start frame) transcript [] rfl rfl read final
    change answeredBy I site.answers (Local.decides site.bench
        (.loop bound shown [] (.mk readerSteps results)) site.indices
        (.tuple (before ++ [loopWire fields next keep start count frame transcript] ++ after))
        before.length (first.shown frame) >>= fun ended =>
          pure (ended.1, ended.2)) = some result ↔ _
    rw [answeredBy_bind, Local.decides_loop site.answers site.bench bound shown readerSteps
      results site.indices before after _ (first.shown frame) (state.shown (start frame)) count
      sizedShown startsShown]
    change Option.bind (Option.map _ (roundsFrom (m := Option) _ count 0
        (state.shown (start frame)))) _ = some result ↔
      (∃ output, (Interaction.iterate (fun round => (body round).observed (next round) keep)
          (loopOutput next keep) count 0).accepts (frame, start frame) transcript output ∧
        loopNext next fields keep start count frame transcript =
          (output, loopWire fields next keep start count frame transcript)) ∧ _
    cases ended : roundsFrom (m := Option) _ count 0 (state.shown (start frame)) with
    | none =>
      refine ⟨fun found => (by cases found), fun ⟨⟨output, accepted, _⟩, _⟩ => ?_⟩
      have same := Interaction.iterate_accepts _ _ count 0 _ transcript output accepted
      have reached := (taken _).mpr ⟨same ▸ accepted, rfl⟩
      rw [ended] at reached
      cases reached
    | some out =>
      have reached := (taken out.1).mp (by rw [ended]; rfl)
      simp only [Option.map_some, Option.bind_some, answeredBy_pure, Option.some.injEq]
      constructor
      · rintro rfl
        refine ⟨⟨_, reached.1, rfl⟩, ?_⟩
        simp only [Frame.looped, Frame.carried, loopNext, inFrame, reached.2,
          List.length_append, List.length_cons, List.length_nil]
        rfl
      · rintro ⟨-, rfl⟩
        simp only [Frame.looped, Frame.carried, loopNext, inFrame, reached.2,
          List.length_append, List.length_cons, List.length_nil]
        rfl

end

end Demonstrandum.Source
