module

public import Demonstrandum.Source.Erasure

/-!
# A loop is the iteration of its body's block

A loop of a description is one step of the hearer and one step of the decision (`Block.loop`).
The hearer hears the body at each round from the values that it holds before the loop, and binds
the sequence of the rounds' transcripts; the decision decides the body at each round from the
values carried, the items of the round of the sequences that it reads and the values before the
loop, the round's transcript the round's item of that sequence, and carries the values at the
body's results to the next round.

So each round starts from its own frame (`Frame.round`): the hearer's values before the loop,
and in front of the decision's values before the loop the round's items and the values carried,
the latest first. A round (`Block.round`) is the body's block carried in that frame, followed by
the choice of the values carried after it (`Block.carry`); the rounds are the iteration of the
rounds (`Demonstrandum.Interaction.iterate`) from the values that the decision carries into the
loop, and the frame after them holds the sequence of the rounds' transcripts in front of the
hearer's values, and in front of the decision's values that sequence and the last values carried
(`Block.rounds`). The same is stated of any body between frames whose output function reads the
frame after it (`Block.roundOf`, `Block.roundsOf`), the body's block the case of the loop; the
rounds of another body that agrees with the body's block are in
`Demonstrandum.Source.LoopRounds`.

**The law of a loop** (`Block.loop_agreeAt`): the block of a loop agrees, at a frame, with the
rounds, where the hearer and the decision count the same rounds, and the decision holds at the
frame the values carried into the loop and the sequences that it reads, each with an item at
every round. Its hearing is the rounds' at every frame, the sequence bound for the rounds'
transcripts (`Block.loop_hearing`), and where the hearer counts its rounds the hearing of the
loop is in step with the rounds whatever the decision holds (`Block.loop_inStep`). Without the
condition the two do not agree: at a frame whose decision does not hold the value carried, a
loop of no round decides nothing while its rounds accept (`loop_not_agreeAt_uncarried` in the
tests), and so where it does not hold the sequence read or the sequence has fewer items than
the rounds; where the hearer and the decision count different rounds, the two carry the bits of
different rounds (`loop_not_agreeAt_counts`); and rounds that are the body's block in sequence, each from the frame after the one
before, hear a round from what the round before heard and keep every round's values
(`iterated_not_agreeAt` in the tests). A count of zero is a case of the law: no round, and the
values carried into the loop are the last.

What the condition asks of a frame is read off the description's projections as for a call:
where a frame is coherent at the erasure's renaming, the frame of each round is coherent at the
renaming that the erasure gives the loop's body (`Frame.Coherent.round`), and the frame after the
rounds is coherent at the renaming that it gives after the loop, where the body carries as many
values as the loop starts with (`Frame.Coherent.afterRounds`).
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/-! ## The rounds of a loop -/

/-- **A loop of a block**: the hearer's loop of the body's steps of the hearer, and the
decision's loop of the body's steps of the decision, with the values that it carries, the
sequences that it reads and the body's results. -/
def Block.loop (bound : Size) (carried : List (Ty × Nat)) (over : List Nat) (body : Block)
    (results : List Nat) : Block :=
  ⟨[.loop bound body.hears], [.loop bound carried over (.mk body.decides results)]⟩

/-- The items at a round of the sequences that a loop reads, read off the decision's values
before the loop; none where one is out of scope or has no item there. -/
def Frame.roundItems {carrier : Key → Type} (over : List Nat) (round : Nat) (frame : Frame carrier) :
    List (Val carrier) :=
  ((valuesAt frame.decision over).bind fun read => itemsAt read round).getD []

/-- **The frame of a round**, from the frame before the loop and the values carried: the
hearer's values before the loop, and in front of the decision's values before the loop the
round's items and the values carried, the latest first. -/
def Frame.round {carrier : Key → Type} (over : List Nat) (round : Nat)
    (start : Frame carrier × List (Val carrier)) : Frame carrier :=
  ⟨start.1.hearer, start.2.reverse ++ (Frame.roundItems over round start.1).reverse ++
    start.1.decision⟩

/-- The sequence that a loop binds, of the transcripts of its rounds: each round's entries in a
tuple. -/
def Block.sequenceOf {carrier : Key → Type} (heard : List (List (Val carrier) × Unit)) :
    Val carrier :=
  .sequence (heard.map fun one => .tuple one.1).toArray

variable {v : Vocabulary} {I : Interpretation v} {Message : Type}

variable (I) in
/-- **Choosing the values carried after a round**: nothing heard; it accepts the frame before the
loop with the values of the frame after the body at the body's results. -/
def Block.carry (results : List Nat) :
    Interaction Message (CoinTypeOf v) (CoinOf I) (Frame I.carrier × Frame I.carrier) Unit
      (Frame I.carrier × List (Val I.carrier)) where
  hearing _ := .done ()
  accepts ended _ next := next.1 = ended.1 ∧ valuesAt ended.2.decision results = some next.2

section Rounds

variable (I) (place : Place I Message) (bench : Bench I) (answers : QueryImpl (Asks I) Id)
  (indices : List Nat) (count : Nat) (over : List Nat) (body : Block) (results : List Nat)

/-- The indices of a round of a loop of a number of rounds: the round, the rounds after it, then
the indices of the rounds that the loop is in. -/
def Block.roundIndices (round : Nat) : List Nat :=
  round :: (count - round - 1) :: indices

/-- **A round of a loop of a body between frames**: the body carried in the round's frame, the
frame before the loop kept beside the frame after the body that a function reads off its
transcript, and then the values carried after it chosen. -/
def Block.roundOf {Transcript : Type} (round : Nat)
    (inner : Interaction Message (CoinTypeOf v) (CoinOf I) (Frame I.carrier) Transcript
      (Frame I.carrier))
    (innerAfter : Frame I.carrier → Transcript → Frame I.carrier) :
    Interaction Message (CoinTypeOf v) (CoinOf I) (Frame I.carrier × List (Val I.carrier))
      (Transcript × Unit) (Frame I.carrier × List (Val I.carrier)) :=
  (inner.inFrame (Frame.round over round) fun start _ after => (start.1, after)).seq
    (fun start transcript => (start.1, innerAfter (Frame.round over round start) transcript))
    (Block.carry I results)

/-- **A round of a loop**: the body's block carried in the round's frame, the frame before the
loop kept beside the frame after the body, and then the values carried after it chosen. -/
def Block.round (round : Nat) :
    Interaction Message (CoinTypeOf v) (CoinOf I) (Frame I.carrier × List (Val I.carrier))
      (List (Val I.carrier) × Unit) (Frame I.carrier × List (Val I.carrier)) :=
  Block.roundOf I over results round
    (Block.interaction I place bench answers (Block.roundIndices indices count round) body)
    (Block.after I bench answers (Block.roundIndices indices count round) body)

/-- What the decision of a round gives: the values at the body's results of the values that the
body's decision gives at the round's frame; none where it gives none or one is out of scope. -/
def Block.roundStep (round : Nat) (start : Frame I.carrier × List (Val I.carrier))
    (entries : List (Val I.carrier)) : Option (List (Val I.carrier)) :=
  (answeredBy I answers (Local.decidesAll bench body.decides
      (Block.roundIndices indices count round) (.tuple entries) 0
      (Frame.round over round start).decision)).bind fun after => valuesAt after.2 results

/-- The values carried after a round, read off the frame before the loop and the frame after
the body: the frame before beside the values at the body's results, none where one is out of
scope. -/
def Block.carryOutput (ended : Frame I.carrier × Frame I.carrier) (_ : Unit) :
    Frame I.carrier × List (Val I.carrier) :=
  (ended.1, (valuesAt ended.2.decision results).getD [])

/-- The output of a round of a body between frames: the values carried after it, read off the
frame after the body that a function reads off the body's transcript. -/
def Block.roundOutputOf {Transcript : Type} (round : Nat)
    (innerAfter : Frame I.carrier → Transcript → Frame I.carrier)
    (start : Frame I.carrier × List (Val I.carrier)) (heard : Transcript × Unit) :
    Frame I.carrier × List (Val I.carrier) :=
  Block.carryOutput I results (start.1, innerAfter (Frame.round over round start) heard.1) heard.2

/-- The output of a round: the frame before the loop, and the values carried after the round, or
none where the round gives none. -/
def Block.roundOutput (round : Nat) : Frame I.carrier × List (Val I.carrier) →
    List (Val I.carrier) × Unit → Frame I.carrier × List (Val I.carrier) :=
  Block.roundOutputOf I over results round
    (Block.after I bench answers (Block.roundIndices indices count round) body)

/-- The frame after the rounds: the sequence of the rounds' transcripts in front of the hearer's
values, and in front of the decision's values that sequence and the last values carried, the
latest first. -/
def Block.afterRounds (frame : Frame I.carrier)
    (heard : Rounds (List (Val I.carrier) × Unit) count)
    (last : Frame I.carrier × List (Val I.carrier)) : Frame I.carrier :=
  ⟨Block.sequenceOf (Rounds.toList count heard) :: frame.hearer,
    Block.sequenceOf (Rounds.toList count heard) :: last.2.reverse ++ frame.decision⟩

/-- **The rounds of a loop of a body between frames**, at a frame: the iteration of the rounds of
the body from the frame and the values that the decision carries into the loop, and the frame
after them, with the entries of each round read off the rounds' transcripts. -/
def Block.roundsOf {Transcript : Type} (carried : List (Ty × Nat))
    (inner : Nat → Interaction Message (CoinTypeOf v) (CoinOf I) (Frame I.carrier) Transcript
      (Frame I.carrier))
    (innerAfter : Nat → Frame I.carrier → Transcript → Frame I.carrier)
    (entriesOf : Rounds (Transcript × Unit) count → Rounds (List (Val I.carrier) × Unit) count) :
    Interaction Message (CoinTypeOf v) (CoinOf I) (Frame I.carrier)
      (Rounds (Transcript × Unit) count) (Frame I.carrier) :=
  (Interaction.iterate (fun round => Block.roundOf I over results round (inner round)
        (innerAfter round))
      (fun round => Block.roundOutputOf I over results round (innerAfter round)) count 0).inFrame
    (fun frame => (frame, (valuesAt frame.decision (carried.map (·.2))).getD []))
    fun frame heard => Block.afterRounds I count frame (entriesOf heard)

/-- **The rounds of a loop**, at a frame: the iteration of the rounds from the frame and the
values that the decision carries into the loop, and the frame after them. -/
def Block.rounds (carried : List (Ty × Nat)) :
    Interaction Message (CoinTypeOf v) (CoinOf I) (Frame I.carrier)
      (Rounds (List (Val I.carrier) × Unit) count) (Frame I.carrier) :=
  Block.roundsOf I count over results carried
    (fun round => Block.interaction I place bench answers (Block.roundIndices indices count round)
      body)
    (fun round => Block.after I bench answers (Block.roundIndices indices count round) body) id

/-- The rounds of a loop are the iteration of its rounds, each the body's block carried in the
round's frame. -/
theorem Block.rounds_eq (carried : List (Ty × Nat)) :
    Block.rounds I place bench answers indices count over body results carried =
      (Interaction.iterate (Block.round I place bench answers indices count over body results)
          (Block.roundOutput I bench answers indices count over body results) count 0).inFrame
        (fun frame => (frame, (valuesAt frame.decision (carried.map (·.2))).getD []))
        (Block.afterRounds I count) :=
  rfl

end Rounds

/-! ## The hearing -/

/-- The same computation of each item of a list, run in a state monad of no state: the values
of the computations, with no state. -/
theorem mapM_stateless {m : Type → Type} [Monad m] [LawfulMonad m] {B : Type}
    (step : Nat → m B) : (items : List Nat) →
      (items.mapM fun item => (StateT.mk fun (_ : Unit) => (fun value => (value, ())) <$> step item :
        StateT Unit m B)).run () = (fun values => (values, ())) <$> items.mapM step
  | [] => by simp
  | _ :: rest => by
    simp only [List.mapM_cons, StateT.run_bind, StateT.run_mk, bind_map_left, map_bind]
    congr 1
    funext value
    rw [mapM_stateless step rest, bind_map_left]
    simp

/-- A computation of each item of a list with its value through a function: the values of the
computations through the function. -/
theorem mapM_map_each {m : Type → Type} [Monad m] [LawfulMonad m] {A B : Type} (change : A → B)
    (step : Nat → m A) : (items : List Nat) →
      items.mapM (fun item => change <$> step item) = List.map change <$> items.mapM step
  | [] => by simp
  | _ :: rest => by
    simp only [List.mapM_cons, mapM_map_each change step rest, bind_map_left, map_bind,
      map_pure, List.map_cons]

section Hearing

variable (place : Place I Message) (bench : Bench I) (answers : QueryImpl (Asks I) Id)
  (indices : List Nat) {count : Nat} {over : List Nat} {body : Block} {results : List Nat}
  {carried : List (Ty × Nat)}

/-- The hearing of a round at its frame: the body's hearer from the hearer's values before the
loop, whatever the decision holds and whatever is carried. -/
theorem Block.round_hearing (round : Nat) (start : Frame I.carrier × List (Val I.carrier)) :
    (Block.round I place bench answers indices count over body results round).hearing start =
      (fun after => ((after.take body.hears.length).reverse, ())) <$>
        Hears.hearings place body.hears (Block.roundIndices indices count round) start.1.hearer := by
  simp only [Block.round, Block.roundOf, Interaction.seq, Interaction.inFrame, Block.interaction,
    Frame.round, Block.carry, Hearing.map_eq_bind, Hearing.bind_assoc]
  rfl

/-- **The hearing of a loop** is the rounds', the sequence bound for the rounds' transcripts,
where the hearer counts the rounds. -/
theorem Block.loop_hearing {bound : Size}
    (counted : sized place.naturals indices bound = .ok count) (frame : Frame I.carrier) :
    (Block.interaction I place bench answers indices
        (Block.loop bound carried over body results)).hearing frame =
      ((Block.rounds I place bench answers indices count over body results carried).hearing
        frame).map fun heard => [Block.sequenceOf (Rounds.toList count heard)] := by
  have toMap : ∀ {α β : Type} (change : α → β)
      (hearing : Hearing Message (CoinTypeOf v) (CoinOf I) α),
      hearing.map change = change <$> hearing :=
    fun change hearing => Hearing.map_eq_bind change hearing
  have listed := Interaction.iterate_hearing_by
    (body := Block.round I place bench answers indices count over body results)
    (output := Block.roundOutput I bench answers indices count over body results) Prod.fst
    (heard := fun round start => (Block.round I place bench answers indices count over body results
      round).hearing (start, [])) (fun _ _ => rfl) (fun _ _ _ => rfl) count 0
    (frame, (valuesAt frame.decision (carried.map (·.2))).getD [])
  simp only [Block.round_hearing] at listed
  rw [mapM_map_each] at listed
  have rounded := rounds_eq_mapM (m := Hearing Message (CoinTypeOf v) (CoinOf I)) count
    (fun round (_ : Unit) => (Hears.hearings place body.hears
      (round :: (count - round - 1) :: indices) frame.hearer).bind fun after =>
        Hearing.done ((), Val.tuple (after.take body.hears.length).reverse)) ()
  have perRound : (fun round : Nat => (StateT.mk fun (state : Unit) => Prod.swap <$>
      (Hears.hearings place body.hears (round :: (count - round - 1) :: indices)
        frame.hearer).bind (fun after =>
          Hearing.done ((), Val.tuple (after.take body.hears.length).reverse)) :
        StateT Unit (Hearing Message (CoinTypeOf v) (CoinOf I)) (Val I.carrier))) =
      fun round => StateT.mk fun (_ : Unit) => (fun value => (value, ())) <$>
        ((fun after => Val.tuple (after.take body.hears.length).reverse) <$>
          Hears.hearings place body.hears (round :: (count - round - 1) :: indices)
            frame.hearer) := by
    funext round
    congr 1
    funext state
    rw [Functor.map_map]
    exact Hearing.bind_assoc _ _ _
  rw [perRound, mapM_stateless, mapM_map_each] at rounded
  simp only [Block.interaction, Block.loop, Hears.hearings, Hears.hearingOne, counted,
    Hearing.bind_done, Block.rounds_eq, Interaction.inFrame, toMap]
  have reshaped : ∀ (rounds : Hearing Message (CoinTypeOf v) (CoinOf I)
      (Unit × ((_ : Fin count) → Val I.carrier))),
      (fun after => (List.take [Hears.loop bound body.hears].length after).reverse) <$>
        rounds.bind (fun result => Hearing.done (Val.sequence (Array.ofFn result.2) ::
          frame.hearer)) =
      (fun pair : Unit × List (Val I.carrier) => [Val.sequence pair.2.toArray]) <$>
        ((fun result => (result.1, List.ofFn result.2)) <$> rounds) := by
    intro rounds
    rw [Functor.map_map]
    change (rounds.bind _).bind _ = rounds.bind _
    rw [Hearing.bind_assoc]
    congr 1
    funext result
    simp only [List.toArray_ofFn]
    rfl
  rw [reshaped, rounded,
    ← Functor.map_map (Rounds.toList count) (fun list => [Block.sequenceOf list]), listed]
  simp only [Functor.map_map]
  congr 1
  funext list
  simp [Block.sequenceOf, Function.comp_def]

end Hearing

/-! ## The acceptance -/

/-- The values found at positions are as many as the positions. -/
theorem valuesAt_length {α : Type} {values : List α} :
    {positions : List Nat} → {found : List α} → valuesAt values positions = some found →
      found.length = positions.length
  | [], _, found => by cases found; rfl
  | position :: rest, found, given => by
    simp only [valuesAt] at given
    cases inside : values[position]? <;> cases others : valuesAt values rest <;>
      simp only [inside, others, reduceCtorEq, Option.some.injEq] at given
    subst given
    simp [valuesAt_length others]

/-- Values found by a computation of each item of a list that may find none are as many as the
items. -/
theorem mapM_option_length {α β : Type} (find : α → Option β) :
    {items : List α} → {found : List β} → items.mapM find = some found →
      found.length = items.length
  | [], _, given => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at given; subst given; rfl
  | item :: rest, found, given => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at given
    obtain ⟨_, _, others, more, rfl⟩ := given
    simp [mapM_option_length find more]

/-- The items at a position of sequences are as many as the sequences. -/
theorem itemsAt_length {carrier : Key → Type} {position : Nat} {sequences : List (Val carrier)}
    {items : List (Val carrier)} (found : itemsAt sequences position = some items) :
    items.length = sequences.length :=
  mapM_option_length _ found


/-- The fold of rounds whose step keeps a first part is the fold of the second parts at it, the
first kept. -/
theorem _root_.Demonstrandum.Rounds.fold_keeps {Kept State Transcript : Type}
    (step : Kept → Nat → State → Transcript → Option State) (kept : Kept) :
    (first : Nat) → (transcripts : List Transcript) → (state : State) →
      Rounds.fold (fun round (start : Kept × State) transcript =>
          (step start.1 round start.2 transcript).map (start.1, ·)) first transcripts
          (kept, state) =
        (Rounds.fold (step kept) first transcripts state).map (kept, ·)
  | _, [], _ => rfl
  | first, transcript :: rest, state => by
    simp only [Rounds.fold]
    cases step kept first state transcript with
    | none => rfl
    | some next => exact Rounds.fold_keeps step kept (first + 1) rest next

/-- The items at a round of the sequences that a loop reads, with the sequence that it binds
after them: the items of the sequences read, then the round's transcript. -/
theorem itemsAt_sequenceOf {carrier : Key → Type} (read : List (Val carrier))
    (heard : List (List (Val carrier) × Unit)) (round : Nat) (below : round < heard.length) :
    itemsAt (read ++ [Block.sequenceOf heard]) round =
      (itemsAt read round).map (· ++ [.tuple heard[round].1]) := by
  rcases found : itemsAt read round with _ | items
  all_goals simp only [itemsAt] at found ⊢
  all_goals simp [List.mapM_append, found, Block.sequenceOf, below]

section Acceptance

variable (place : Place I Message) (bench : Bench I) (answers : QueryImpl (Asks I) Id)
  (indices : List Nat) {count : Nat} {over : List Nat} {body : Block} {results : List Nat}
  {carried : List (Ty × Nat)}

/-- **What a round accepts**: the frame before the loop beside the values carried after the
round, where the round's decision gives them. -/
theorem Block.round_accepts (round : Nat) (start : Frame I.carrier × List (Val I.carrier))
    (heard : List (Val I.carrier) × Unit) (next : Frame I.carrier × List (Val I.carrier)) :
    (Block.round I place bench answers indices count over body results round).accepts start
        heard next ↔
      (Block.roundStep I bench answers indices count over body results round start
        heard.1).map (start.1, ·) = some next := by
  rcases next with ⟨kept, carriedAfter⟩
  simp only [Block.round, Block.roundOf, Interaction.seq, Interaction.inFrame, Block.carry,
    Block.interaction, Block.after, Block.roundStep, Prod.mk.injEq]
  cases found : answeredBy I answers (Local.decidesAll bench body.decides
    (Block.roundIndices indices count round) (.tuple heard.1) 0
    (Frame.round over round start).decision) with
  | none =>
    simp only [Option.map_none, Option.getD_none, Option.bind_none, reduceCtorEq, iff_false,
      not_and]
    rintro ⟨after, ⟨_, decided⟩, _⟩
    exact absurd decided (by simp)
  | some decided =>
    simp only [Option.map_some, Option.getD_some, Option.bind_some]
    constructor
    · rintro ⟨_, same, values⟩
      simp [same, values]
    · intro given
      cases values : valuesAt decided.2 results with
      | none => simp [values] at given
      | some found' =>
        simp only [values, Option.map_some, Option.some.injEq, Prod.mk.injEq] at given
        obtain ⟨rfl, rfl⟩ := given
        exact ⟨⟨_, ⟨rfl, rfl⟩, trivial, rfl⟩, rfl, rfl⟩

/-- **The decision of a loop, read as deciding**, on the sequence of the rounds' transcripts:
the fold of the rounds' decisions from the values carried into the loop, where the decision
counts the rounds and holds the values carried and the sequences that it reads, each with an
item at every round; it binds the sequence and the last values carried, the latest first. -/
theorem Block.loop_decides {bound : Size}
    (counted : sized bench.naturals indices bound = .ok count)
    {frame : Frame I.carrier} {initial read : List (Val I.carrier)}
    (carriedHeld : valuesAt frame.decision (carried.map (·.2)) = some initial)
    (overHeld : valuesAt frame.decision over = some read)
    (itemsHeld : ∀ round < count, (itemsAt read round).isSome)
    (heard : List (List (Val I.carrier) × Unit)) (length : heard.length = count) :
    answeredBy I answers (Local.decidesAll bench (Block.loop bound carried over body results).decides
        indices (.tuple [Block.sequenceOf heard]) 0 frame.decision) =
      (Rounds.fold (fun round state entries => Block.roundStep I bench answers indices count over
          body results round (frame, state) entries.1) 0 heard initial).map
        fun last => (1, Block.sequenceOf heard :: last.reverse ++ frame.decision) := by
  let sequence : Val I.carrier := Block.sequenceOf heard
  let step := fun round state (entries : List (Val I.carrier) × Unit) => Block.roundStep I bench
    answers indices count over body results round (frame, state) entries.1
  let roundOf : Nat → List (Val I.carrier) → Option (List (Val I.carrier) × Unit) :=
    fun round state => answeredBy I answers
      (match itemsAt (read ++ [sequence]) round with
      | some items => Local.decidesAll bench body.decides (round :: (count - round - 1) :: indices)
            (items.getLastD (.tuple [])) 0
            (state.reverse ++ items.dropLast.reverse ++ frame.decision) >>= fun after =>
          (fun next => (next, ())) <$> at? after.2 results
      | none => exit .fault)
  have perRound : ∀ round state, round < count →
      roundOf round state = (fun next => (next, ())) <$> step round state heard[round]! := by
    intro round state below
    obtain ⟨items, foundItems⟩ := Option.isSome_iff_exists.mp (itemsHeld round below)
    have roundItems : Frame.roundItems over round frame = items := by
      simp [Frame.roundItems, overHeld, foundItems]
    have atRound : heard[round]! = heard[round]'(length ▸ below) :=
      getElem!_pos heard round (length ▸ below)
    simp only [roundOf, step, sequence, itemsAt_sequenceOf read heard round (length ▸ below),
      foundItems, Option.map_some, List.dropLast_concat, Block.roundStep, Frame.round, roundItems,
      atRound, Block.roundIndices]
    rw [List.getLastD_eq_getLast?, List.getLast?_concat, Option.getD_some, answeredBy_bind]
    cases answeredBy I answers (Local.decidesAll bench body.decides
      (round :: (count - round - 1) :: indices) (Val.tuple heard[round].1) 0
      (state.reverse ++ items.reverse ++ frame.decision)) with
    | none => rfl
    | some after =>
      simp only [Option.bind_some, at?, answeredBy_map, answeredBy_orEnd_inScope]
  have folded : ∀ rounds first state, first + rounds = count →
      ((List.range' first rounds).mapM fun round =>
        (StateT.mk fun state => Prod.swap <$> roundOf round state :
          StateT (List (Val I.carrier)) Option Unit)).run state =
        (fun last => (List.replicate rounds (), last)) <$>
          Rounds.fold step first (heard.drop first) state := by
    intro rounds
    induction rounds with
    | zero =>
      intro first state counts
      rw [show heard.drop first = [] from List.drop_eq_nil_of_le (by omega)]
      rfl
    | succ rounds ih =>
      intro first state counts
      rw [List.range'_succ, List.mapM_cons, List.drop_eq_getElem_cons (by omega), Rounds.fold]
      simp only [StateT.run_bind, StateT.run_mk, perRound first state (by omega),
        getElem!_pos heard first (by omega)]
      cases step first state heard[first] with
      | none => rfl
      | some next =>
        show ((List.mapM (fun round => (StateT.mk fun state => Prod.swap <$> roundOf round state :
            StateT (List (Val I.carrier)) Option Unit)) (List.range' (first + 1) rounds)).run
              next >>= fun pair => pure (() :: pair.1, pair.2)) =
          (fun last => (List.replicate (rounds + 1) (), last)) <$>
            Rounds.fold step (first + 1) (heard.drop (first + 1)) next
        rw [ih (first + 1) next (by omega)]
        cases Rounds.fold step (first + 1) (heard.drop (first + 1)) next <;> rfl
  simp only [Block.loop, Local.decidesAll, Local.decides, entryAt, inScope, orEnd, counted, at?,
    carriedHeld, overHeld, List.getElem?_cons_zero, pure_bind]
  simp only [Prod.mk.eta, bind_pure, Nat.zero_add]
  rw [answeredBy_bind, rounds_map (fun {_} => answeredBy I answers) (fun _ => answeredBy_pure _)
    (fun x f => answeredBy_bind x f)]
  change (Demonstrandum.rounds count (ι := fun _ => Unit) (fun round state => roundOf round.val state)
    initial).bind (fun final => answeredBy I answers
      (pure (1, sequence :: final.1.reverse ++ frame.decision) : Process I _)) = _
  have reshape : ∀ result : Option (List (Val I.carrier) × ((_ : Fin count) → Unit)),
      result.bind (fun final => answeredBy I answers
        (pure (1, sequence :: final.1.reverse ++ frame.decision) : Process I _)) =
      ((fun result => (result.1, List.ofFn result.2)) <$> result).bind
        fun final => some (1, sequence :: final.1.reverse ++ frame.decision) := by
    intro result
    cases result <;> simp
  rw [reshape, rounds_eq_mapM count roundOf initial, folded count 0 initial (by omega),
    List.drop_zero]
  cases Rounds.fold step 0 heard initial <;> rfl

/-- **What the rounds accept**: the frame after them, where the fold of the rounds' decisions
from the values carried into the loop gives the last values carried. -/
theorem Block.rounds_accepts (frame : Frame I.carrier)
    (heard : Rounds (List (Val I.carrier) × Unit) count) (after : Frame I.carrier) :
    (Block.rounds I place bench answers indices count over body results carried).accepts frame
        heard after ↔
      ∃ last, Rounds.fold (fun round state entries => Block.roundStep I bench answers indices
          count over body results round (frame, state) entries.1) 0 (Rounds.toList count heard)
          ((valuesAt frame.decision (carried.map (·.2))).getD []) = some last ∧
        after = Block.afterRounds I count frame heard (frame, last) := by
  have folded := Interaction.iterate_accepts_fold
    (body := Block.round I place bench answers indices count over body results)
    (output := Block.roundOutput I bench answers indices count over body results)
    (fun round start (entries : List (Val I.carrier) × Unit) =>
      (Block.roundStep I bench answers indices count over body results round start
        entries.1).map (start.1, ·))
    (Block.round_accepts place bench answers indices)
    (fun round start entries next accepted => by
      rw [Block.round_accepts] at accepted
      obtain ⟨values, stepped, rfl⟩ := Option.map_eq_some_iff.mp accepted
      obtain ⟨decided, answered, found⟩ := Option.bind_eq_some_iff.mp stepped
      simp only [Block.roundOutput, Block.roundOutputOf, Block.carryOutput, Block.after, answered,
        Option.map_some, Option.getD_some, found])
  simp only [Block.rounds_eq, Interaction.inFrame, folded]
  rw [Rounds.fold_keeps (fun kept round state (entries : List (Val I.carrier) × Unit) =>
    Block.roundStep I bench answers indices count over body results round (kept, state)
      entries.1) frame 0]
  constructor
  · rintro ⟨out, found, rfl⟩
    cases fold : Rounds.fold _ 0 (Rounds.toList count heard) _ with
    | none => simp [fold] at found
    | some last =>
      simp only [fold, Option.map_some, Option.some.injEq] at found
      exact ⟨last, rfl, by rw [← found]⟩
  · rintro ⟨last, fold, rfl⟩
    exact ⟨(frame, last), by rw [fold]; rfl, rfl⟩

/-- **The law of a loop.** The block of a loop agrees, at a frame, with the rounds: the iteration
of the body's block, each round from its frame, the values carried from round to round. Its
condition: the hearer and the decision count the same rounds, and the decision holds at the
frame the values carried into the loop and the sequences that it reads, each with an item at
every round. -/
theorem Block.loop_agreeAt [DecidableEq (CoinTypeOf v)] {bound : Size}
    (counted : sized place.naturals indices bound = .ok count)
    (decidedCount : sized bench.naturals indices bound = .ok count)
    {frame : Frame I.carrier} {initial read : List (Val I.carrier)}
    (carriedHeld : valuesAt frame.decision (carried.map (·.2)) = some initial)
    (overHeld : valuesAt frame.decision over = some read)
    (itemsHeld : ∀ round < count, (itemsAt read round).isSome) :
    (Block.interaction I place bench answers indices
        (Block.loop bound carried over body results)).AgreeAt frame
      (Block.rounds I place bench answers indices count over body results carried) := by
  refine Interaction.agreeAt_iff.mpr ?_
  rw [Block.loop_hearing place bench answers indices counted frame]
  refine (Hearing.inStep_map _ _).weaken fun entries heard same after => ?_
  subst same
  rw [Block.rounds_accepts]
  simp only [Block.interaction, Block.loop_decides bench answers indices decidedCount carriedHeld
    overHeld itemsHeld _ (Rounds.length_toList count heard), carriedHeld, Option.getD_some,
    Block.afterRounds, List.reverse_singleton, List.singleton_append]
  cases fold : Rounds.fold _ 0 (Rounds.toList count heard) initial with
  | none => simp
  | some last =>
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · rintro ⟨hearer, decision⟩
      refine ⟨last, rfl, ?_⟩
      cases after
      simp_all
    · rintro ⟨_, same, rfl⟩
      cases same
      exact ⟨rfl, rfl⟩

/-- **The hearing of a loop is in step with the rounds'**, at every frame, where the hearer
counts the rounds: whatever the decision holds, the entry heard the sequence of the rounds'
transcripts. -/
theorem Block.loop_inStep {bound : Size}
    (counted : sized place.naturals indices bound = .ok count) (frame : Frame I.carrier) :
    Hearing.InStep (fun entries heard => entries = [Block.sequenceOf (Rounds.toList count heard)])
      ((Block.interaction I place bench answers indices
        (Block.loop bound carried over body results)).hearing frame)
      ((Block.rounds I place bench answers indices count over body results carried).hearing
        frame) := by
  rw [Block.loop_hearing place bench answers indices counted frame]
  exact Hearing.inStep_map _ _

end Acceptance

/-! ## A loop of calls -/

section Calls

variable (place : Place I Message) (bench : Bench I) (answers : QueryImpl (Asks I) Id)
  (indices : List Nat) {count : Nat} {protocol protocolDecided : Nat} {naturals naturalsDecided : List Size}
  {players playersDecided witnesses : List Nat} {played : List Bool} {transcript outputType transcriptType : Ty}
  {results : List Ty} {hearing : ChildHearing I Message} {decision : ChildDecision I}
  {sizes sizesDecided : List Nat}

/-- The body of a loop of calls: a call of a child at no claim that the hearer holds, and the
child's decision at the value that the loop carries. -/
abbrev Block.callBody (protocol : Nat) (naturals : List Size) (players : List Nat)
    (transcript : Ty) (protocolDecided : Nat) (naturalsDecided : List Size)
    (playersDecided witnesses : List Nat) (played : List Bool) (outputType transcriptType : Ty)
    (results : List Ty) : Block :=
  ⟨[.call protocol naturals players none transcript],
    [.invoke protocolDecided naturalsDecided playersDecided 0 witnesses played outputType
      transcriptType results]⟩

/-- **The decision of a round of a loop of calls**, from the value carried: the child's decision
at it, on the round's entry; it carries the child's output. -/
theorem Block.roundStep_call
    (linked : bench.children[protocolDecided]? = some decision)
    (childSized : ∀ round, naturalsDecided.mapM
      (sized bench.naturals (Block.roundIndices indices count round)) = .ok sizesDecided)
    (round : Nat) (frame : Frame I.carrier) (claim entry : Val I.carrier) :
    Block.roundStep I bench answers indices count []
        (Block.callBody protocol naturals players transcript protocolDecided naturalsDecided
          playersDecided witnesses played outputType transcriptType results) [0] round
        (frame, [claim]) [entry] =
      (answeredBy I answers (decision sizesDecided claim entry)).map fun output => [output] := by
  simp only [Block.roundStep, Frame.round, Frame.roundItems, valuesAt, Option.bind_some, itemsAt,
    List.mapM_nil, Option.pure_def, Option.getD_some, List.reverse_nil, List.append_nil,
    List.reverse_singleton, List.singleton_append, Local.decidesAll, Local.decides, entryAt,
    List.getElem?_cons_zero, inScope, orEnd, pure_bind, linked, childSized round,
    Prod.mk.eta, bind_pure, answeredBy_map]
  rcases answeredBy I answers (decision sizesDecided claim entry) with _ | output <;> rfl

/-- The fold of the rounds of a loop of calls, on rounds that each hear one entry, from one value
carried: the fold of the child's decisions, the output carried alone. -/
theorem Block.fold_call
    (linked : bench.children[protocolDecided]? = some decision)
    (childSized : ∀ round, naturalsDecided.mapM
      (sized bench.naturals (Block.roundIndices indices count round)) = .ok sizesDecided)
    (frame : Frame I.carrier) :
    (first : Nat) → (heard : List (Val I.carrier)) → (claim : Val I.carrier) →
      Rounds.fold (fun round state entries => Block.roundStep I bench answers indices count []
          (Block.callBody protocol naturals players transcript protocolDecided naturalsDecided
            playersDecided witnesses played outputType transcriptType results) [0] round
          (frame, state) entries.1) first (heard.map fun one => ([one], ())) [claim] =
        (heard.foldlM (fun claim entry => answeredBy I answers (decision sizesDecided claim entry))
          claim).map fun output => [output]
  | _, [], _ => rfl
  | first, entry :: rest, claim => by
    simp only [List.map_cons, Rounds.fold, List.foldlM_cons,
      Block.roundStep_call bench answers indices linked childSized first frame claim entry]
    cases answeredBy I answers (decision sizesDecided claim entry) with
    | none => rfl
    | some output => exact Block.fold_call linked childSized frame (first + 1) rest output

/-- The rounds' transcripts of a loop of calls, each round's entry alone, as the loop binds
them. -/
theorem Block.sequenceOf_calls {carrier : Key → Type} (heard : List (Val carrier)) :
    Block.sequenceOf (heard.map fun one => ([one], ())) =
      .sequence (heard.map fun one => Val.tuple [one]).toArray := by
  simp [Block.sequenceOf, Function.comp_def]

/-- **The hearing of the rounds of a loop of calls**: the child's hearing at no claim at each
round, each round's entry alone. -/
theorem Block.rounds_call_hearing {carried : List (Ty × Nat)}
    (linked : place.children[protocol]? = some hearing)
    (childSized : ∀ round, naturals.mapM
      (sized place.naturals (Block.roundIndices indices count round)) = .ok sizes)
    (frame : Frame I.carrier) :
    Rounds.toList count <$> (Block.rounds I place bench answers indices count []
        (Block.callBody protocol naturals players transcript protocolDecided naturalsDecided
          playersDecided witnesses played outputType transcriptType results) [0] carried).hearing
        frame =
      List.map (fun entry => ([entry], ())) <$>
        (List.range' 0 count).mapM fun _ => hearing sizes none := by
  have listed := Interaction.iterate_hearing_by
    (body := Block.round I place bench answers indices count []
      (Block.callBody protocol naturals players transcript protocolDecided naturalsDecided
        playersDecided witnesses played outputType transcriptType results) [0])
    (output := Block.roundOutput I bench answers indices count []
      (Block.callBody protocol naturals players transcript protocolDecided naturalsDecided
        playersDecided witnesses played outputType transcriptType results) [0]) Prod.fst
    (heard := fun round start => (Block.round I place bench answers indices count []
      (Block.callBody protocol naturals players transcript protocolDecided naturalsDecided
        playersDecided witnesses played outputType transcriptType results) [0]
      round).hearing (start, [])) (fun _ _ => rfl) (fun _ _ _ => rfl) count 0
    (frame, (valuesAt frame.decision (carried.map (·.2))).getD [])
  simp only [Block.round_hearing] at listed
  simp only [Block.rounds_eq, Interaction.inFrame, listed, ← mapM_map_each]
  congr 1
  funext round
  have called := Block.call_hearing place bench answers (Block.roundIndices indices count round)
    (heard := none) (players := players) (transcript := transcript) [] linked (childSized round)
    frame
  simp only [Block.interaction, Option.bind_none, List.length_singleton] at called
  simp only [List.length_singleton]
  have paired := congrArg (Hearing.map fun entries => (entries, ())) called
  simp only [Hearing.map_eq_bind, Hearing.bind_assoc] at paired
  exact paired

end Calls

/-! ## Coherence -/

/-- **The frame of a round is coherent** at the renaming that the erasure gives the loop's body,
none for the values carried and the round's items, where the frame before the loop is coherent,
as many values are carried as the loop starts with, and the decision holds the sequences that it
reads with an item at the round. -/
theorem Frame.Coherent.round {carrier : Key → Type} {names : Renaming} {frame : Frame carrier}
    (coherent : frame.Coherent names) {carried : List (Ty × Nat)} {over : List Nat}
    {state read : List (Val carrier)} (length : state.length = carried.length)
    (overHeld : valuesAt frame.decision over = some read) {round : Nat}
    (itemsHeld : (itemsAt read round).isSome) :
    (Frame.round over round (frame, state)).Coherent
      (List.replicate (carried.length + over.length) none ++ names) := by
  obtain ⟨items, found⟩ := Option.isSome_iff_exists.mp itemsHeld
  have width : (state.reverse ++ items.reverse).length = carried.length + over.length := by
    simp [length, itemsAt_length found, valuesAt_length overHeld]
  intro position held named
  have past : carried.length + over.length ≤ position := by
    by_contra below
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at named
    split at named <;> simp at named
  rw [List.getElem?_append_right (by simp; omega)] at named
  obtain ⟨value, decided, heard⟩ := coherent _ held (by simpa using named)
  refine ⟨value, ?_, heard⟩
  simp only [Frame.round, Frame.roundItems, overHeld, Option.bind_some, found, Option.getD_some]
  rw [List.append_assoc, ← List.append_assoc state.reverse, List.getElem?_append_right
    (by omega), width]
  simpa using decided

/-- **The frame after the rounds is coherent** at the renaming that the erasure gives after the
loop, where the frame before is coherent and the last values carried are as many as those
carried into the loop. -/
theorem Frame.Coherent.afterRounds {names : Renaming} {frame : Frame I.carrier}
    (coherent : frame.Coherent names) {carried : List (Ty × Nat)} {count : Nat}
    (heard : Rounds (List (Val I.carrier) × Unit) count) {last : List (Val I.carrier)}
    (length : last.length = carried.length) :
    (Block.afterRounds I count frame heard (frame, last)).Coherent
      (Renaming.held (List.replicate carried.length none ++ names)) := by
  intro position held named
  cases position with
  | zero =>
    cases named
    exact ⟨_, rfl, rfl⟩
  | succ position =>
    simp only [Renaming.held, List.getElem?_cons_succ, List.getElem?_map] at named
    have past : carried.length ≤ position := by
      by_contra below
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at named
      split at named <;> simp at named
    rw [List.getElem?_append_right (by simp; omega), List.length_replicate] at named
    obtain ⟨inner, found, rfl⟩ : ∃ inner, names[position - carried.length]? = some (some inner) ∧
        inner + 1 = held := by simpa using named
    obtain ⟨value, decided, heard'⟩ := coherent _ inner found
    refine ⟨value, ?_, by simpa [Block.afterRounds] using heard'⟩
    simp only [Block.afterRounds]
    rw [List.getElem?_append_right (by simp; omega)]
    simpa [length] using decided

end

end Demonstrandum.Source
