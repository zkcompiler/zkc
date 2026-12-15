module

public import Demonstrandum.Source.Loop
public import DemonstrandumTests.Source.Blocks
import DemonstrandumTests.Support.KernelRfl

/-!
The law of a loop on loops written by hand: each round hears a bit and carries it.

A loop of two rounds that carries a bit and reads a sequence of two items agrees with its rounds
at a frame whose decision holds both; a loop of no round does too, and its rounds accept the frame
with the value carried into it. Without the condition the two do not agree: where the decision
does not hold the value carried, or the sequence read, a loop of no round decides nothing while
its rounds accept; where the sequence read has fewer items than the rounds, the loop decides
nothing at the round past them; where the hearer and the decision count different rounds, they
carry the bits of different rounds; and where the hearer counts two rounds, the loop's hearing is
not in step with one round's. And the body's block in sequence, each round from the frame
after the one before, keeps every round's values: it accepts a frame that the loop does not.
-/

namespace DemonstrandumTests.Source.Loop

open Demonstrandum Demonstrandum.Source Quod.Datum DemonstrandumTests.Sources
  DemonstrandumTests.Source.Blocks

@[expose] public section

/-- A loop of a number of rounds that carries the bit that the decision holds first, reads the
sequence that it holds second, and at each round hears a bit and carries it. -/
def carryBit (bound : Size) : Block := Block.loop bound [(.bool, 0)] [1] hearBool [0]

/-- The rounds of a loop of a number of rounds that carries a bit. -/
abbrev roundsOf (count : Nat) :=
  Block.rounds I place bench answers [] count [1] hearBool [0] [(.bool, 0)]

/-- A frame whose decision holds a bit to carry and a sequence of two items. -/
abbrev started : Frame I.carrier := ⟨[], [.bool false, .sequence #[.bool true, .bool false]]⟩

/-- What the decision of the frame reads: the sequence. -/
abbrev readAt : List V := [.sequence #[.bool true, .bool false]]

/-! ## Instances -/

-- `Block.loop_agreeAt`: two rounds, a carried bit and a sequence of two items.
theorem carryBit_agreeAt : (blockOf (carryBit (.literal 2))).AgreeAt started (roundsOf 2) :=
  Block.loop_agreeAt place bench answers [] (by kernel_rfl) (by kernel_rfl)
    (initial := [.bool false]) (read := readAt) rfl rfl (by decide +kernel)

/-- The two agree on a run: the loop binds the sequence of the two rounds' bits and carries the
last. -/
example : (blockOf (carryBit (.literal 2))).accepts started
    [.sequence #[.tuple [.bool true], .tuple [.bool false]]]
    ⟨[.sequence #[.tuple [.bool true], .tuple [.bool false]]],
      [.sequence #[.tuple [.bool true], .tuple [.bool false]], .bool false, .bool false,
        .sequence #[.bool true, .bool false]]⟩ :=
  ⟨rfl, by kernel_rfl⟩

-- `Block.loop_agreeAt` at a count of zero: no round, and the value carried into the loop is the
-- last.
theorem zero_agreeAt : (blockOf (carryBit (.literal 0))).AgreeAt started (roundsOf 0) :=
  Block.loop_agreeAt place bench answers [] (by kernel_rfl) (by kernel_rfl)
    (initial := [.bool false]) (read := readAt) rfl rfl (fun _ below => absurd below (by omega))

/-- The rounds of no round accept the frame with the empty sequence and the value carried in. -/
example : (roundsOf 0).accepts started ()
    ⟨[.sequence #[]], [.sequence #[], .bool false, .bool false,
      .sequence #[.bool true, .bool false]]⟩ :=
  (Block.rounds_accepts (count := 0) place bench answers [] started () _).mpr
    ⟨[.bool false], rfl, rfl⟩

-- `Frame.Coherent.round` and `Frame.Coherent.afterRounds`, at the renaming of nothing held.
example : (Frame.round [1] 0 (started, [.bool false])).Coherent
    (List.replicate ([(Ty.bool, 0)].length + [1].length) none ++ []) :=
  Frame.Coherent.round (names := []) (fun _ _ named => by simp at named) rfl rfl
    (by decide +kernel)

example : (Block.afterRounds I 0 started () (started, [.bool false])).Coherent
    (Renaming.held (List.replicate [(Ty.bool, 0)].length none ++ [])) :=
  Frame.Coherent.afterRounds (count := 0) (fun _ _ named => by simp at named) () rfl

/-! ## Controls -/

/-- A loop of no round that carries a value that the frame's decision does not hold. -/
def uncarried : Block := Block.loop (.literal 0) [(.bool, 2)] [1] hearBool [0]

/-- **Control of the value carried**: where the decision does not hold the value that the loop
carries, the loop of no round decides nothing and its rounds accept. -/
theorem loop_not_agreeAt_uncarried : ¬ (blockOf uncarried).AgreeAt started
    (Block.rounds I place bench answers [] 0 [1] hearBool [0] [(.bool, 2)]) := by
  intro agree
  obtain ⟨transcript, reached, carries⟩ := agree.2.endAt [] (later := [.sequence #[]])
    (by kernel_rfl)
  have ends : ((Block.rounds I place bench answers [] 0 [1] hearBool [0] [(.bool, 2)]).hearing started).advance [] =
      some (.done (() : Rounds (List V × Unit) 0)) := by kernel_rfl
  rw [ends] at reached
  injection reached with reached
  injection reached with reached
  subst reached
  have accepted := (carries _ ((Block.rounds_accepts (count := 0) place bench answers [] started
    () _).mpr ⟨[], rfl, rfl⟩)).2
  have refused : (answeredBy I answers (Local.decidesAll bench uncarried.decides []
      (.tuple [.sequence #[]]) 0 started.decision)).map Prod.snd = none := by kernel_rfl
  exact absurd (refused.symm.trans accepted) (Option.some_ne_none _).symm

/-- A loop of no round that reads a sequence that the frame's decision does not hold. -/
def unread : Block := Block.loop (.literal 0) [(.bool, 0)] [2] hearBool [0]

/-- **Control of the sequence read**: where the decision does not hold the sequence that the
loop reads, the loop of no round decides nothing and its rounds accept. -/
theorem loop_not_agreeAt_unread : ¬ (blockOf unread).AgreeAt started
    (Block.rounds I place bench answers [] 0 [2] hearBool [0] [(.bool, 0)]) := by
  intro agree
  obtain ⟨transcript, reached, carries⟩ := agree.2.endAt [] (later := [.sequence #[]])
    (by kernel_rfl)
  have ends : ((Block.rounds I place bench answers [] 0 [2] hearBool [0] [(.bool, 0)]).hearing started).advance [] =
      some (.done (() : Rounds (List V × Unit) 0)) := by kernel_rfl
  rw [ends] at reached
  injection reached with reached
  injection reached with reached
  subst reached
  have accepted := (carries _ ((Block.rounds_accepts (count := 0) place bench answers [] started
    () _).mpr ⟨[.bool false], rfl, rfl⟩)).2
  have refused : (answeredBy I answers (Local.decidesAll bench unread.decides []
      (.tuple [.sequence #[]]) 0 started.decision)).map Prod.snd = none := by kernel_rfl
  exact absurd (refused.symm.trans accepted) (Option.some_ne_none _).symm

/-- The transcript of three rounds that hear the bit one. -/
abbrev threeTrue : Rounds (List V × Unit) 3 :=
  (([.bool true], ()), (([.bool true], ()), (([.bool true], ()), ())))

/-- **Control of the items read**: where the sequence that the loop reads has two items and the
loop three rounds, the loop decides nothing at the third round and its rounds accept. -/
theorem loop_not_agreeAt_short : ¬ (blockOf (carryBit (.literal 3))).AgreeAt started
    (roundsOf 3) := by
  intro agree
  let path : Path V (CoinTypeOf vocabulary) (CoinOf I) :=
    [.heard (.bool true), .heard (.bool true), .heard (.bool true)]
  obtain ⟨transcript, reached, carries⟩ := agree.2.endAt path
    (later := [Block.sequenceOf (Rounds.toList 3 threeTrue)]) (by kernel_rfl)
  have ends : ((roundsOf 3).hearing started).advance path = some (.done threeTrue) := by
    kernel_rfl
  rw [ends] at reached
  injection reached with reached
  injection reached with reached
  subst reached
  have accepted := (carries _ ((Block.rounds_accepts place bench answers [] started threeTrue
    _).mpr ⟨[.bool true], by kernel_rfl, rfl⟩)).2
  have refused : (answeredBy I answers (Local.decidesAll bench (carryBit (.literal 3)).decides []
      (.tuple [Block.sequenceOf (Rounds.toList 3 threeTrue)]) 0 started.decision)).map
      Prod.snd = none := by kernel_rfl
  exact absurd (refused.symm.trans accepted) (Option.some_ne_none _).symm

/-- A place that counts two rounds. -/
abbrev placeTwo : Place I V := { place with naturals := [2] }

/-- A bench that counts one round. -/
abbrev benchOne : Bench I := { bench with naturals := [1] }

/-- The transcript of two rounds, the bit one and then the bit zero. -/
abbrev oneThenZero : Rounds (List V × Unit) 2 := (([.bool true], ()), (([.bool false], ()), ()))

/-- **Control of the counts**: where the hearer counts two rounds and the decision one, the loop
carries the first round's bit and the two rounds the second's. -/
theorem loop_not_agreeAt_counts : ¬ (Block.interaction I placeTwo benchOne answers []
    (carryBit (.parameter 0))).AgreeAt started
      (Block.rounds I placeTwo benchOne answers [] 2 [1] hearBool [0] [(.bool, 0)]) := by
  intro agree
  let path : Path V (CoinTypeOf vocabulary) (CoinOf I) :=
    [.heard (.bool true), .heard (.bool false)]
  obtain ⟨transcript, reached, carries⟩ := agree.2.endAt path
    (later := [Block.sequenceOf (Rounds.toList 2 oneThenZero)]) (by kernel_rfl)
  have ends : ((Block.rounds I placeTwo benchOne answers [] 2 [1] hearBool [0]
      [(.bool, 0)]).hearing started).advance path = some (.done oneThenZero) := by kernel_rfl
  rw [ends] at reached
  injection reached with reached
  injection reached with reached
  subst reached
  have accepted := (carries _ ((Block.rounds_accepts placeTwo benchOne answers [] started
    oneThenZero _).mpr ⟨[.bool false], by kernel_rfl, rfl⟩)).2
  have decided : (answeredBy I answers (Local.decidesAll benchOne (carryBit (.parameter 0)).decides
      [] (.tuple [Block.sequenceOf (Rounds.toList 2 oneThenZero)]) 0 started.decision)).map
      Prod.snd = some (Block.sequenceOf (Rounds.toList 2 oneThenZero) :: .bool true ::
        started.decision) := by kernel_rfl
  have same := (decided.symm.trans accepted)
  simp [Block.afterRounds] at same

/-- **Control of the count of `Block.loop_inStep`**: where the hearer counts two rounds, the
loop's hearing is not in step with the hearing of one round, at any relation: it hears a second
bit where the round has ended. -/
theorem loop_not_inStep_one (related : List V → Rounds (List V × Unit) 1 → Prop) :
    ¬ Hearing.InStep related ((blockOf (carryBit (.literal 2))).hearing started)
      ((roundsOf 1).hearing started) := fun inStep => by
  obtain ⟨_, reached, -⟩ := inStep.swap.follow [.heard (.bool true), .heard (.bool true)]
    (reached := .done [Block.sequenceOf (Rounds.toList 2
      ((([.bool true], ()), (([.bool true], ()), ())) : Rounds (List V × Unit) 2))])
    (by kernel_rfl)
  have ends : ((roundsOf 1).hearing started).advance [.heard (.bool true), .heard (.bool true)] =
      none := by
    kernel_rfl
  rw [ends] at reached
  cases reached

/-- The body's block in sequence, one round from the frame after the one before. -/
abbrev iterated : Interaction V (CoinTypeOf vocabulary) (CoinOf I) (Frame I.carrier)
    (Rounds (List V) 1) (Frame I.carrier) :=
  Interaction.iterate (fun _ => blockOf hearBool) (fun _ => afterOf hearBool) 1 0

/-- **Control of the rounds' frames**: the body's block in sequence, each round from the frame
after the one before, keeps every round's values in front of the frame's: it accepts the frame
with the round's bit in front of both, which the loop, binding the sequence and carrying the bit,
does not accept. -/
theorem iterated_not_agreeAt : ¬ (blockOf (carryBit (.literal 1))).AgreeAt started iterated := by
  intro agree
  obtain ⟨transcript, reached, carries⟩ := agree.2.endAt [.heard (.bool true)]
    (later := [.sequence #[.tuple [.bool true]]]) (by kernel_rfl)
  have ends : (iterated.hearing started).advance [.heard (.bool true)] =
      some (.done (([.bool true], ()) : Rounds (List V) 1)) := by kernel_rfl
  rw [ends] at reached
  injection reached with reached
  injection reached with reached
  subst reached
  have accepted := (carries (afterOf hearBool started [.bool true])
    ⟨⟨rfl, by kernel_rfl⟩, rfl⟩).1
  exact absurd accepted (by simp [afterOf, Block.after])

end

end DemonstrandumTests.Source.Loop
