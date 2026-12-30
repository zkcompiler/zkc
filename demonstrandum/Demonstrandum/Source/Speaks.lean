module

public import Demonstrandum.Source.Follows.Loop
public import Demonstrandum.Bridge.Program.Speaking

/-!
# The steps of a speaking group against a hearing

The run of a speaking group's steps, read at the wire
(`Demonstrandum.classify`), is a speaker of the theory, and the chance that it does not pass a
hearing (`Demonstrandum.FailsAtMost`) is bounded step by step. The hearing is the verifier
side's own: the part that the steps of the public verifiers follow. So the two sides of a
description are tied at a part and at nothing else, and no fact about the group's run is assumed.

A loop is bounded against the rounds of its body's part (`speaks_loop`), at a symbolic count, with
the count of rounds times the error of a round. A round is owed at the rounds below the count and at
the states of an invariant of the loop's public state and the carried values that the group holds,
where the group holds the items of the round, of the sequences that the loop reads, after the
carried values; the group ends with the wire of the rounds' fields before the last carried values.
A call is bounded against its child's hearing (`speaks_call`): where the child's run for the group
passes with a packet of fields, an output claim and as many results as the call keeps, the call
passes with them held. Steps in sequence are a speaker and then another (`Local.runs_append` with
`FailsAtMost.seq`), and the leaves are a value sent and a coin heard (`classify_send`,
`classify_getCoin` with `FailsAtMost.say`, `FailsAtMost.coin`).
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v}

/-- One step is its run. -/
theorem Local.runs_single (place : LocalPlace I) (step : Local) (indices : List Nat)
    (held : List (Val I.carrier)) :
    Local.runs place [step] indices held = step.run place indices held := by
  simp [Local.runs]

/-- What the rounds of a speaker returned, where each round's item is the round's fields: the
items of the rounds. -/
theorem roundItems_of_good {Claim Transcript : Type}
    (fields : Nat → Claim → Transcript → List (Val I.carrier))
    (output : Nat → Claim → Transcript → Claim) :
    (rounds first : Nat) → (claim : Claim) → (transcript : Rounds Transcript rounds) →
    (values : List (Val I.carrier)) →
    RoundsGood output (fun round claim heard item => item = .tuple (fields round claim heard))
      rounds first claim transcript values →
    values = roundItems fields output rounds first claim transcript
  | 0, _, _, _, _, same => same
  | rounds + 1, first, claim, transcript, _, ⟨_, rest, rfl, rfl, later⟩ => by
    rw [roundItems, ← roundItems_of_good fields output rounds (first + 1) _ transcript.2 rest later]

/-- **A loop of a speaking group against the rounds of its body's part**: the count of rounds
times the error of a round. The group holds the sequences that the loop reads at the positions that
it names, and each of them has an item at every round below the count. A round is owed at the rounds
below the count and at the states of an invariant of the loop's public state and the carried values
that the group holds, where the group holds the items of the round after the carried values. -/
theorem speaks_loop {Before State Transcript Inner : Type}
    {answer : QueryImpl (signature I) (OptionT ProbComp)}
    {source : (type : CoinTypeOf v) → OptionT ProbComp (CoinOf I type)}
    (place : LocalPlace I) (indices : List Nat) (held : List (Val I.carrier))
    (bound : Size) (carried : List (Ty × Nat)) (over : List Nat) (steps : List Local)
    (positions : List Nat) (count : Nat)
    (body : Nat → Part I (Val I.carrier) (Before × State) Transcript Inner)
    (next : Nat → Before × State → Transcript → Inner)
    (fields : Nat → Before × State → Transcript → List (Val I.carrier))
    (keep : Inner → Before × State) (start : Before → State) (frame : Before)
    (holds : Nat → Before × State → List (Val I.carrier) → Prop)
    (initial read : List (Val I.carrier)) (items : Nat → List (Val I.carrier)) (error : ENNReal)
    (sizedHere : sized place.naturals indices bound = .ok count)
    (found : valuesAt held (carried.map (·.2)) = some initial)
    (reads : valuesAt held over = some read)
    (aligned : ∀ round, round < count → itemsAt read round = some (items round))
    (starts : holds 0 (frame, start frame) initial)
    (wide : ∀ round claim current, holds round claim current → current.length = carried.length)
    (each : ∀ round claim current, round < count → holds round claim current →
      FailsAtMost answer source ((body round).hearing claim)
        (simulateQ (classify I) (Local.runs place steps
          (round :: (count - round - 1) :: indices)
          (current.reverse ++ (items round).reverse ++ held)))
        (fun transcript inner =>
          (body round).accepts claim transcript (next round claim transcript) ∧
          (∃ after, valuesAt inner.1 positions = some after ∧
            holds (round + 1) (loopOutput next keep round claim transcript) after) ∧
          inner.2 = fields round claim transcript) error) :
    FailsAtMost answer source ((loopPart body next fields keep start count).hearing frame)
      (simulateQ (classify I)
        (Local.runs place [.loop bound carried over (.mk steps positions)] indices held))
      (fun transcript out =>
        (loopPart body next fields keep start count).accepts frame transcript
          (loopNext next fields keep start count frame transcript) ∧
        ∃ finals, holds count (Interaction.iterateOutput (loopOutput next keep) count 0
            (frame, start frame) transcript) finals ∧
          out = (loopWire fields next keep start count frame transcript :: finals.reverse ++ held,
            [loopWire fields next keep start count frame transcript]))
      (count * error) := by
  have rounds := FailsAtMost.rounds (answer := answer) (source := source)
    (fun round => (body round).observed (next round) keep) (loopOutput next keep)
    (fun round value => simulateQ (classify I)
      (groupRound place steps positions carried.length indices held count round (items round)
        value))
    (fun round claim state => ∃ current, state = .tuple current ∧ holds round claim current)
    (fun round claim transcript item => item = .tuple (fields round claim transcript)) error
    count 0 (frame, start frame) (.tuple initial) ⟨initial, rfl, starts⟩
    (by
      rintro round claim _ - high ⟨current, rfl, invariant⟩
      have unfolded := groupRound_eq place steps positions indices held count round (items round)
        current
      rw [wide round claim current invariant] at unfolded
      rw [unfolded, simulateQ_bind]
      refine (each round claim current (by omega) invariant).andThen ?_
      rintro path transcript inner reached ⟨accepted, ⟨after, kept, kept'⟩, wires⟩
      refine ⟨(.tuple after, .tuple inner.2), by simp [kept], ⟨accepted, rfl⟩,
        ⟨after, rfl, kept'⟩, ?_⟩
      rw [wires])
  rw [Local.runs_single, Local.run_loop place bound carried over steps positions indices held
    initial read count items sizedHere found reads aligned, simulateQ_bind,
    roundsFrom_map (fun {_} => simulateQ (classify I)) (fun _ => simulateQ_pure _ _)
      (fun x f => simulateQ_bind _ x f)]
  change FailsAtMost answer source ((Interaction.iterate (fun round =>
    (body round).observed (next round) keep) (loopOutput next keep) count 0).hearing
      (frame, start frame)) _ _ _
  refine rounds.andThen ?_
  rintro path transcript ⟨_, wires⟩ reached ⟨accepted, ⟨finals, rfl, invariant⟩, good⟩
  have same := roundItems_of_good fields (loopOutput next keep) count 0 (frame, start frame)
    transcript wires good
  subst same
  have unpack := partsOf_all (I := I) finals
  rw [wide _ _ _ (by simpa using invariant)] at unpack
  refine ⟨_, by simp [unpack, orEnd]; rfl, ⟨_, accepted, rfl⟩, finals, by simpa using invariant,
    rfl⟩

/-- **A call of a speaking group against its child's hearing**: where the child's run for the
group passes with a packet of three parts and as many results as the call keeps, the call passes
with the results, the output claim and the wire held, and the wire given. -/
theorem speaks_call {Transcript : Type} {answer : QueryImpl (signature I) (OptionT ProbComp)}
    {source : (type : CoinTypeOf v) → OptionT ProbComp (CoinOf I type)}
    (place : LocalPlace I) (indices : List Nat) (held : List (Val I.carrier))
    (protocol : Nat) (naturals : List Size) (players : List Nat) (claimAt : Nat)
    (witnesses : List Nat) (played : List Bool) (output wire : Ty) (results : List Ty)
    (filler : Meaning I) (sizes addresses : List Nat) (values : List (Val I.carrier))
    (hearing : Hearing (Val I.carrier) (CoinTypeOf v) (CoinOf I) Transcript)
    (good : Transcript → Val I.carrier → Val I.carrier → List (Val I.carrier) → Prop)
    (error : ENNReal)
    (filled : place.child protocol players = some filler)
    (sizedHere : naturals.mapM (sized place.naturals indices) = .ok sizes)
    (addressed : players.mapM (place.addresses[·]?) = some addresses)
    (found : valuesAt held (claimAt :: witnesses) = some values)
    (bound : FailsAtMost answer source hearing
      (simulateQ (classify I) (filler (sizes ++ addresses) values))
      (fun transcript mine => ∃ fields given kept, mine = .tuple [fields, given, .tuple kept] ∧
        kept.length = results.length ∧ good transcript fields given kept) error) :
    FailsAtMost answer source hearing
      (simulateQ (classify I) (Local.runs place
        [.invoke protocol naturals players claimAt witnesses played output wire results]
        indices held))
      (fun transcript out => ∃ fields given kept, good transcript fields given kept ∧
        out = (kept.reverse ++ given :: fields :: held, [fields])) error := by
  rw [Local.runs_single]
  simp only [Local.run]
  rw [LocalPlace.call_filled place indices held protocol naturals players (claimAt :: witnesses)
    filler sizes addresses values filled sizedHere addressed found, simulateQ_bind]
  refine FailsAtMost.andThen bound fun path transcript mine _ passed => ?_
  obtain ⟨fields, given, kept, rfl, wide, holds⟩ := passed
  refine ⟨(kept.reverse ++ given :: fields :: held, [fields]), ?_, fields, given, kept, holds,
    rfl⟩
  have parts : partsOf results.length (.tuple kept) = pure kept := wide ▸ partsOf_all kept
  have three : partsOf 3 (Val.tuple [fields, given, .tuple kept]) =
      pure [fields, given, .tuple kept] := partsOf_all [fields, given, .tuple kept]
  simp only [three, pure_bind, parts, orEnd]
  exact simulateQ_pure _ _

end

end Demonstrandum.Source
