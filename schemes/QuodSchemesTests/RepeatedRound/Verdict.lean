module

public import Demonstrandum.Publication.Verdict
public import QuodSchemesTests.RepeatedRound.Published
import Demonstrandum.Bridge.World.Ownership
import Demonstrandum.Bridge.World.Total
import Demonstrandum.Semantics.Signature
import Demonstrandum.Statement.Published.Laws
import DemonstrandumTests.Support.KernelRfl

/-!
# The verdicts of the repeated round

**The kernel decides a verdict** at the published instance, on the bytes of a claim and of a proof
(`accepted`, `rejected`). So a theorem of Lean can say what the verifier of a digest gives of the
bytes that somebody holds.

**A run in the game ends with the verdict** where each answer that the verifier was given is the
named function's (`run_verdict`), at every count of rounds and every top value and from every state.
There is such a run from the first state. One answer of another function may give another verdict
(`other_verdict`).

**A player of the game can run the verifier by itself** (`exists_player`), since the verifier asks
the hash alone. No player has the run of code that says a message on the wire (`no_player_says`).

**From the state that a run with another answer leaves**, the verifier has no run on the same claim
and proof in which each answer is the named function's (`none_again`): it asks at the same bytes,
and the hash holds the other answer.

**On another claim it may have one** (`after_other`). There is a state with other answers, which a
player that ran the verifier on the false claim may leave, from which the verifier has such a run on
the true claim: it asks at other bytes there, and the hash holds no answer at these.

**Every claim and every proof has a verdict** (`exists_verdict`), at every count and top value: the
law of the verdict at this instance.

**A verdict is of the units that the deployment names** (`verdict_units`): it is read at the
transport alone as at the whole library.

**What has no verdict**: an instance that is not well formed, one whose deployment means nothing and
one whose verifier is no program of its model; bytes that are no claim; and those at which a
verifier stops. That a stop is no acceptance is held by the tests of `stopping` and `halting`, and
by the law of a run, which reaches a verifier that stops (`stopping_verdict`). A verifier that draws
a value, which no function answers, is carried by no deployment that means something, whichever
units the catalogue has (`asking_never`), so it has no verdict either (`drawn_verdict`).
-/

namespace QuodSchemesTests.RepeatedRound.Verdict

open Quod.Datum Demonstrandum OracleSpec OracleComp
open QuodSchemes.RepeatedRound QuodSchemes.RepeatedRound.Published
open QuodSchemesTests.RepeatedRound.Published

public section

/-! ## Decided verdicts -/

/-- The proof of the true claim that says 255 at each of two rounds is accepted. -/
theorem accepted :
    (deployed 2 255).verdict QuodLibrary.catalogue [1] [2, 255, 1, 2, 255, 1] = some true := by
  decide +kernel

/-- The proof of the false claim that says zero at each round is rejected. -/
theorem rejected :
    (deployed 2 255).verdict QuodLibrary.catalogue [0] [1, 0, 1, 0] = some false := by
  decide +kernel

-- The false claim at one round, with each value that the proof may say, at challenges below three
-- and below five. A verdict rests on the coin, and so on every byte that is hashed: the tag of the
-- instance, the claim and the value.
example : ([0, 1, 2].map fun said =>
    (deployed 1 2).verdict QuodLibrary.catalogue [0] [1, said]) =
      [some false, some false, some true] := by
  decide +kernel
example : ([0, 1, 2, 3, 4].map fun said =>
    (deployed 1 4).verdict QuodLibrary.catalogue [0] [1, said]) =
      [some false, some false, some false, some true, some false] := by
  decide +kernel

/-- **The verdicts are of the unit that the deployment names**: at the transport alone each is the
one at the library's catalogue. -/
theorem verdict_units (claim proof : List UInt8) :
    (deployed 2 255).verdict [QuodLibrary.Transport.unit] claim proof =
      (deployed 2 255).verdict QuodLibrary.catalogue claim proof :=
  (Instance.verdict_at_units (fun use inside => by
    obtain rfl := List.mem_singleton.mp (show use ∈ [_] from inside)
    rfl) claim proof).symm

-- With a unit that has the record of the transport and means nothing the instance has no verdict,
-- on the proof that is accepted either.
example : (deployed 2 255).verdict [mute QuodLibrary.Transport.unit] [1] [2, 255, 1, 2, 255, 1] =
    none := by decide +kernel

/-! ## The run in the game -/

/-- The bytes of a claim. -/
def written (claim : Bool) : List UInt8 := if claim then [1] else [0]

/-- What a statement asks of an instance holds at every count of rounds and every top value. -/
theorem runsAt (count top : Nat) :
    (deployed count top).RunsAt QuodLibrary.catalogue .bool deployedAssembly where
  formed := formed count top
  meant := meant
  verifies := ⟨verifier_runs count top, (publishes count top).alone, rfl, rfl⟩
  total := deployedAssembly.model.total_of_stopFree verifierCode [count, top] .bool .bytes
    (by decide +kernel) (publishes count top).rightly (by decide +kernel) rfl rfl rfl
    (by decide +kernel)

/-- What the verifier is given: the tag of the instance, a claim and a proof. -/
def given (count top : Nat) (claim : Bool) (proof : List UInt8) :
    List (Val deployedAssembly.model.interpretation.carrier) :=
  encodeAll deployedAssembly.model.interpretation.carrier _
    ((deployed count top).given (claim := .bool) claim proof)

/-- How the verifier ends at a function, with its log. -/
def ran (count top : Nat) (claim : Bool) (proof : List UInt8)
    (answer : AnswerFunction deployedAssembly.model.interpretation) :
    Option (Except Ending (Except Ending (Val deployedAssembly.model.interpretation.carrier) ×
      Log deployedAssembly.model.interpretation)) :=
  (meaning deployedAssembly.model.interpretation verifierCode [count, top]
    (given count top claim proof)).logged.answered answer

/-- The runs of the verifier in the game, each with its log. -/
noncomputable def played (count top : Nat) (claim : Bool) (proof : List UInt8) :
    StateT deployedAssembly.model.world.State ProbComp (Except Ending (Except Ending
      (Val deployedAssembly.model.interpretation.carrier) ×
        Log deployedAssembly.model.interpretation)) :=
  deployedAssembly.model.logged verifierCode [count, top] (given count top claim proof)

/-- The function that the deployment names. -/
def named (count top : Nat) : AnswerFunction deployedAssembly.model.interpretation :=
  QuodLibrary.catalogue.answers (deployed count top).deployment
    deployedAssembly.model.interpretation

/-- The verifier asks the hash alone. -/
theorem asks_hash (count top : Nat) (claim : Bool) (proof : List UInt8) :
    Effects.Only (deployedAssembly.model.ideals.flatMap (·.provides))
      (meaning deployedAssembly.model.interpretation verifierCode [count, top]
        (given count top claim proof)) :=
  have runs := runsAt count top
  Assembly.asks_alone runs.verifies.1
    (Catalogue.asks_services runs.meant (Bool.and_eq_true_iff.mp runs.formed).2) _ _

/-- **Each run of the verifier in the game has a log, and ends with the verdict of the instance
where each answer in the log is the named function's**, from whatever state. There is such a run
from the first state. -/
theorem run_verdict (count top : Nat) (claim : Bool) (proof : List UInt8) :
    (∀ {ended first last}, (ended, last) ∈ support ((deployedAssembly.model.runs verifierCode
        [count, top] (given count top claim proof)).run first) →
      ∃ log, (.ok (ended, log), last) ∈ support ((played count top claim proof).run first)) ∧
    (∀ {ended log first last},
      (.ok (ended, log), last) ∈ support ((played count top claim proof).run first) →
      (∀ entry ∈ log, named count top entry.1 = some entry.2) →
        (deployed count top).verdict QuodLibrary.catalogue (written claim) proof = verdict ended) ∧
    ∃ ended log last, (.ok (ended, log), last) ∈
        support ((played count top claim proof).run deployedAssembly.model.world.initial) ∧
      ∀ entry ∈ log, named count top entry.1 = some entry.2 :=
  have runs := runsAt count top
  ⟨Assembly.exists_log assembly_valid (asks_hash count top claim proof),
    Quod.Datum.Instance.verdict_of_run runs.formed runs.meant runs.verifies
      (by cases claim <;> rfl),
    Quod.Datum.Instance.exists_run runs.formed runs.meant runs.verifies.1 _⟩

/-- **The verifier has a run in which it is given the named function's answers** from each state in
which the hash holds no other answer to what it asks at that function, and from no other state. -/
theorem run_iff (count top : Nat) (claim : Bool) (proof : List UInt8)
    {first : deployedAssembly.model.world.State} :
    (∃ ended log last, (.ok (ended, log), last) ∈
        support ((played count top claim proof).run first) ∧
      ∀ entry ∈ log, named count top entry.1 = some entry.2) ↔
      ∀ ended log, ran count top claim proof (named count top) = some (.ok (ended, log)) →
        ∀ entry ∈ log, ∀ held, deployedAssembly.Holds entry.1 held first → held = entry.2 :=
  have runs := runsAt count top
  Quod.Datum.Instance.exists_run_iff runs.formed runs.meant runs.verifies.1 _

/-- **Every claim and every proof has a verdict.** -/
theorem exists_verdict (count top : Nat) (claim : Bool) (proof : List UInt8) :
    ((deployed count top).verdict QuodLibrary.catalogue (written claim) proof).isSome :=
  have runs := runsAt count top
  (runs.verdict_isSome_iff (written claim) proof).mpr
    ((Quod.Datum.Instance.isClaim_iff runs.meant rfl).mpr ⟨claim, by cases claim <;> rfl⟩)

/-! ## Another function -/

/-- The function that answers every line with a coin of zero. -/
def zeros : AnswerFunction deployedAssembly.model.interpretation := fun operation =>
  HashRule.reply deployedAssembly.model.interpretation.carrier operation.reply [0]

/-- The hash of the line remembers what it answered. -/
theorem remembers : ∀ service ∈ deployedAssembly.model.ideals, service.world.Remembers :=
  Catalogue.remembers_of_assembly meant

theorem zeros_answers (operation : Operation deployedAssembly.model.interpretation)
    (inside : operation.declaration.key ∈ deployedAssembly.model.ideals.flatMap (·.provides)) :
    (zeros operation).isSome := by
  obtain ⟨declaration, naturals, types, admitted, arguments⟩ := operation
  obtain rfl := declaration_of_key (QuodLibrary.Transport.hash 1 1) declaration naturals types
    admitted rfl (List.contains_iff_mem.mpr inside)
  exact Option.isSome_iff_exists.mpr ((HashRule.exists_reply_iff (count := 1) rfl [0]).mpr rfl)

/-- From the first state there is a run in which each coin is zero. -/
theorem exists_zeros (count top : Nat) (claim : Bool) (proof : List UInt8) :
    ∃ ended log last, (.ok (ended, log), last) ∈
        support ((played count top claim proof).run deployedAssembly.model.world.initial) ∧
      ran count top claim proof zeros = some (.ok (ended, log)) := by
  have only := asks_hash count top claim proof
  obtain ⟨ended, log, goes⟩ := Process.exists_answered zeros_answers only
  obtain ⟨last, possible⟩ := (Assembly.exists_logged_iff assembly_valid remembers only goes
    (first := deployedAssembly.model.world.initial)).mpr
      fun _ _ _ holds => absurd holds (Assembly.not_holds_initial assembly_valid remembers _ _)
  exact ⟨ended, log, last, possible, goes⟩

/-- The bytes that the hash is asked at for an operation of a log. -/
def line (entry : (operation : Operation deployedAssembly.model.interpretation) ×
    El deployedAssembly.model.interpretation.carrier operation.reply) : Option (List UInt8) :=
  HashRule.input deployedAssembly.model.interpretation lineUse entry.1

/-- The verdict of a run, and the bytes that the hash is asked at in it. -/
def seen (ran : Option (Except Ending (Except Ending
      (Val deployedAssembly.model.interpretation.carrier) ×
        Log deployedAssembly.model.interpretation))) : Option Bool × List (Option (List UInt8)) :=
  match ran with
  | some (.ok (ended, log)) => (verdict ended, log.map line)
  | _ => (none, [])

/-- **One answer of another function, another verdict**: at one round the verifier asks once. Where
that coin is zero it accepts the false claim and the proof that says zero, which it rejects at the
named function. -/
theorem other_verdict : ∃ ended entry last, (.ok (ended, [entry]), last) ∈
      support ((played 1 255 false [1, 0]).run deployedAssembly.model.world.initial) ∧
    named 1 255 entry.1 ≠ some entry.2 ∧ verdict ended = some true ∧
      (deployed 1 255).verdict QuodLibrary.catalogue [0] [1, 0] = some false := by
  obtain ⟨ended, log, last, possible, goes⟩ := exists_zeros 1 255 false [1, 0]
  have facts : (seen (ran 1 255 false [1, 0] zeros)).1 = some true ∧
      (seen (ran 1 255 false [1, 0] zeros)).2.length = 1 := by
    decide +kernel
  rw [goes] at facts
  obtain ⟨entry, rfl⟩ := List.length_eq_one_iff.mp ((List.length_map _).symm.trans facts.2)
  have rejects : (deployed 1 255).verdict QuodLibrary.catalogue [0] [1, 0] = some false := by
    decide +kernel
  refine ⟨ended, entry, last, possible, fun is => ?_, facts.1, rejects⟩
  have accepts := (run_verdict 1 255 false [1, 0]).2.1 possible
    fun other among => List.mem_singleton.mp among ▸ is
  cases (rejects.symm.trans accepts).trans facts.1

/-- **A run that is made again is the same run**: from the state that a run of the verifier leaves,
the verifier is given the same answers on the same claim and proof. -/
theorem same_again {count top : Nat} {claim : Bool} {proof : List UInt8}
    {first next last : deployedAssembly.model.world.State}
    {ended other : Except Ending (Val deployedAssembly.model.interpretation.carrier)}
    {log again : Log deployedAssembly.model.interpretation}
    (one : (.ok (ended, log), next) ∈ support ((played count top claim proof).run first))
    (two : (.ok (other, again), last) ∈ support ((played count top claim proof).run next)) :
    again = log := by
  classical
  have only := asks_hash count top claim proof
  let answer : AnswerFunction deployedAssembly.model.interpretation := fun operation =>
    if holds : ∃ reply, deployedAssembly.Holds operation reply last then some holds.choose else none
  have own (entry : (operation : Operation deployedAssembly.model.interpretation) ×
      El deployedAssembly.model.interpretation.carrier operation.reply)
      (holds : deployedAssembly.Holds entry.1 entry.2 last) : answer entry.1 = some entry.2 :=
    have there : ∃ reply, deployedAssembly.Holds entry.1 reply last := ⟨_, holds⟩
    (dite_eq_left there).trans (congrArg some (there.choose_spec.unique holds))
  have before := Execution.answered_of_logged deployedAssembly.model.services one
    fun entry among => own entry ((Assembly.holds_last_iff assembly_valid remembers only two).mpr
      (.inl ((Assembly.holds_last_iff assembly_valid remembers only one).mpr (.inr among))))
  have after := Execution.answered_of_logged deployedAssembly.model.services two
    fun entry among => own entry ((Assembly.holds_last_iff assembly_valid remembers only two).mpr
      (.inr among))
  cases before.symm.trans after
  rfl

/-- **After a run that was given an answer of another function, no run on the same claim and proof
is given the named function's answers alone**, at every claim and from every state. -/
theorem none_again {count top : Nat} {claim : Bool} {proof : List UInt8}
    {first next : deployedAssembly.model.world.State}
    {ended : Except Ending (Val deployedAssembly.model.interpretation.carrier)}
    {log : Log deployedAssembly.model.interpretation}
    (possible : (.ok (ended, log), next) ∈ support ((played count top claim proof).run first))
    (other : ¬ ∀ entry ∈ log, named count top entry.1 = some entry.2) :
    ¬ ∃ ended log last, (.ok (ended, log), last) ∈
        support ((played count top claim proof).run next) ∧
      ∀ entry ∈ log, named count top entry.1 = some entry.2 := by
  rintro ⟨_, again, last, there, is⟩
  exact other (same_again possible there ▸ is)

/-- After a run on one claim and proof, the verifier has a run on another in which it is given the
named function's answers, where it asks the hash at other bytes there. -/
theorem run_after {count top : Nat} {claim other : Bool} {proof given : List UInt8}
    {first : deployedAssembly.model.world.State}
    {ended : Except Ending (Val deployedAssembly.model.interpretation.carrier)}
    {log : Log deployedAssembly.model.interpretation}
    (possible : (.ok (ended, log), first) ∈
      support ((played count top claim proof).run deployedAssembly.model.world.initial))
    (apart : ∀ line ∈ (seen (ran count top other given (named count top))).2,
      line ∉ (seen (some (.ok (ended, log)))).2) :
    ∃ ended log last, (.ok (ended, log), last) ∈
        support ((played count top other given).run first) ∧
      ∀ entry ∈ log, named count top entry.1 = some entry.2 := by
  refine (run_iff count top other given).mpr fun _ asked goes entry among held holds => ?_
  rcases (Assembly.holds_last_iff assembly_valid remembers (asks_hash count top claim proof)
    possible).mp holds with before | inside
  · exact absurd before (Assembly.not_holds_initial assembly_valid remembers _ _)
  · rw [goes] at apart
    exact absurd (List.mem_map.mpr ⟨_, inside, rfl⟩) (apart _ (List.mem_map.mpr ⟨_, among, rfl⟩))

/-- A player of the game: it performs operations of the hash and samples of its own
(`Model.asked`). -/
abbrev Player (α : Type) : Type :=
  OracleComp (restrict deployedAssembly.model.interpretation
    (within deployedAssembly.model.asked)) α

/-- The run of a player in the world of the game. -/
def Player.played {α : Type} (player : Player α) :
    StateT deployedAssembly.model.world.State ProbComp α :=
  simulateQ (deployedAssembly.model.world.narrow deployedAssembly.model.asked_provided).handler
    player

/-- **A player that runs the published verifier by itself** on a claim and a proof: from every state
its run is that of the verifier in the game. -/
def Player.Verifies
    (player : Player (Except Ending (Val deployedAssembly.model.interpretation.carrier)))
    (count top : Nat) (claim : Bool) (proof : List UInt8) : Prop :=
  ∀ state, player.played.run state =
    (deployedAssembly.model.runs verifierCode [count, top] (given count top claim proof)).run state

/-- There is such a player at every claim and proof. -/
theorem exists_player (count top : Nat) (claim : Bool) (proof : List UInt8) :
    ∃ player : Player (Except Ending (Val deployedAssembly.model.interpretation.carrier)),
      player.Verifies count top claim proof :=
  Assembly.exists_player assembly_valid (asks_hash count top claim proof)

/-- What a run of the verifier leaves, a player that runs it by itself may leave. -/
theorem leaves_of_verifies
    {player : Player (Except Ending (Val deployedAssembly.model.interpretation.carrier))}
    {count top : Nat} {claim : Bool} {proof : List UInt8}
    (verifies : player.Verifies count top claim proof)
    {first last : deployedAssembly.model.world.State}
    {ended : Except Ending (Val deployedAssembly.model.interpretation.carrier)}
    {log : Log deployedAssembly.model.interpretation}
    (possible : (.ok (ended, log), last) ∈ support ((played count top claim proof).run first)) :
    (ended, last) ∈ support (player.played.run first) :=
  (congrArg (fun run => (ended, last) ∈ support run) (verifies first)).mpr
    (deployedAssembly.model.mem_support_runs _ _ _ possible)

/-- Code that says a message on the wire. It asks no service. -/
def saying : Process deployedAssembly.model.interpretation Unit :=
  perform ⟨Core.send, [], [.bool], rfl, (true, ())⟩

/-- **No player has the run of code that says a message**, since a player leaves the wire as it is.
So `Assembly.exists_player` is not a law of all code. -/
theorem no_player_says : ¬ ∃ player : Player (Except Ending Unit),
    ∀ state, player.played.run state =
      (Execution.run deployedAssembly.model.services saying).run state := by
  rintro ⟨player, same⟩
  let installed := (Ideal.together deployedAssembly.model.ideals).initial
  have heard : (Execution.run deployedAssembly.model.services saying).run
      deployedAssembly.model.world.initial =
        pure (.ok (), deployedAssembly.model.state [.bool true] [] installed) := by
    kernel_rfl
  have both := (Assembly.player_run assembly_valid player [] [] installed).symm.trans
    ((same deployedAssembly.model.world.initial).trans heard)
  obtain ⟨_, -, is⟩ := (Set.ext_iff.mp (support_map _ _) _).mp
    ((congrArg (fun run => _ ∈ support run) both).mpr
      ((Set.ext_iff.mp (support_pure _) _).mpr rfl))
  exact List.cons_ne_nil _ _ (congrArg (fun left => left.2.2.1) is).symm

/-- **After a player got other answers.** There is a player that runs the published verifier by
itself on the false claim, and a state that it may leave when each coin that it is given is zero.
The hash then holds answers that are not the named function's. From that state

- the verifier has a run on the true claim in which it is given the named function's answers, since
  it asks at other bytes, and that run ends with the verdict of the instance;
- it has none on that false claim and proof, since the hash holds the other answers.

The first is said of this state alone. From the state that a run with another answer on the true
claim leaves, there is none on it at that proof (`none_again`). -/
theorem after_other :
    ∃ (player : Player (Except Ending (Val deployedAssembly.model.interpretation.carrier)))
      (first : deployedAssembly.model.world.State), player.Verifies 2 255 false [1, 0, 1, 0] ∧
    (∃ ended log,
      (ended, first) ∈ support (player.played.run deployedAssembly.model.world.initial) ∧
      (.ok (ended, log), first) ∈
        support ((played 2 255 false [1, 0, 1, 0]).run deployedAssembly.model.world.initial) ∧
      ¬ ∀ entry ∈ log, named 2 255 entry.1 = some entry.2) ∧
    (∃ ended log last, (.ok (ended, log), last) ∈
        support ((played 2 255 true [2, 255, 1, 2, 255, 1]).run first) ∧
      (∀ entry ∈ log, named 2 255 entry.1 = some entry.2) ∧ verdict ended = some true) ∧
    ¬ ∃ ended log last, (.ok (ended, log), last) ∈
        support ((played 2 255 false [1, 0, 1, 0]).run first) ∧
      ∀ entry ∈ log, named 2 255 entry.1 = some entry.2 := by
  obtain ⟨ended, log, first, possible, goes⟩ := exists_zeros 2 255 false [1, 0, 1, 0]
  have facts : (seen (ran 2 255 false [1, 0, 1, 0] zeros)).1 = some true ∧
      ∀ line ∈ (seen (ran 2 255 true [2, 255, 1, 2, 255, 1] (named 2 255))).2,
        line ∉ (seen (ran 2 255 false [1, 0, 1, 0] zeros)).2 := by
    decide +kernel
  rw [goes] at facts
  have other : ¬ ∀ entry ∈ log, named 2 255 entry.1 = some entry.2 := fun is => by
    cases (rejected.symm.trans ((run_verdict 2 255 false [1, 0, 1, 0]).2.1 possible is)).trans
      facts.1
  obtain ⟨accepts, asked, last, there, is⟩ := run_after possible facts.2
  obtain ⟨player, verifies⟩ := exists_player 2 255 false [1, 0, 1, 0]
  exact ⟨player, first, verifies,
    ⟨ended, log, leaves_of_verifies verifies possible, possible, other⟩,
    ⟨accepts, asked, last, there, is,
      ((run_verdict 2 255 true [2, 255, 1, 2, 255, 1]).2.1 there is).symm.trans accepted⟩,
    none_again possible other⟩

/-! ## A verifier that stops -/

/-- What the verifier that stops is given of the false claim and no byte of a proof. -/
def stopped : List (Val deployedAssembly.model.interpretation.carrier) :=
  encodeAll deployedAssembly.model.interpretation.carrier _
    ((running stopping).given (claim := .bool) false [])

/-- **A verifier that stops has no verdict there, by the law of a run**: there is a run of it in the
game in which the hash answers as the named function, and that run stops. No statement is about its
instance, since a statement asks that every run ends with an acceptance or a rejection. -/
theorem stopping_verdict :
    (running stopping).verdict QuodLibrary.catalogue (written false) [] = none := by
  have formed : (running stopping).wellFormed QuodLibrary.catalogue = true := by decide +kernel
  have verifies : deployedAssembly.model.IsProgram stopping [2, 255] [.bytes, .bool, .bytes]
      (.tuple []) := ⟨by decide +kernel, by decide +kernel, rfl, rfl⟩
  obtain ⟨ended, log, last, possible, is⟩ :=
    Quod.Datum.Instance.exists_run formed meant verifies.1 stopped
  have stops : deployedAssembly.model.runs stopping [2, 255] stopped = pure (.error .stop) := by
    rw [Model.runs, show meaning deployedAssembly.model.interpretation stopping [2, 255] stopped =
      exit .stop from eq_exit_of_exitAt (by kernel_rfl)]
    exact Execution.run_exit _ _
  have ends : (ended, last) = (.error .stop, deployedAssembly.model.world.initial) :=
    (Set.ext_iff.mp (support_pure _) _).mp
      ((congrArg (fun run => (ended, last) ∈ support (run.run deployedAssembly.model.world.initial))
        stops).mp (deployedAssembly.model.mem_support_runs _ _ _ possible))
  cases ends
  exact Quod.Datum.Instance.verdict_of_run formed meant verifies rfl possible is

/-! ## What has no verdict -/

-- The published instance with a word changed that its deployment or its record has: another
-- language, and a name of the function that is not known. No claim and no proof has a verdict.
example (claim proof : List UInt8) : ({ deployed 2 255 with language := languageVersion + 1 } :
    Quod.Datum.Instance).verdict QuodLibrary.catalogue claim proof = none :=
  Instance.verdict_of_not_wellFormed (by decide +kernel) claim proof
example (claim proof : List UInt8) :
    (under (naming key% "sha2-256")).verdict QuodLibrary.catalogue claim proof = none :=
  Instance.verdict_of_not_wellFormed (by decide +kernel) claim proof

-- A deployment that does not carry the verifier: the line has another purpose than the one that the
-- verifier hashes, or the verifier hashes nothing and accepts.
example (claim proof : List UInt8) :
    (under elsewhere).verdict QuodLibrary.catalogue claim proof = none :=
  Instance.verdict_of_not_wellFormed (by decide +kernel) claim proof
example (claim proof : List UInt8) :
    (running (plain [.bytes, .bool, .bytes] Core.unit [] accept)).verdict QuodLibrary.catalogue
      claim proof = none :=
  Instance.verdict_of_not_wellFormed (by decide +kernel) claim proof

-- A deployment that means nothing, since two services answer one operation, at the catalogue at
-- which it is well formed. The published instance has a verdict at that catalogue too.
example : ((deployed 2 255).verdict doubled [1] [2, 255, 1, 2, 255, 1],
    answeredTwice.verdict doubled [1] [2, 255, 1, 2, 255, 1]) = (some true, none) := by
  decide +kernel

-- Verifiers in the scheme's line, of the true claim and no proof. The decision of the first
-- accepts. That of the others gives a Boolean, gives one where its type is that of the empty tuple,
-- and stops. All four instances are well formed.
example : [deciding Core.unit [] accept, answering, unchecked, stopping].map (fun verifier =>
    ((running verifier).wellFormed QuodLibrary.catalogue,
      (running verifier).verdict QuodLibrary.catalogue [1] [])) =
    [(true, some true), (true, none), (true, none), (true, none)] := by
  decide +kernel

/-- A verifier in the line that stops at the false claim and accepts the true one. -/
def halting : Resolved := deciding Core.unit []
  [.branch Core.unit .boolean 1 [.mk (.exit .stop :: accept) 0, .mk accept 0]]

-- A statement asks that every run ends with an acceptance or a rejection, so none is about its
-- instance, and the true claim has a verdict there.
example : ([[1], [0]].map fun claim =>
    (running halting).verdict QuodLibrary.catalogue claim []) = [some true, none] := by
  decide +kernel

/-- **No deployment that means something carries a verifier that may ask an operation of the core**,
such as the draw of a value or the coin of an interaction, whichever units the catalogue has: what
a verifier that is carried asks is what a unit declares, and no unit declares an operation of the
core. -/
theorem asking_never {catalogue : Demonstrandum.Catalogue} {choices : DeploymentChoices}
    {capacity : Nat} {v : Vocabulary} {a : Assembly v}
    (means : catalogue.assembly choices capacity = some ⟨v, a⟩) {verifier : Resolved}
    {key : OperationKey} (core : Ownership.available key = false)
    (asks : key ∈ verifier.signature.interface.keys) :
    catalogue.carries choices capacity verifier = false := by
  refine Bool.eq_false_iff.mpr fun carried => ?_
  obtain ⟨service, inside, provides⟩ :=
    List.mem_flatMap.mp (Catalogue.asks_services means carried key asks)
  exact absurd (core.symm.trans (Ownership.noncore
    (Assembly.routes (Catalogue.valid_of_assembly means))
    (List.mem_map_of_mem (f := Ideal.service) inside) provides)) Bool.false_ne_true

/-- A verifier with no line that draws bytes and accepts. -/
def drawn (count : Nat) : Resolved :=
  let byte : Ty := .bounded (.literal 256)
  plain [.bytes, .bool, .bytes] Core.unit [Core.sample.key]
    (List.replicate count (.op byte Core.sample.key ⟨[], [byte]⟩ []) ++ accept)

/-- A verifier with no line that may ask the coin of an interaction, asks nothing and accepts. -/
def hearing : Resolved := plain [.bytes, .bool, .bytes] Core.unit [Core.coin.key] accept

-- The model of the scheme runs each of them, so it is their interface that keeps them out.
example : [drawn 0, drawn 1, hearing].map (deployedAssembly.model.runsCode false [2, 255]) =
    [true, true, true] := by decide +kernel

/-- **A verifier that draws has no verdict**, at any catalogue, on any bytes. -/
theorem drawn_verdict (catalogue : Demonstrandum.Catalogue) (count : Nat)
    (claim proof : List UInt8) :
    (running (drawn count)).verdict catalogue claim proof = none := by
  by_contra given
  obtain ⟨formed, _, _, _, means, -⟩ :=
    Quod.Datum.Instance.of_verdict (Option.isSome_iff_ne_none.mpr given)
  have never := asking_never means (verifier := drawn count) (key := Core.sample.key) rfl
    (List.mem_singleton_self _)
  exact Bool.false_ne_true (never.symm.trans (Bool.and_eq_true_iff.mp formed).2)

-- The scheme's verifier at one natural in place of two.
example : ({ deployed 2 255 with naturals := [2] } : Quod.Datum.Instance).verdict
    QuodLibrary.catalogue [1] [2, 255, 1, 2, 255, 1] = none := by
  decide +kernel

-- Bytes that are no claim, with a proof that the verifier accepts of the true one: none, a byte
-- that is no Boolean, the true claim with a byte more, and in a longer form.
example : [[], [2], [1, 0], [129, 0]].all fun claim =>
    ((deployed 2 255).verdict QuodLibrary.catalogue claim [2, 255, 1, 2, 255, 1]).isNone := by
  decide +kernel

end

end QuodSchemesTests.RepeatedRound.Verdict
