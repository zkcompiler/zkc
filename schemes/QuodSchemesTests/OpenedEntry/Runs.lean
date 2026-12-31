module

public import Demonstrandum.Publication.Verdict
public import QuodSchemesTests.OpenedEntry.Refused
public import QuodSchemesTests.OpenedEntry.Verdict
import Demonstrandum.Bridge.World.Ownership
import Demonstrandum.Bridge.World.Total
import Demonstrandum.Semantics.Signature
import Demonstrandum.Statement.Published.Laws
import DemonstrandumTests.Support.KernelRfl

/-!
# A verdict and the runs of the game

**A run in the game ends with the verdict** where each answer that the verifier was given is the
named function's (`run_verdict`), at the published instance of the opened entry and from every
state. There is such a run from the first state. One answer of another function may give another
verdict (`other_verdict`).

**A player of the game can run the verifier by itself** (`exists_player`), since the verifier asks
the two hashes alone. No player has the run of code that says a message on the wire
(`no_player_says`).

**From the state that a run with another answer leaves**, the verifier has no run on the same claim
and proof in which each answer is the named function's (`none_again`): it asks at the same bytes,
and the hashes hold the other answers.

**On another claim it may have one** (`after_other`). There is a state with another answer, which a
player that ran the verifier on the false claim may leave, from which the verifier has such a run on
the true claim: it does not ask there what was answered otherwise.

**A verdict is of the units that the deployment names** (`verdict_units`): it is read at the
transport and the tree alone as at the whole library.

**What has no verdict**: an instance that is not well formed, one whose deployment means nothing and
one whose verifier is no program of its model; bytes that are no claim; and those at which a
verifier stops. That a stop is no acceptance is held by the tests of `stopping` and `halting`, and
by the law of a run, which reaches a verifier that stops (`stopping_verdict`). A verifier that draws
a value, which no function answers, is carried by no deployment that means something, whichever
units the catalogue has (`asking_never`), so it has no verdict either (`drawn_verdict`).
-/

namespace QuodSchemesTests.OpenedEntry.Runs

open Quod.Datum Demonstrandum OracleSpec OracleComp
open QuodSchemes.OpenedEntry QuodSchemes.OpenedEntry.Published
open QuodSchemesTests.OpenedEntry.Published (means lineWithTree agree)
open QuodSchemesTests.OpenedEntry.Refused QuodSchemesTests.OpenedEntry.Verdict

public section

/-- **The verdicts are of the units that the deployment names**: at the transport and the tree alone
each is the one at the library's catalogue. -/
theorem verdict_units (claim proof : List UInt8) :
    deployed.verdict lineWithTree claim proof =
      deployed.verdict QuodLibrary.catalogue claim proof :=
  (Instance.verdict_at_units agree claim proof).symm

-- With a unit that has the record of the transport and means nothing the instance has no verdict,
-- on the proof that is accepted either.
example : deployed.verdict mutedLine [1] proof = none := by decide +kernel

/-! ## The run in the game -/

/-- The bytes of a claim. -/
def written (claim : Bool) : List UInt8 := if claim then [1] else [0]

/-- What the verifier is given: the tag of the instance, a claim and a proof. -/
def given (claim : Bool) (proof : List UInt8) :
    List (Val assembly.model.interpretation.carrier) :=
  encodeAll assembly.model.interpretation.carrier _
    (deployed.given (claim := .bool) claim proof)

/-- How the verifier ends at a function, with its log. -/
def ran (claim : Bool) (proof : List UInt8)
    (answer : AnswerFunction assembly.model.interpretation) :
    Option (Except Ending (Except Ending (Val assembly.model.interpretation.carrier) ×
      Log assembly.model.interpretation)) :=
  (meaning assembly.model.interpretation verifierCode []
    (given claim proof)).logged.answered answer

/-- The runs of the verifier in the game, each with its log. -/
noncomputable def played (claim : Bool) (proof : List UInt8) :
    StateT assembly.model.world.State ProbComp (Except Ending (Except Ending
      (Val assembly.model.interpretation.carrier) ×
        Log assembly.model.interpretation)) :=
  assembly.model.logged verifierCode [] (given claim proof)

/-- The functions that the deployment names. -/
def named : AnswerFunction assembly.model.interpretation :=
  QuodLibrary.catalogue.answers deployed.deployment assembly.model.interpretation

/-- The verifier asks the hash of the line and that of the tree alone. -/
theorem asks_hashes (claim : Bool) (proof : List UInt8) :
    Effects.Only (assembly.model.ideals.flatMap (·.provides))
      (meaning assembly.model.interpretation verifierCode [] (given claim proof)) :=
  Assembly.asks_alone runsAt.verifies.1
    (Catalogue.asks_services runsAt.meant (Bool.and_eq_true_iff.mp runsAt.formed).2) _ _

/-- **Each run of the verifier in the game has a log, and ends with the verdict of the instance
where each answer in the log is the named function's**, from whatever state. There is such a run
from the first state. -/
theorem run_verdict (claim : Bool) (proof : List UInt8) :
    (∀ {ended first last}, (ended, last) ∈ support ((assembly.model.runs verifierCode
        [] (given claim proof)).run first) →
      ∃ log, (.ok (ended, log), last) ∈ support ((played claim proof).run first)) ∧
    (∀ {ended log first last},
      (.ok (ended, log), last) ∈ support ((played claim proof).run first) →
      (∀ entry ∈ log, named entry.1 = some entry.2) →
        deployed.verdict QuodLibrary.catalogue (written claim) proof = verdict ended) ∧
    ∃ ended log last, (.ok (ended, log), last) ∈
        support ((played claim proof).run assembly.model.world.initial) ∧
      ∀ entry ∈ log, named entry.1 = some entry.2 :=
  ⟨Assembly.exists_log assembly_valid (asks_hashes claim proof),
    Quod.Datum.Instance.verdict_of_run runsAt.formed runsAt.meant runsAt.verifies
      (by cases claim <;> rfl),
    Quod.Datum.Instance.exists_run runsAt.formed runsAt.meant runsAt.verifies.1 _⟩

/-- **The verifier has a run in which it is given the named function's answers** from each state in
which the hashes hold no other answer to what it asks at that function, and from no other state. -/
theorem run_iff (claim : Bool) (proof : List UInt8)
    {first : assembly.model.world.State} :
    (∃ ended log last, (.ok (ended, log), last) ∈
        support ((played claim proof).run first) ∧
      ∀ entry ∈ log, named entry.1 = some entry.2) ↔
      ∀ ended log, ran claim proof named = some (.ok (ended, log)) →
        ∀ entry ∈ log, ∀ held, assembly.Holds entry.1 held first → held = entry.2 :=
  Quod.Datum.Instance.exists_run_iff runsAt.formed runsAt.meant runsAt.verifies.1 _

/-! ## Another function -/

/-- The key of the hash of the line. -/
abbrev ofLine : OperationKey := (QuodLibrary.Transport.hash slot 3).key

/-- The named functions but for the hash of the line, whose every answer is 96 bytes of zero: the
position zero twice, and the natural zero. -/
def zeroed : AnswerFunction assembly.model.interpretation := fun operation =>
  if operation.declaration.key = ofLine then
    HashRule.reply assembly.model.interpretation.carrier operation.reply (List.replicate 96 0)
  else named operation

/-- The two hashes remember what they answered. -/
theorem remembers : ∀ service ∈ assembly.model.ideals, service.world.Remembers :=
  Catalogue.remembers_of_assembly runsAt.meant

theorem zeroed_answers (operation : Operation assembly.model.interpretation)
    (inside : operation.declaration.key ∈ assembly.model.ideals.flatMap (·.provides)) :
    (zeroed operation).isSome := by
  unfold zeroed
  split
  · next is =>
    obtain ⟨declaration, naturals, types, admitted, arguments⟩ := operation
    obtain rfl := declaration_of_key (QuodLibrary.Transport.hash slot 3) declaration naturals types
      admitted (by decide +kernel) (List.contains_iff_mem.mpr (List.mem_singleton.mpr is))
    exact Option.isSome_iff_exists.mpr
      ((HashRule.exists_reply_iff (count := 96) (by kernel_rfl) _).mpr List.length_replicate)
  · exact Quod.Datum.Instance.answers runsAt.formed runsAt.meant operation inside

/-- From the first state there is a run in which that function answers. -/
theorem exists_zeroed (claim : Bool) (proof : List UInt8) :
    ∃ ended log last, (.ok (ended, log), last) ∈
        support ((played claim proof).run assembly.model.world.initial) ∧
      ran claim proof zeroed = some (.ok (ended, log)) := by
  have only := asks_hashes claim proof
  obtain ⟨ended, log, goes⟩ := Process.exists_answered zeroed_answers only
  obtain ⟨last, possible⟩ := (Assembly.exists_logged_iff assembly_valid remembers only goes
    (first := assembly.model.world.initial)).mpr
      fun _ _ _ holds => absurd holds (Assembly.not_holds_initial assembly_valid remembers _ _)
  exact ⟨ended, log, last, possible, goes⟩

/-- The hash that is asked for an operation of a log, by its key, and the bytes that it is asked
at. -/
def line (entry : (operation : Operation assembly.model.interpretation) ×
      El assembly.model.interpretation.carrier operation.reply) :
    OperationKey × Option (List UInt8) :=
  (entry.1.declaration.key, HashRule.input assembly.model.interpretation
    (if entry.1.declaration.key = ofLine then lineUse else treeUse.use) entry.1)

/-- The verdict of a run, and which hash is asked in it at which bytes. -/
def seen (ran : Option (Except Ending (Except Ending
      (Val assembly.model.interpretation.carrier) ×
        Log assembly.model.interpretation))) :
    Option Bool × List (OperationKey × Option (List UInt8)) :=
  match ran with
  | some (.ok (ended, log)) => (verdict ended, log.map line)
  | _ => (none, [])

/-- **A run with one answer of another function**: from the first state the verifier has a run on
the false claim and the proof that opens a zero, in which the first answer is not the named
function's and each later one is. It accepts. On the true claim and that proof, at the named
functions, it does not ask what it asked first. -/
theorem exists_one_other : ∃ ended entry after last, (.ok (ended, entry :: after), last) ∈
      support ((played false proof).run assembly.model.world.initial) ∧
    named entry.1 ≠ some entry.2 ∧ (∀ other ∈ after, named other.1 = some other.2) ∧
      verdict ended = some true ∧ line entry ∉ (seen (ran true proof named)).2 := by
  obtain ⟨ended, log, last, possible, goes⟩ := exists_zeroed false proof
  have facts : (seen (ran false proof zeroed)).1 = some true ∧
      (seen (ran false proof zeroed)).2.map (·.1 == ofLine) = [true, false, false, false] ∧
        ∀ asked ∈ (seen (ran false proof zeroed)).2.head?,
          asked ∉ (seen (ran true proof named)).2 := by
    decide +kernel
  rw [goes] at facts
  obtain ⟨accepts, asked, fresh⟩ := facts
  obtain ⟨entry, after, rfl, -, rest⟩ :=
    List.map_eq_cons_iff.mp ((List.map_map (l := log)).symm.trans asked)
  have tree : ∀ other ∈ after, named other.1 = some other.2 := fun other among => by
    have apart := List.mem_map_of_mem (f := (·.1 == ofLine) ∘ line) among
    rw [rest] at apart
    have apart : (line other).1 ≠ ofLine := by simpa using apart
    exact (ite_eq_right apart).symm.trans
      (Process.answers_of_logged goes other (List.mem_cons_of_mem _ among))
  refine ⟨ended, entry, after, last, possible, fun is => ?_, tree, accepts, fresh _ rfl⟩
  have same := (run_verdict false proof).2.1 possible (List.forall_mem_cons.mpr ⟨is, tree⟩)
  cases (rejected.1.symm.trans same).trans accepts

/-- **One answer of another function, another verdict**: in a run in which the first answer is not
the named function's and each later one is, the verifier accepts the false claim and a proof, which
it rejects at the named functions. -/
theorem other_verdict : ∃ ended entry after last, (.ok (ended, entry :: after), last) ∈
      support ((played false proof).run assembly.model.world.initial) ∧
    named entry.1 ≠ some entry.2 ∧ (∀ other ∈ after, named other.1 = some other.2) ∧
      verdict ended = some true ∧
        deployed.verdict QuodLibrary.catalogue [0] proof = some false := by
  obtain ⟨ended, entry, after, last, possible, other, tree, accepts, -⟩ := exists_one_other
  exact ⟨ended, entry, after, last, possible, other, tree, accepts, rejected.1⟩

/-- **A run that is made again is the same run**: from the state that a run of the verifier leaves,
the verifier is given the same answers on the same claim and proof. -/
theorem same_again {claim : Bool} {proof : List UInt8}
    {first next last : assembly.model.world.State}
    {ended other : Except Ending (Val assembly.model.interpretation.carrier)}
    {log again : Log assembly.model.interpretation}
    (one : (.ok (ended, log), next) ∈ support ((played claim proof).run first))
    (two : (.ok (other, again), last) ∈ support ((played claim proof).run next)) :
    again = log := by
  classical
  have only := asks_hashes claim proof
  let answer : AnswerFunction assembly.model.interpretation := fun operation =>
    if holds : ∃ reply, assembly.Holds operation reply last then some holds.choose else none
  have own (entry : (operation : Operation assembly.model.interpretation) ×
      El assembly.model.interpretation.carrier operation.reply)
      (holds : assembly.Holds entry.1 entry.2 last) : answer entry.1 = some entry.2 :=
    have there : ∃ reply, assembly.Holds entry.1 reply last := ⟨_, holds⟩
    (dite_eq_left there).trans (congrArg some (there.choose_spec.unique holds))
  have before := Execution.answered_of_logged assembly.model.services one
    fun entry among => own entry ((Assembly.holds_last_iff assembly_valid remembers only two).mpr
      (.inl ((Assembly.holds_last_iff assembly_valid remembers only one).mpr (.inr among))))
  have after := Execution.answered_of_logged assembly.model.services two
    fun entry among => own entry ((Assembly.holds_last_iff assembly_valid remembers only two).mpr
      (.inr among))
  cases before.symm.trans after
  rfl

/-- **After a run that was given an answer of another function, no run on the same claim and proof
is given the named function's answers alone**, at every claim and from every state. -/
theorem none_again {claim : Bool} {proof : List UInt8}
    {first next : assembly.model.world.State}
    {ended : Except Ending (Val assembly.model.interpretation.carrier)}
    {log : Log assembly.model.interpretation}
    (possible : (.ok (ended, log), next) ∈ support ((played claim proof).run first))
    (other : ¬ ∀ entry ∈ log, named entry.1 = some entry.2) :
    ¬ ∃ ended log last, (.ok (ended, log), last) ∈
        support ((played claim proof).run next) ∧
      ∀ entry ∈ log, named entry.1 = some entry.2 := by
  rintro ⟨_, again, last, there, is⟩
  exact other (same_again possible there ▸ is)

/-- After a run on one claim and proof, the verifier has a run on another in which it is given the
named function's answers, where it does not ask there what another function answered in the
first. -/
theorem run_after {claim other : Bool} {proof given : List UInt8}
    {first : assembly.model.world.State}
    {ended : Except Ending (Val assembly.model.interpretation.carrier)}
    {log : Log assembly.model.interpretation}
    (possible : (.ok (ended, log), first) ∈
      support ((played claim proof).run assembly.model.world.initial))
    (apart : ∀ entry ∈ log, named entry.1 = some entry.2 ∨
      line entry ∉ (seen (ran other given named)).2) :
    ∃ ended log last, (.ok (ended, log), last) ∈
        support ((played other given).run first) ∧
      ∀ entry ∈ log, named entry.1 = some entry.2 := by
  refine (run_iff other given).mpr fun _ asked goes entry among held holds => ?_
  rcases (Assembly.holds_last_iff assembly_valid remembers (asks_hashes claim proof)
    possible).mp holds with before | inside
  · exact absurd before (Assembly.not_holds_initial assembly_valid remembers _ _)
  · rcases apart _ inside with is | apart
    · exact Option.some.inj (is.symm.trans (Process.answers_of_logged goes entry among))
    · rw [goes] at apart
      exact absurd (List.mem_map.mpr ⟨_, among, rfl⟩) apart

/-- A player of the game: it performs operations of the hashes and samples of its own
(`Model.asked`). -/
abbrev Player (α : Type) : Type :=
  OracleComp (restrict assembly.model.interpretation
    (within assembly.model.asked)) α

/-- The run of a player in the world of the game. -/
def Player.played {α : Type} (player : Player α) :
    StateT assembly.model.world.State ProbComp α :=
  simulateQ (assembly.model.world.narrow assembly.model.asked_provided).handler
    player

/-- **A player that runs the published verifier by itself** on a claim and a proof: from every state
its run is that of the verifier in the game. -/
def Player.Verifies
    (player : Player (Except Ending (Val assembly.model.interpretation.carrier)))
    (claim : Bool) (proof : List UInt8) : Prop :=
  ∀ state, player.played.run state =
    (assembly.model.runs verifierCode [] (given claim proof)).run state

/-- There is such a player at every claim and proof. -/
theorem exists_player (claim : Bool) (proof : List UInt8) :
    ∃ player : Player (Except Ending (Val assembly.model.interpretation.carrier)),
      player.Verifies claim proof :=
  Assembly.exists_player assembly_valid (asks_hashes claim proof)

/-- What a run of the verifier leaves, a player that runs it by itself may leave. -/
theorem leaves_of_verifies
    {player : Player (Except Ending (Val assembly.model.interpretation.carrier))}
    {claim : Bool} {proof : List UInt8}
    (verifies : player.Verifies claim proof)
    {first last : assembly.model.world.State}
    {ended : Except Ending (Val assembly.model.interpretation.carrier)}
    {log : Log assembly.model.interpretation}
    (possible : (.ok (ended, log), last) ∈ support ((played claim proof).run first)) :
    (ended, last) ∈ support (player.played.run first) :=
  (congrArg (fun run => (ended, last) ∈ support run) (verifies first)).mpr
    (assembly.model.mem_support_runs _ _ _ possible)

/-- Code that says a message on the wire. It asks no service. -/
def saying : Process assembly.model.interpretation Unit :=
  perform ⟨Core.send, [], [.bool], rfl, (true, ())⟩

/-- **No player has the run of code that says a message**, since a player leaves the wire as it is.
So `Assembly.exists_player` is not a law of all code. -/
theorem no_player_says : ¬ ∃ player : Player (Except Ending Unit),
    ∀ state, player.played.run state =
      (Execution.run assembly.model.services saying).run state := by
  rintro ⟨player, same⟩
  let installed := (Ideal.together assembly.model.ideals).initial
  have heard : (Execution.run assembly.model.services saying).run
      assembly.model.world.initial =
        pure (.ok (), assembly.model.state [.bool true] [] installed) := by
    kernel_rfl
  have both := (Assembly.player_run assembly_valid player [] [] installed).symm.trans
    ((same assembly.model.world.initial).trans heard)
  obtain ⟨_, -, is⟩ := (Set.ext_iff.mp (support_map _ _) _).mp
    ((congrArg (fun run => _ ∈ support run) both).mpr
      ((Set.ext_iff.mp (support_pure _) _).mpr rfl))
  exact List.cons_ne_nil _ _ (congrArg (fun left => left.2.2.1) is).symm

/-- **After a player got another answer.** There is a player that runs the published verifier by
itself on the false claim, and a state that it may leave after a run in which some answer is not the
named function's. The hashes then hold that answer. From that state

- the verifier has a run on the true claim in which it is given the named function's answers, since
  it does not ask there what was answered otherwise, and that run ends with the verdict of the
  instance;
- it has none on the false claim and that proof, since the hashes hold the other answer.

The first is said of this state alone. From the state that a run with another answer on the true
claim leaves, there is none on it at that proof (`none_again`). -/
theorem after_other :
    ∃ (player : Player (Except Ending (Val assembly.model.interpretation.carrier)))
      (first : assembly.model.world.State), player.Verifies false proof ∧
    (∃ ended log,
      (ended, first) ∈ support (player.played.run assembly.model.world.initial) ∧
      (.ok (ended, log), first) ∈
        support ((played false proof).run assembly.model.world.initial) ∧
      ¬ ∀ entry ∈ log, named entry.1 = some entry.2) ∧
    (∃ ended log last, (.ok (ended, log), last) ∈
        support ((played true proof).run first) ∧
      (∀ entry ∈ log, named entry.1 = some entry.2) ∧ verdict ended = some true) ∧
    ¬ ∃ ended log last, (.ok (ended, log), last) ∈
        support ((played false proof).run first) ∧
      ∀ entry ∈ log, named entry.1 = some entry.2 := by
  obtain ⟨ended, entry, after, first, possible, other, tree, -, fresh⟩ := exists_one_other
  have other : ¬ ∀ one ∈ entry :: after, named one.1 = some one.2 :=
    fun is => other (is entry List.mem_cons_self)
  obtain ⟨accepts, asked, last, there, is⟩ := run_after possible
    (List.forall_mem_cons.mpr ⟨.inr fresh, fun one among => .inl (tree one among)⟩)
  obtain ⟨player, verifies⟩ := exists_player false proof
  exact ⟨player, first, verifies,
    ⟨ended, _, leaves_of_verifies verifies possible, possible, other⟩,
    ⟨accepts, asked, last, there, is,
      ((run_verdict true proof).2.1 there is).symm.trans
        (by decide +kernel : deployed.verdict QuodLibrary.catalogue [1] proof = some true)⟩,
    none_again possible other⟩

/-! ## A verifier that stops -/

/-- What the verifier that stops is given of the false claim and no byte of a proof. -/
def stopped : List (Val assembly.model.interpretation.carrier) :=
  encodeAll assembly.model.interpretation.carrier _
    ((running stopping).given (claim := .bool) false [])

/-- **A verifier that stops has no verdict there, by the law of a run**: there is a run of it in the
game in which each hash answers as the named function, and that run stops. No statement is about its
instance, since a statement asks that every run ends with an acceptance or a rejection. -/
theorem stopping_verdict :
    (running stopping).verdict QuodLibrary.catalogue (written false) [] = none := by
  have formed : (running stopping).wellFormed QuodLibrary.catalogue = true := by decide +kernel
  have verifies : assembly.model.IsProgram stopping [] [.bytes, .bool, .bytes]
      (.tuple []) := ⟨by decide +kernel, by decide +kernel, rfl, rfl⟩
  obtain ⟨ended, log, last, possible, is⟩ :=
    Quod.Datum.Instance.exists_run formed means verifies.1 stopped
  have stops : assembly.model.runs stopping [] stopped = pure (.error .stop) := by
    rw [Model.runs, show meaning assembly.model.interpretation stopping [] stopped =
      exit .stop from eq_exit_of_exitAt (by kernel_rfl)]
    exact Execution.run_exit _ _
  have ends : (ended, last) = (.error .stop, assembly.model.world.initial) :=
    (Set.ext_iff.mp (support_pure _) _).mp
      ((congrArg (fun run => (ended, last) ∈ support (run.run assembly.model.world.initial))
        stops).mp (assembly.model.mem_support_runs _ _ _ possible))
  cases ends
  exact Quod.Datum.Instance.verdict_of_run formed means verifies rfl possible is

/-! ## What has no verdict -/

-- The published instance with a word changed that its deployment or its record has: another
-- language, and a name of the function that is not known. No claim and no proof has a verdict.
example (claim proof : List UInt8) : ({ deployed with language := languageVersion + 1 } :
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
example : (deployed.verdict doubled [1] proof,
    answeredTwice.verdict doubled [1] proof) = (some true, none) := by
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
example : [drawn 0, drawn 1, hearing].map (assembly.model.runsCode false []) =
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

-- The scheme's verifier at a natural, of which it takes none.
example : ({ deployed with naturals := [2] } : Quod.Datum.Instance).verdict
    QuodLibrary.catalogue [1] proof = none := by
  decide +kernel

-- Bytes that are no claim, with a proof that the verifier accepts of the true one: none, a byte
-- that is no Boolean, the true claim with a byte more, and in a longer form.
example : [[], [2], [1, 0], [129, 0]].all fun claim =>
    (deployed.verdict QuodLibrary.catalogue claim proof).isNone := by
  decide +kernel

end

end QuodSchemesTests.OpenedEntry.Runs
