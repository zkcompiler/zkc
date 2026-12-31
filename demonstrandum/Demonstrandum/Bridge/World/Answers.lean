module

public import Demonstrandum.Bridge.World.Held
public import Demonstrandum.Bridge.World.Services
public import Demonstrandum.Semantics.Logged
public import Demonstrandum.Statement.Coverage
import Demonstrandum.Semantics.Checked.EffectBound

/-!
# The runs of code whose services answer as a function

The services of an assembly are random functions. A run of code gets an answer from them that they
draw, or one that they hold since they gave it before. The log of the run has both
(`Model.logged`). The run of a model is that with its log, with the log left out
(`Model.runs_eq_logged`), so what is said here of a run with its log is said of a run that a game
has.

- **A run whose answers are those of a function is the run at the function**
  (`Execution.answered_of_logged`): it ends as `Process.answered` says, in whatever world and from
  whatever state.
- **What the services hold after a run** is what they held and the answers of its log
  (`Assembly.holds_last_iff`). So an answer that they held is what a run gets
  (`Assembly.eq_of_holds`).
- **The run at a function is a run in the game** from each state in which the services hold no other
  answer to what the process asks there, and from no other state (`Assembly.exists_logged_iff`). In
  the first state of a game they hold none (`Assembly.not_holds_initial`).

The last two are of services that remember what they answered (`World.Remembers`) and of a process
that asks them alone. Each run of such a process has a log (`Assembly.exists_log`). These are laws
of the runs that are possible, and none says how likely one is.

**A player of a game can run such a process by itself** (`Assembly.exists_player`), and its run is
that of the process. So what the runs of the process leave, a player may leave.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {v : Vocabulary} {I : Interpretation v}

namespace Ideal.Reference

variable {target other : Ideal I} {all : List (Ideal I)}

/-- The state of a service is the one to which it is set. -/
theorem get_set (ref : Reference target all) (state : (together all).State)
    (value : target.world.State) : ref.get (ref.set state value) = value := by
  induction ref with
  | here => rfl
  | there _ _ ih => exact ih state.2

/-- A state in which a service is set to where it is, is the same state. -/
theorem set_get (ref : Reference target all) (state : (together all).State) :
    ref.set state (ref.get state) = state := by
  induction ref with
  | here => rfl
  | there _ _ ih => exact congrArg (Prod.mk state.1) (ih state.2)

/-- Two references are one, or the second service stays where it is when the first is set. -/
theorem same_or_apart (one : Reference target all) (two : Reference other all) :
    (∃ same : other = target, same ▸ two = one) ∨
      ∀ (state : (together all).State) (value : target.world.State),
        two.get (one.set state value) = two.get state := by
  induction one with
  | here =>
    cases two with
    | here => exact .inl ⟨rfl, rfl⟩
    | there => exact .inr fun _ _ => rfl
  | there _ _ ih =>
    cases two with
    | here => exact .inr fun _ _ => rfl
    | there _ two =>
      rcases ih two with ⟨rfl, rfl⟩ | apart
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr fun state value => apart state.2 value

/-- Each service begins in its first state. -/
theorem get_initial (ref : Reference target all) :
    ref.get (together all).initial = target.world.initial := by
  induction ref with
  | here => rfl
  | there _ _ ih => exact ih

/-- The operations of services together are each of a service among them. -/
theorem exists_of_provides : {all : List (Ideal I)} → {operation : Operation I} →
    operation.declaration.key ∈ all.flatMap (·.provides) →
    ∃ (target : Ideal I) (_ : Reference target all),
      within target.provides operation = true
  | first :: rest, operation, inside => by
    rcases List.mem_append.mp (List.flatMap_cons ▸ inside) with here | later
    · exact ⟨first, .here rest, List.contains_iff_mem.mpr here⟩
    · obtain ⟨target, ref, provided⟩ := exists_of_provides later
      exact ⟨target, .there first ref, provided⟩

end Ideal.Reference

namespace Execution

variable {keys : List OperationKey} (base : World I keys) {α β : Type}

theorem run_map (change : α → β) (process : Process I α) :
    run base (change <$> process) = (·.map change) <$> run base process := by
  dsimp only [run]
  rw [simulateQ_map]
  exact ExceptT.run_map _ _

/-- **A run whose answers are those of a function ends as the process does at the function**, with
the same log, in whatever world and from whatever state. -/
theorem answered_of_logged {answer : AnswerFunction I} {process : Process I α}
    {first last : State base} {ended : Except Ending α} {log : Log I}
    (possible : (.ok (ended, log), last) ∈ support ((run base process.logged).run first))
    (given : ∀ entry ∈ log, answer entry.1 = some entry.2) :
    process.logged.answered answer = some (.ok (ended, log)) := by
  induction process using OracleComp.inductionOn generalizing first log with
  | pure value =>
    cases (Set.ext_iff.mp (support_pure _) _).mp possible
    rfl
  | query_bind node rest ih =>
    cases node with
    | inr which =>
      rw [Process.logged_exit_bind] at possible ⊢
      cases (Set.ext_iff.mp (support_pure _) _).mp possible
      rfl
    | inl operation =>
      rw [Process.logged_operation_bind] at possible
      have done := (congrArg (fun run => ((.ok (ended, log) : Except Ending _), last) ∈ support run)
        (run_perform_bind base operation _ first)).mp possible
      obtain ⟨⟨reply, next⟩, -, goes⟩ := (mem_support_bind_iff _ _ _).mp done
      cases reply with
      | error which => cases (Set.ext_iff.mp (support_pure _) _).mp goes
      | ok reply =>
        have goes := (congrArg (fun run => ((.ok (ended, log) : Except Ending _), last) ∈
          support (run.run next)) (run_map base _ (Process.logged (rest reply)))).mp goes
        rw [StateT.run_map] at goes
        obtain ⟨⟨_ | ⟨ended, log⟩, _⟩, there, same⟩ := (Set.ext_iff.mp (support_map _ _) _).mp goes
        · cases same
        · cases same
          obtain ⟨head, tail⟩ := List.forall_mem_cons.mp given
          refine (Process.answered_logged_operation_bind answer operation rest).trans ?_
          refine (congrArg (Option.bind · _) head).trans ?_
          exact congrArg (Option.map _) (ih reply there tail)

end Execution

namespace Model

variable (model : Model v) (entry : Resolved) (naturals : List Nat)
  (values : List (Val model.interpretation.carrier))

/-- **The run of an entry of a scheme under the model's world, with its log**: how the entry ends
beside each operation that it performed with the answer that it was given, in the order in which it
asked. A run in which the world refuses an operation has no log. -/
@[expose] noncomputable def logged : StateT model.world.State ProbComp
    (Except Ending (Except Ending (Val model.interpretation.carrier) ×
      Log model.interpretation)) :=
  Execution.run model.services (meaning model.interpretation entry naturals values).logged

/-- **The run of an entry is that with its log, with the log left out.** -/
theorem runs_eq_logged : model.runs entry naturals values =
    (fun ended => ended.bind (·.1)) <$> model.logged entry naturals values :=
  Process.run_logged _ _

/-- A run with a log is a run. -/
theorem mem_support_runs {first last : model.world.State}
    {ended : Except Ending (Val model.interpretation.carrier)}
    {log : Log model.interpretation}
    (possible : (.ok (ended, log), last) ∈
      support ((model.logged entry naturals values).run first)) :
    (ended, last) ∈ support ((model.runs entry naturals values).run first) := by
  rw [runs_eq_logged, StateT.run_map]
  exact (Set.ext_iff.mp (support_map _ _) _).mpr ⟨_, possible, rfl⟩

end Model

namespace Assembly

variable {a : Assembly v}

/-- The process of code that a model runs performs operations of the services alone, where the
code's interface has no other. -/
theorem asks_alone {code : Resolved} {naturals : List Nat}
    (runs : a.model.runsCode false naturals code = true)
    (asks : ∀ key ∈ code.signature.interface.keys, key ∈ a.model.ideals.flatMap (·.provides))
    (given : List Nat) (values : List (Val a.model.interpretation.carrier)) :
    Effects.Only (a.model.ideals.flatMap (·.provides))
      (meaning a.model.interpretation code given values) := by
  simp only [Model.runsCode, Bool.and_eq_true] at runs
  exact (Effects.of_checked a.model.interpretation false code runs.1.1 given values).mono asks

/-- **A player of a game can run code that asks the services alone.** A player performs what the
games let it ask (`Model.asked`), and the model's world answers it. From every state the run of the
player is that of the code. The law is not of all code, since a player leaves the wire as it is
(`Assembly.player_run`): the tests have code that says a message, and no player has its run
(`QuodSchemesTests.OpenedEntry.Runs.no_player_says`). -/
theorem exists_player (valid : a.valid = true) {α : Type}
    {process : Process a.model.interpretation α}
    (only : Effects.Only (a.model.ideals.flatMap (·.provides)) process) :
    ∃ player : OracleComp (restrict a.model.interpretation (within a.model.asked))
        (Except Ending α), ∀ state : a.model.world.State,
      (simulateQ (a.model.world.narrow a.model.asked_provided).handler player).run state =
        (Execution.run a.model.services process).run state := by
  induction process using OracleComp.inductionOn with
  | pure value => exact ⟨pure (.ok value), fun _ => rfl⟩
  | query_bind node rest ih =>
    cases node with
    | inr which =>
      exact ⟨pure (.error which), fun state =>
        (Execution.run_exit_bind a.model.services which rest state).symm⟩
    | inl operation =>
      have inside : within a.model.asked operation = true :=
        List.contains_iff_mem.mpr (.tail _ only.1)
      choose player same using fun reply => ih reply (only.2 reply)
      refine ⟨liftM ((restrict a.model.interpretation (within a.model.asked)).query
        ⟨operation, inside⟩) >>= player, fun state => ?_⟩
      obtain ⟨_, ref, provided⟩ := Ideal.Reference.exists_of_provides only.1
      refine Eq.trans ?_ (congrArg (StateT.run · state) (Execution.run_service_bind
        a.model.services operation (service_ordinary valid ref operation provided)
        (a.model.asked_provided _ inside) rest)).symm
      erw [simulateQ_query_bind]
      refine (StateT.run_bind (m := ProbComp) _ _ _).trans (Eq.trans (congrArg _
        (funext fun answer => same answer.1 answer.2)) ?_)
      rfl

/-- **The services hold an answer to an operation** in a state of the model's world: the operation
is one of theirs, and code that performs it gets that answer for certain and leaves the state as it
was. -/
@[expose] def Holds (a : Assembly v) (operation : Operation a.model.interpretation)
    (reply : El a.model.interpretation.carrier operation.reply) (state : a.model.world.State) :
    Prop :=
  operation.declaration.key ∈ a.model.ideals.flatMap (·.provides) ∧
    (Execution.run a.model.services (perform operation)).run state = pure (.ok reply, state)

/-- The services hold an answer where the one that provides the operation does. -/
theorem holds_iff (valid : a.valid = true) {target : Ideal a.model.interpretation}
    (ref : Ideal.Reference target a.model.ideals) {operation : Operation a.model.interpretation}
    (inside : within target.provides operation = true)
    {reply : El a.model.interpretation.carrier operation.reply}
    {said : List (Val a.model.interpretation.carrier)} {sent : List (Sent a.model.interpretation)}
    {installed : (Ideal.together a.model.ideals).State} :
    a.Holds operation reply (a.model.state said sent installed) ↔
      target.world.Holds ⟨operation, inside⟩ reply (ref.get installed) := by
  have provided : operation.declaration.key ∈ a.model.ideals.flatMap (·.provides) :=
    List.mem_flatMap.mpr ⟨target, ref.mem, List.contains_iff_mem.mp inside⟩
  refine (and_iff_right provided).trans ?_
  have step := run_service_bind valid ref operation inside pure said sent installed
  rw [bind_pure] at step
  rw [step]
  refine (OracleComp.bind_eq_pure_iff _ _ _).trans ?_
  constructor
  · rintro ⟨⟨given, after⟩, is, same⟩
    have both := Prod.ext_iff.mp ((OracleComp.pure_inj _ _).mp same)
    have there : ref.set installed after = installed :=
      congrArg (fun state : a.model.world.State => state.services.2.2.2) both.2
    rw [World.Holds, is, ← Except.ok.inj both.1, ← there, ref.get_set]
    rfl
  · exact fun held => ⟨(reply, ref.get installed), held, congrArg
      (fun installed => (pure (.ok reply, a.model.state said sent installed) :
        ProbComp (Except Ending _ × a.model.world.State))) (ref.set_get installed)⟩

/-- The services hold one answer to an operation at the most. -/
theorem Holds.unique {operation : Operation a.model.interpretation}
    {reply other : El a.model.interpretation.carrier operation.reply} {state : a.model.world.State}
    (one : a.Holds operation reply state) (two : a.Holds operation other state) : reply = other :=
  Except.ok.inj (Prod.ext_iff.mp ((OracleComp.pure_inj _ _).mp (one.2.symm.trans two.2))).1

variable (valid : a.valid = true)
  (remembers : ∀ service ∈ a.model.ideals, service.world.Remembers)

include valid in
/-- **A run with its log of a process that asks a service first**: the service gives an answer, and
the rest runs from the state in which that leaves the service. -/
theorem logged_service_bind_iff {target : Ideal a.model.interpretation}
    (ref : Ideal.Reference target a.model.ideals) {operation : Operation a.model.interpretation}
    (inside : within target.provides operation = true) {α : Type}
    {rest : (signature a.model.interpretation).Range (.inl operation) →
      Process a.model.interpretation α}
    {said : List (Val a.model.interpretation.carrier)} {sent : List (Sent a.model.interpretation)}
    {installed : (Ideal.together a.model.ideals).State} {ended : Except Ending α}
    {log : Log a.model.interpretation} {last : a.model.world.State} :
    (.ok (ended, log), last) ∈ support ((Execution.run a.model.services
        (Process.logged (liftM ((signature a.model.interpretation).query (.inl operation)) >>=
          rest))).run (a.model.state said sent installed)) ↔
      ∃ (reply : El a.model.interpretation.carrier operation.reply) (after : target.world.State)
        (later : Log a.model.interpretation),
        (reply, after) ∈
          support ((target.world.handler ⟨operation, inside⟩).run (ref.get installed)) ∧
        (.ok (ended, later), last) ∈ support ((Execution.run a.model.services
          (rest reply).logged).run (a.model.state said sent (ref.set installed after))) ∧
        log = ⟨operation, reply⟩ :: later := by
  rw [Process.logged_operation_bind]
  refine (Iff.of_eq (congrArg
    (fun run => ((.ok (ended, log) : Except Ending _), last) ∈ support run)
    (run_service_bind valid ref operation inside _ said sent installed))).trans ?_
  refine (mem_support_bind_iff _ _ _).trans ?_
  have after_step (reply) (after : target.world.State) :
      ((.ok (ended, log) : Except Ending _), last) ∈ support ((Execution.run a.model.services
        ((fun result : Except Ending α × Log a.model.interpretation =>
          (result.1, ⟨operation, reply⟩ :: result.2)) <$> (rest reply).logged)).run
            (a.model.state said sent (ref.set installed after))) ↔
      ∃ later, (.ok (ended, later), last) ∈ support ((Execution.run a.model.services
          (rest reply).logged).run (a.model.state said sent (ref.set installed after))) ∧
        log = ⟨operation, reply⟩ :: later := by
    refine (Iff.of_eq (congrArg
      (fun run => ((.ok (ended, log) : Except Ending _), last) ∈ support (StateT.run run _))
      (Execution.run_map a.model.services _ (Process.logged (rest reply))))).trans ?_
    refine (Iff.of_eq (congrArg
      (fun run => ((.ok (ended, log) : Except Ending _), last) ∈ support run)
      (StateT.run_map _ _ _))).trans ?_
    refine (Set.ext_iff.mp (support_map _ _) _).trans ?_
    constructor
    · rintro ⟨⟨_ | ⟨ended, later⟩, _⟩, there, same⟩
      · cases same
      · cases same
        exact ⟨later, there, rfl⟩
    · rintro ⟨later, there, rfl⟩
      exact ⟨(.ok (ended, later), last), there, rfl⟩
  constructor
  · rintro ⟨⟨reply, after⟩, step, goes⟩
    obtain ⟨later, there, same⟩ := (after_step reply after).mp goes
    exact ⟨reply, after, later, step, there, same⟩
  · rintro ⟨reply, after, later, step, there, same⟩
    exact ⟨(reply, after), step, (after_step reply after).mpr ⟨later, there, same⟩⟩

include valid in
/-- **Every run of a process that asks the services alone has a log**, since the world refuses none
of its operations. -/
theorem exists_log {α : Type} {process : Process a.model.interpretation α}
    (only : Effects.Only (a.model.ideals.flatMap (·.provides)) process)
    {first last : a.model.world.State} {ended : Except Ending α}
    (possible : (ended, last) ∈ support ((Execution.run a.model.services process).run first)) :
    ∃ log, (.ok (ended, log), last) ∈
      support ((Execution.run a.model.services process.logged).run first) := by
  induction process using OracleComp.inductionOn generalizing first with
  | pure value =>
    cases (Set.ext_iff.mp (support_pure _) _).mp possible
    exact ⟨[], (Set.ext_iff.mp (support_pure _) _).mpr rfl⟩
  | query_bind node rest ih =>
    cases node with
    | inr which =>
      have done := (congrArg (fun run => (ended, last) ∈ support run)
        (Execution.run_exit_bind a.model.services which rest first)).mp possible
      cases (Set.ext_iff.mp (support_pure _) _).mp done
      rw [Process.logged_exit_bind]
      exact ⟨[], (Set.ext_iff.mp (support_pure _) _).mpr rfl⟩
    | inl operation =>
      obtain ⟨target, ref, inside⟩ := Ideal.Reference.exists_of_provides only.1
      obtain ⟨said, sent, installed, rfl⟩ := a.model.state_cases first
      have done := (congrArg (fun run => (ended, last) ∈ support run)
        (run_service_bind valid ref operation inside rest said sent installed)).mp possible
      obtain ⟨⟨reply, after⟩, step, goes⟩ := (mem_support_bind_iff _ _ _).mp done
      obtain ⟨log, there⟩ := ih reply (only.2 reply) goes
      exact ⟨_, (logged_service_bind_iff valid ref inside).mpr
        ⟨reply, after, log, step, there, rfl⟩⟩

include valid remembers

/-- **In the first state of a game the services hold no answer.** -/
theorem not_holds_initial (operation : Operation a.model.interpretation)
    (reply : El a.model.interpretation.carrier operation.reply) :
    ¬ a.Holds operation reply a.model.world.initial := by
  intro holds
  obtain ⟨target, ref, inside⟩ := Ideal.Reference.exists_of_provides holds.1
  have held := (holds_iff valid ref inside (said := []) (sent := [])
    (installed := (Ideal.together a.model.ideals).initial)).mp holds
  rw [ref.get_initial] at held
  exact (remembers target ref.mem).fresh _ _ held

/-- When a service has answered, the services hold that answer and what they held, and nothing
else. -/
theorem holds_after_iff {target : Ideal a.model.interpretation}
    (ref : Ideal.Reference target a.model.ideals) {operation : Operation a.model.interpretation}
    (inside : within target.provides operation = true)
    {said : List (Val a.model.interpretation.carrier)} {sent : List (Sent a.model.interpretation)}
    {installed : (Ideal.together a.model.ideals).State}
    {reply : El a.model.interpretation.carrier operation.reply} {after : target.world.State}
    (step : (reply, after) ∈
      support ((target.world.handler ⟨operation, inside⟩).run (ref.get installed)))
    {other : Operation a.model.interpretation}
    {held : El a.model.interpretation.carrier other.reply} :
    a.Holds other held (a.model.state said sent (ref.set installed after)) ↔
      a.Holds other held (a.model.state said sent installed) ∨
        (⟨other, held⟩ : (operation : Operation a.model.interpretation) ×
          El a.model.interpretation.carrier operation.reply) = ⟨operation, reply⟩ := by
  constructor
  · intro holds
    obtain ⟨_, two, within⟩ := Ideal.Reference.exists_of_provides holds.1
    have there := (holds_iff valid two within).mp holds
    rcases ref.same_or_apart two with ⟨rfl, rfl⟩ | apart
    · rw [two.get_set] at there
      rcases ((remembers _ two.mem).after step _ _).mp there with before | same
      · exact .inl ((holds_iff valid two within).mpr before)
      · cases same
        exact .inr rfl
    · rw [apart] at there
      exact .inl ((holds_iff valid two within).mpr there)
  · rintro (holds | same)
    · obtain ⟨_, two, within⟩ := Ideal.Reference.exists_of_provides holds.1
      have there := (holds_iff valid two within).mp holds
      refine (holds_iff valid two within).mpr ?_
      rcases ref.same_or_apart two with ⟨rfl, rfl⟩ | apart
      · rw [two.get_set]
        exact ((remembers _ two.mem).after step _ _).mpr (.inl there)
      · rw [apart]
        exact there
    · cases same
      refine (holds_iff valid ref inside).mpr ?_
      rw [ref.get_set]
      exact ((remembers _ ref.mem).after step _ _).mpr (.inr rfl)

variable {α : Type} {process : Process a.model.interpretation α}
  (only : Effects.Only (a.model.ideals.flatMap (·.provides)) process)
  {ended : Except Ending α} {log : Log a.model.interpretation}

include only

/-- **After a run the services hold what they held and the answers of its log, and nothing else.**
The process asks the services alone. -/
theorem holds_last_iff {first last : a.model.world.State}
    (possible : (.ok (ended, log), last) ∈
      support ((Execution.run a.model.services process.logged).run first))
    {operation : Operation a.model.interpretation}
    {reply : El a.model.interpretation.carrier operation.reply} :
    a.Holds operation reply last ↔ a.Holds operation reply first ∨ ⟨operation, reply⟩ ∈ log := by
  induction process using OracleComp.inductionOn generalizing first log with
  | pure value =>
    cases (Set.ext_iff.mp (support_pure _) _).mp possible
    simp
  | query_bind node rest ih =>
    cases node with
    | inr which =>
      rw [Process.logged_exit_bind] at possible
      cases (Set.ext_iff.mp (support_pure _) _).mp possible
      simp
    | inl asked =>
      obtain ⟨target, ref, inside⟩ := Ideal.Reference.exists_of_provides only.1
      obtain ⟨said, sent, installed, rfl⟩ := a.model.state_cases first
      obtain ⟨given, after, later, step, there, rfl⟩ :=
        (logged_service_bind_iff valid ref inside).mp possible
      refine (ih given (only.2 given) there).trans ?_
      refine (or_congr_left (holds_after_iff valid remembers ref inside step)).trans ?_
      exact or_assoc.trans (or_congr_right List.mem_cons.symm)

/-- **An answer that the services held is what a run gets**: at an operation to which they held an
answer, each answer in the log of the run is that one. -/
theorem eq_of_holds {first last : a.model.world.State}
    (possible : (.ok (ended, log), last) ∈
      support ((Execution.run a.model.services process.logged).run first))
    {entry : (operation : Operation a.model.interpretation) ×
      El a.model.interpretation.carrier operation.reply} (among : entry ∈ log)
    {held : El a.model.interpretation.carrier entry.1.reply}
    (holds : a.Holds entry.1 held first) : held = entry.2 :=
  Holds.unique ((holds_last_iff valid remembers only possible).mpr (.inl holds))
    ((holds_last_iff valid remembers only possible).mpr (.inr among))

/-- **The run at a function is a run in the game** from each state in which the services hold no
other answer to what the process asks there, and from no other state. The process asks the services
alone. -/
theorem exists_logged_iff {answer : AnswerFunction a.model.interpretation}
    (goes : process.logged.answered answer = some (.ok (ended, log)))
    {first : a.model.world.State} :
    (∃ last, (.ok (ended, log), last) ∈
        support ((Execution.run a.model.services process.logged).run first)) ↔
      ∀ entry ∈ log, ∀ held, a.Holds entry.1 held first → held = entry.2 := by
  refine ⟨fun ⟨_, possible⟩ _ among _ holds =>
    eq_of_holds valid remembers only possible among holds, fun free => ?_⟩
  induction process using OracleComp.inductionOn generalizing first log with
  | pure value =>
    cases goes
    exact ⟨first, (Set.ext_iff.mp (support_pure _) _).mpr rfl⟩
  | query_bind node rest ih =>
    cases node with
    | inr which =>
      rw [Process.logged_exit_bind] at goes ⊢
      cases goes
      exact ⟨first, (Set.ext_iff.mp (support_pure _) _).mpr rfl⟩
    | inl operation =>
      obtain ⟨reply, answered, goes⟩ := Option.bind_eq_some_iff.mp
        ((Process.answered_logged_operation_bind answer operation rest).symm.trans goes)
      obtain ⟨_ | ⟨ended, log⟩, there, same⟩ := Option.map_eq_some_iff.mp goes
      · cases same
      cases same
      obtain ⟨here, later⟩ := List.forall_mem_cons.mp free
      obtain ⟨target, ref, inside⟩ := Ideal.Reference.exists_of_provides only.1
      obtain ⟨said, sent, installed, rfl⟩ := a.model.state_cases first
      obtain ⟨after, step⟩ := (remembers target ref.mem).free (operation := ⟨operation, inside⟩)
        fun held holds => here held ((holds_iff valid ref inside).mpr holds)
      obtain ⟨last, possible⟩ := ih reply (only.2 reply) there
        (first := a.model.state said sent (ref.set installed after))
        fun entry among held holds => by
          rcases (holds_after_iff valid remembers ref inside step).mp holds with before | same
          · exact later entry among held before
          · have own : answer entry.1 = some held := by
              obtain ⟨other, given⟩ := entry
              cases same
              exact answered
            exact Option.some.inj (own.symm.trans (Process.answers_of_logged there entry among))
      exact ⟨last, (logged_service_bind_iff valid ref inside).mpr
        ⟨reply, after, log, step, possible, rfl⟩⟩

end Assembly

end

end Demonstrandum
