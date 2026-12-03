import Zkc.Core.Process.Paths
import Zkc.Core.World.Restricted
import Zkc.Core.World.RunsAsPaths
import Zkc.Core.World.Retry
import Zkc.Core.World.AttemptsThrough
import Zkc.Tests.Core.Channels

/-!
The retry as a function, a role's part of a run, and paths under a channel, on processes of the
tests.

The retry: a process whose attempt aborts below the number 2 (`aborting`). Alone against a
source that answers every natural by `0`, the attempts at the numbers 0 and 1 stop inside the
body with `abort` and the attempt at 2 returns, so by `Program.retry_returns` the retry of three
attempts returns (`aborting_retried`); the attempt begins once, so the attempt at a number is
the process at the constant numbering (`aborting_at_numbering`). From the protocol of that
process at the numbering 2, run against the source, to the owner's retry
(`aborting_from_protocol`); that protocol stops naming its owner, also under numberings, and
the owner stops with it (`aborting_blames`, `aborting_owner_stops`). With one attempt allowed,
or none, the retry stops `exhausted` at the attempt (`aborting_exhausts`); an abort after the
end of the body is not retried (`abortsAfter_not_retried`). Two retries, the inner attempt's
applied first, put the outer
attempt's frame in front, as two numberings composed with the inner one above do
(`nested_retries`); with an inner attempt that aborts once the same holds at the attempts that
returned, and in the other order the outer retry takes the abort and its attempts run out
(`inner_retry_first`, `outer_retry_first`); the two numberings composed are one under the other
(`numberings_composed`). An end of another attempt does not close a numbered body
(`outer_alone`). A line above the retry starts each attempt as it was at the attempt,
and a line below it keeps what the failed attempts did (`kept_below_restored_above`). A line
that lets attempts through commutes with a numbering, and the retry around a process under it
returns from the process's own attempts under it (`talking_under_at`,
`talking_retried_under`); a line that asks a private coin of its own does neither, and the two
orders differ (`own_coin_does_not_commute`); the line that counts the private coins changes
its state at an effect of an attempt and is not one by the definition either. A process that
aborts after the end of its body, or before its attempt, has an abort that is not the body's
(`abortsAfter_not_inside`, `abort_outside_is_not_inside`); one that reads the attempt's number
after the end of the body aborts at the number 0 and returns at the number 1, and its retry
stops with the abort, so the retry's statement at numbers needs that every abort is the body's
(`abort_outside_is_not_inside`). Under a line that lets attempts through and aborts
after the body, a process whose aborts are the body's has an abort that is not, and its retry
stops with the line's abort though the attempts at the numbers 0 and 1 abort and return: the
statement under a line needs that the line does not abort (`line_abort_control`,
`line_abort_not_inside`).

A role's part of a run: the run of `shown`, resolved as written, against the source restricts to the
owner's run, which gave the message (`shown_restricted`), and that run is a returning path of the
owner's process with its one give (`shown_served_path`). A path under a channel taken apart: the
returning path of `shown` under the counting channel is a path of `shown` and what the channel
carried (`shown_carried`); a stopping path of a process that stops after one effect is the process's
stop and what the channel carried before it (`stopping_carried`).
-/

namespace Zkc.Core.RetryTests
open Zkc.Core Zkc.Core.Shapes Zkc.Core.AttemptMarksTests Zkc.Core.ChannelsTests

/-- The source that answers every natural by `0`, and nothing else. -/
def zeros : Source plainModel := fun _ τ =>
  match τ with
  | .nat => some (0 : Nat)
  | _ => Option.none

/-- The site of the attempt. -/
def attemptSite : Site := ⟨[], ⟨2⟩⟩

/-- A role's process: one attempt, which draws a private coin and aborts below the number 2. -/
def aborting : Program plainModel Unit :=
  .call (.begin ⟨[], ⟨2⟩⟩) fun n =>
  .call (.own (.coin ()) [] ⟨[], ⟨3⟩⟩ [] .nil .nat) fun _ =>
  if n < 2 then .halt (.declared .abort ⟨[], ⟨4⟩⟩) else
  .call (.settle ⟨[], ⟨2⟩⟩) fun _ => .done ()

/-- **The retry returns**: the attempts 0 and 1 stop inside the body with `abort`, the attempt
2 returns, and three attempts are allowed. -/
theorem aborting_retried :
    ∃ record, Alone plainModel zeros 0 (Program.retry plainModel attemptSite 3 aborting) record
      (.returned ()) :=
  Program.retry_returns attemptSite (k := 2) (by decide) aborting
    (fun j below => by
      have cases : j = 0 ∨ j = 1 := by omega
      rcases cases with rfl | rfl
      · exact ⟨_, _, .own (v := (0 : Nat)) rfl .halt, rfl⟩
      · exact ⟨_, _, .own (v := (0 : Nat)) rfl .halt, rfl⟩)
    ⟨_, .own (v := (0 : Nat)) rfl .done⟩

/-- The marks of the tests' processes are at the attempt's site. -/
theorem at_attemptSite : (⟨[], ⟨2⟩⟩ : Occurrence).site = attemptSite := rfl

/-- The attempt begins once, and every abort is the body's. -/
theorem aborting_once : Program.AbortsInside plainModel attemptSite aborting := by
  refine Program.beginsOnce_begin.mpr ?_
  rw [ite_eq_left at_attemptSite]
  intro n
  refine (Program.endsOnce_call (by intro _ eq; cases eq)).mpr fun v => ?_
  by_cases low : n < 2
  · simp only [low, ite_true]; trivial
  · simp only [low, ite_false]
    refine Program.endsOnce_settle.mpr ?_
    rw [ite_eq_left at_attemptSite]
    exact trivial

/-- **So the attempt at the number `k` is the process at the constant numbering `k`.** -/
theorem aborting_at_numbering (k : Nat) :
    (Program.firstAttemptAt plainModel attemptSite 3 k aborting).mapHalt Prod.snd =
      Program.atAttempts plainModel attemptSite (fun _ => k) aborting :=
  Program.firstAttemptAt_eq_atAttempts attemptSite 3 k aborting_once

/-- The protocol of `aborting`, with the marks of its attempt. -/
def abortingMarked : Marked plainModel Unit :=
  .call (.begin 0 ⟨[], ⟨2⟩⟩) fun n =>
  .call (.event (.given (.coin ()) 0 [] ⟨[], ⟨3⟩⟩ [] .nil .nat)) fun _ =>
  if n < 2 then .halt ([0], .declared .abort ⟨[], ⟨4⟩⟩) else
  .call (.settle 0 ⟨[], ⟨2⟩⟩) fun _ => .done ()

/-- `aborting` is the owner's process of that protocol, at every number. -/
theorem aborting_projects :
    MProj plainModel 0 (fun (_ _ : Unit) => True) abortingMarked aborting :=
  .begun fun n => .owned fun _ => by
    by_cases low : n < 2
    · simp only [low, ite_true]; exact .stopsHere (by decide)
    · simp only [low, ite_false]; exact .settled (.done trivial)

/-- **From the protocol at a numbering to the retry**: the protocol at the numbering 2 runs
against the source and returns, the owner gets no message in that run, and its attempts 0 and
1 abort inside the body; so the owner's retry of three attempts, alone against the source,
returns what the protocol returned (`Proj.retry_returns`). -/
theorem aborting_from_protocol :
    ∃ b : Unit, True ∧ ∃ record,
      Alone plainModel zeros 0 (Program.retry plainModel attemptSite 3 aborting) record
        (.returned b) :=
  Proj.retry_returns (k := 2) (a := ())
    (events := [.given (.coin ()) 0 [] ⟨[.attempt ⟨2⟩ 2], ⟨3⟩⟩ .nat (0 : Nat)])
    (MProj.atAttempts attemptSite (fun _ => 2) aborting_projects) aborting_once (by decide)
    (show GRun plainModel zeros
      (.call (.given (.coin ()) 0 [] ⟨[.attempt ⟨2⟩ 2], ⟨3⟩⟩ [] .nil .nat) fun _ => .done ()) _ _
      from .given rfl .done)
    (fun _ mem => nomatch mem)
    (fun j below => by
      have cases : j = 0 ∨ j = 1 := by omega
      rcases cases with rfl | rfl
      · exact ⟨_, _, .own (v := (0 : Nat)) rfl .halt, rfl⟩
      · exact ⟨_, _, .own (v := (0 : Nat)) rfl .halt, rfl⟩)

/-- **Whom the protocol blames under its numberings.** `abortingMarked` stops naming its
owner, the role 0; under two numberings composed, which blame a role, it still stops only
naming that role (`Channel.Blames.over`, `Channel.Blames.run`). -/
theorem aborting_blames :
    (((Numbering.onProtocol plainModel attemptSite 0 fun _ => 0).over
        (Numbering.onProtocol plainModel ⟨[], ⟨7⟩⟩ 0 fun _ => 0)).run abortingMarked
          (Option.none, Option.none)).Each
      (fun _ _ => True) (fun _ => True) (fun _ => True) (Blame [0]) :=
  ((Numbering.blames attemptSite 0 _ [0]).over (Numbering.blames ⟨[], ⟨7⟩⟩ 0 _ [0])).run
    abortingMarked _ ⟨trivial, fun n _ => ⟨trivial, fun _ _ => by
      by_cases low : n < 2
      · simp only [low, ite_true]; exact ⟨by decide, by decide⟩
      · simp only [low, ite_false]; exact ⟨trivial, fun _ _ => trivial⟩⟩⟩

/-- **The owner, which that stop names, stops with it**, whatever its process was related as
(`MProj.stops_named`). -/
theorem aborting_owner_stops {q : Program plainModel Unit}
    (h : MProj plainModel 0 (fun (_ _ : Unit) => True)
      (.halt ([0], .declared .abort ⟨[], ⟨4⟩⟩)) q) :
    q = .halt (.declared .abort ⟨[], ⟨4⟩⟩) :=
  MProj.stops_named plainModel h (by decide)

/-! ### What the retried process did -/

/-- What a role's process does, while every coin is `0` and every beginning that is left is
answered `0`: its effects in order, and how it ends. -/
inductive Did where
  | coin (at_ : Occurrence)
  | gave (at_ : Occurrence)
  | began (at_ : Occurrence)
  | settled (at_ : Occurrence)
  | waits
deriving DecidableEq

/-- The effects of a process in order, and its stop if it stops. -/
def trace {A : Type} : Program plainModel A → List Did × Option Stop
  | .call (.own (.coin _) _ at_ _ _ .nat) k =>
      let rest := trace (k (0 : Nat)); (.coin at_ :: rest.1, rest.2)
  | .call (.give _ _ at_ _ _) k => let rest := trace (k ()); (.gave at_ :: rest.1, rest.2)
  | .call (.begin at_) k => let rest := trace (k 0); (.began at_ :: rest.1, rest.2)
  | .call (.settle at_) k => let rest := trace (k ()); (.settled at_ :: rest.1, rest.2)
  | .done _ => ([], Option.none)
  | .halt why => ([], some why)
  | _ => ([.waits], Option.none)

/-- The attempt returns, and then the process aborts after the end of the body. -/
def abortsAfter : Program plainModel Unit :=
  .call (.begin ⟨[], ⟨2⟩⟩) fun _ =>
  .call (.own (.coin ()) [] ⟨[], ⟨3⟩⟩ [] .nil .nat) fun _ =>
  .call (.settle ⟨[], ⟨2⟩⟩) fun _ =>
  .call (.own (.coin ()) [] ⟨[], ⟨5⟩⟩ [] .nil .nat) fun _ =>
  .halt (.declared .abort ⟨[], ⟨6⟩⟩)

/-- **What the retry does on the process that aborts below the number 2**: with one attempt
allowed, the coin of the attempt `0` and then the stop `exhausted` at the attempt; with none,
the stop at once. -/
theorem aborting_exhausts :
    trace (Program.retry plainModel attemptSite 1 aborting) =
        ([.coin ⟨[.attempt ⟨2⟩ 0], ⟨3⟩⟩], some (.declared .exhausted ⟨[], ⟨2⟩⟩)) ∧
      trace (Program.retry plainModel attemptSite 0 aborting) =
        ([], some (.declared .exhausted ⟨[], ⟨2⟩⟩)) := by
  decide

/-- **An abort after the end of the body is not retried**: the attempt is run once, and the
stop is the abort. A retry that did not look at where a stop is would run it three times. -/
theorem abortsAfter_not_retried :
    trace (Program.retry plainModel attemptSite 3 abortsAfter) =
      ([.coin ⟨[.attempt ⟨2⟩ 0], ⟨3⟩⟩, .coin ⟨[], ⟨5⟩⟩],
        some (.declared .abort ⟨[], ⟨6⟩⟩)) := by
  decide

/-- **Two retries, the inner attempt's applied first**: on the owner with one attempt inside
another, the outer attempt's frame is in front of the inner's, as the two numberings composed
with the inner one above put them. -/
theorem nested_retries :
    trace (Program.retry plainModel ⟨[], ⟨1⟩⟩ 3
        (Program.retry plainModel ⟨[], ⟨2⟩⟩ 3 nestedOwner)) =
        ([.coin ⟨[.attempt ⟨1⟩ 0], ⟨3⟩⟩, .coin ⟨[.attempt ⟨1⟩ 0, .attempt ⟨2⟩ 0], ⟨4⟩⟩],
          Option.none) ∧
      trace (((Numbering.onRole plainModel ⟨[], ⟨2⟩⟩ fun _ => 0).over
          (Numbering.onRole plainModel ⟨[], ⟨1⟩⟩ fun _ => 0)).run nestedOwner
            (Option.none, Option.none)) =
        ([.coin ⟨[.attempt ⟨1⟩ 0], ⟨3⟩⟩, .coin ⟨[.attempt ⟨1⟩ 0, .attempt ⟨2⟩ 0], ⟨4⟩⟩],
          Option.none) := by
  decide

/-- **An end of another attempt does not close a numbered body.** The outer attempt alone,
at a numbering and under the retry: the inner attempt's beginning and end stay effects, and the
coin after the inner beginning is still under the outer attempt's frame. -/
theorem outer_alone :
    trace (Program.atAttempts plainModel ⟨[], ⟨1⟩⟩ (fun _ => 0) nestedOwner) =
        ([.coin ⟨[.attempt ⟨1⟩ 0], ⟨3⟩⟩, .began ⟨[], ⟨2⟩⟩, .coin ⟨[.attempt ⟨1⟩ 0], ⟨4⟩⟩,
          .settled ⟨[], ⟨2⟩⟩], Option.none) ∧
      trace (Program.retry plainModel ⟨[], ⟨1⟩⟩ 3 nestedOwner) =
        ([.coin ⟨[.attempt ⟨1⟩ 0], ⟨3⟩⟩, .began ⟨[], ⟨2⟩⟩, .coin ⟨[.attempt ⟨1⟩ 0], ⟨4⟩⟩,
          .settled ⟨[], ⟨2⟩⟩], Option.none) := by
  decide

/-- One attempt inside another, the inner one aborting at its number 0. -/
def nestedAborting : Program plainModel Unit :=
  .call (.begin ⟨[], ⟨1⟩⟩) fun _ =>
  .call (.own (.coin ()) [] ⟨[], ⟨3⟩⟩ [] .nil .nat) fun _ =>
  .call (.begin ⟨[], ⟨2⟩⟩) fun m =>
  .call (.own (.coin ()) [] ⟨[], ⟨4⟩⟩ [] .nil .nat) fun _ =>
  if m < 1 then .halt (.declared .abort ⟨[], ⟨5⟩⟩) else
  .call (.settle ⟨[], ⟨2⟩⟩) fun _ =>
  .call (.settle ⟨[], ⟨1⟩⟩) fun _ => .done ()

/-- **The order of two retries, with an abort.** The inner attempt's retry applied first: its
abort retries the inner body alone, and the retries return. At the attempts that returned (the
outer at 0, the inner at 1) the two numberings with the inner one above give the same
occurrences. -/
theorem inner_retry_first :
    trace (Program.retry plainModel ⟨[], ⟨1⟩⟩ 3
        (Program.retry plainModel ⟨[], ⟨2⟩⟩ 3 nestedAborting)) =
      ([.coin ⟨[.attempt ⟨1⟩ 0], ⟨3⟩⟩, .coin ⟨[.attempt ⟨1⟩ 0, .attempt ⟨2⟩ 0], ⟨4⟩⟩,
        .coin ⟨[.attempt ⟨1⟩ 0, .attempt ⟨2⟩ 1], ⟨4⟩⟩], Option.none) ∧
    trace (((Numbering.onRole plainModel ⟨[], ⟨2⟩⟩ fun _ => 1).over
        (Numbering.onRole plainModel ⟨[], ⟨1⟩⟩ fun _ => 0)).run nestedAborting
          (Option.none, Option.none)) =
      ([.coin ⟨[.attempt ⟨1⟩ 0], ⟨3⟩⟩, .coin ⟨[.attempt ⟨1⟩ 0, .attempt ⟨2⟩ 1], ⟨4⟩⟩],
        Option.none) := by
  decide

/-- **In the other order the outer retry takes the inner abort**: it runs the whole outer body
again until its attempts run out, and never reaches the inner retry's second attempt. -/
theorem outer_retry_first :
    (trace (Program.retry plainModel ⟨[], ⟨2⟩⟩ 3
        (Program.retry plainModel ⟨[], ⟨1⟩⟩ 3 nestedAborting))).2 =
      some (.declared .exhausted ⟨[], ⟨1⟩⟩) := by
  decide

/-- **Two channels composed are one under the other** (`Channel.run_over`): the two numberings
with the inner one above are the inner numbering's run under the outer numbering. -/
theorem numberings_composed :
    ((Numbering.onRole plainModel ⟨[], ⟨2⟩⟩ fun _ => 1).over
        (Numbering.onRole plainModel ⟨[], ⟨1⟩⟩ fun _ => 0)).run nestedAborting
          (Option.none, Option.none) =
      ((Numbering.onRole plainModel ⟨[], ⟨1⟩⟩ fun _ => 0).run
        ((Numbering.onRole plainModel ⟨[], ⟨2⟩⟩ fun _ => 1).run nestedAborting Option.none)
        Option.none).map fun out => (out.1.1, out.1.2, out.2) :=
  Channel.run_over _ _ _ _ _

/-! ### What a line keeps from a failed attempt -/

/-- A line that counts the private coins that pass through it. -/
def coinCount : Channel (RSig plainModel) (RSig plainModel) Stop Nat where
  clause
    | .own (.coin law) [] at_ ins payload τ, n =>
        .call (.own (.coin law) [] at_ ins payload τ) fun v => .done (v, n + 1)
    | op, n => .call op fun reply => .done (reply, n)

/-- The state that a process returns with, while every coin is `0`. -/
def lastState {A σ : Type} : Program plainModel (A × σ) → Option σ
  | .call (.own (.coin _) _ _ _ _ .nat) k => lastState (k (0 : Nat))
  | .call (.begin _) k => lastState (k 0)
  | .call (.settle _) k => lastState (k ())
  | .done out => some out.2
  | _ => Option.none

/-- **A line above the retry starts each attempt as it was at the attempt; a line below the
retry keeps what the failed attempts did.** On the process whose attempts 0 and 1 abort: the
count above ends at 1, the count below at 3. -/
theorem kept_below_restored_above :
    lastState (Program.retry plainModel attemptSite 3 (coinCount.run aborting 0)) = some 1 ∧
      lastState (coinCount.run (Program.retry plainModel attemptSite 3 aborting) 0) = some 3 := by
  decide

/-! ### A line above the retry -/

/-- A role's process: one attempt, which draws a private coin, gives it as a message and aborts
below the number 1. -/
def talking : Program plainModel Unit :=
  .call (.begin ⟨[], ⟨2⟩⟩) fun n =>
  .call (.own (.coin ()) [] ⟨[], ⟨3⟩⟩ [] .nil .nat) fun v =>
  .call (.give .message [1] ⟨[], ⟨5⟩⟩ .nat v) fun _ =>
  if n < 1 then .halt (.declared .abort ⟨[], ⟨4⟩⟩) else
  .call (.settle ⟨[], ⟨2⟩⟩) fun _ => .done ()

/-- A line that counts the messages that pass through it, and asks everything below as it
is. -/
def giveCount : Channel (RSig plainModel) (RSig plainModel) Stop Nat where
  clause
    | .give kind getters at_ τ x, n =>
        .call (.give kind getters at_ τ x) fun u => .done (u, n + 1)
    | .get kind giver at_ τ, n => .call (.get kind giver at_ τ) fun x => .done (x, n)
    | .own kind hearers at_ ins payload τ, n =>
        .call (.own kind hearers at_ ins payload τ) fun v => .done (v, n)
    | .hear kind owner at_ τ, n => .call (.hear kind owner at_ τ) fun v => .done (v, n)
    | .begin at_, n => .call (.begin at_) fun i => .done (i, n)
    | .settle at_, n => .call (.settle at_) fun u => .done (u, n)

/-- A line that asks a private coin of its own before each message. -/
def coinBefore : Channel (RSig plainModel) (RSig plainModel) Stop Unit where
  clause
    | .give kind getters at_ τ x, u =>
        .call (.own (.coin ()) [] ⟨[], ⟨9⟩⟩ [] .nil .nat) fun _ =>
        .call (.give kind getters at_ τ x) fun reply => .done (reply, u)
    | op, u => .call op fun reply => .done (reply, u)

/-- The counting line lets attempts through. -/
theorem giveCount_through : giveCount.LetsAttemptsThrough where
  marks := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  coins := fun _ _ _ _ _ _ => rfl
  others := fun op _ is => by
    cases op with
    | «begin» => exact nomatch is
    | settle => exact nomatch is
    | own => exact ⟨is, fun _ _ => trivial⟩
    | _ => exact ⟨rfl, fun _ _ => trivial⟩

/-- And it never stops. -/
theorem giveCount_quiet (outside : Stop → Prop) :
    ∀ op n, (giveCount.clause op n).Stops outside := by
  intro op n
  cases op <;> exact fun _ _ => trivial

/-- The process's attempt begins once, with every abort the body's. -/
theorem talking_once : Program.AbortsInside plainModel attemptSite talking := by
  refine Program.beginsOnce_begin.mpr ?_
  rw [ite_eq_left at_attemptSite]
  intro n
  refine (Program.endsOnce_call (by intro _ eq; cases eq)).mpr fun v => ?_
  refine (Program.endsOnce_call (by intro _ eq; cases eq)).mpr fun u => ?_
  by_cases low : n < 1
  · simp only [low, ite_true]; trivial
  · simp only [low, ite_false]
    refine Program.endsOnce_settle.mpr ?_
    rw [ite_eq_left at_attemptSite]
    exact trivial

/-- **Under the line, at a number, is the line over the process at the number**
(`Channel.LetsAttemptsThrough.atAttempts`), and the two orders do the same effects: at the
number 1 the coin is under the frame of the attempt 1 in both. -/
theorem talking_under_at (k : Nat) :
    Program.atAttempts plainModel attemptSite (fun _ => k) (giveCount.run talking 0) =
        giveCount.run (Program.atAttempts plainModel attemptSite (fun _ => k) talking) 0 ∧
      trace (Program.atAttempts plainModel attemptSite (fun _ => 1) (giveCount.run talking 0)) =
        ([.coin ⟨[.attempt ⟨2⟩ 1], ⟨3⟩⟩, .gave ⟨[], ⟨5⟩⟩], Option.none) :=
  ⟨giveCount_through.atAttempts attemptSite _ talking 0, by decide⟩

/-- **A line that asks a private coin of its own does not let attempts through**, and the two
orders differ: a numbering below the line puts the line's coin under the frame of the attempt,
and the line over the numbered process asks it where it was. So the hypothesis is not one that
every channel meets. -/
theorem own_coin_does_not_commute :
    trace (Program.atAttempts plainModel attemptSite (fun _ => 1) (coinBefore.run talking ())) =
        ([.coin ⟨[.attempt ⟨2⟩ 1], ⟨3⟩⟩, .coin ⟨[.attempt ⟨2⟩ 1], ⟨9⟩⟩, .gave ⟨[], ⟨5⟩⟩],
          Option.none) ∧
      trace (coinBefore.run (Program.atAttempts plainModel attemptSite (fun _ => 1) talking) ()) =
        ([.coin ⟨[.attempt ⟨2⟩ 1], ⟨3⟩⟩, .coin ⟨[], ⟨9⟩⟩, .gave ⟨[], ⟨5⟩⟩], Option.none) ∧
      ¬ coinBefore.LetsAttemptsThrough := by
  refine ⟨by decide, by decide, fun through => ?_⟩
  have asks := through.others (.give .message [1] ⟨[], ⟨5⟩⟩ .nat (0 : Nat)) () rfl
  exact nomatch asks.1

/-- **The retry around the process under the line returns**, from the process's own attempts
under the line: the attempt at the number 0, under the line, stops with `abort`, and the
attempt at 1 returns with the line's count 1; the attempt begins once with every abort the
body's, also under the line (`Program.Phased.under`); so the retry of two attempts around
the process under the line returns that (`Program.retry_returns_at`). The count is 1 and not
2: the line is above the retry, and the failed attempt left nothing in it. -/
theorem talking_retried_under :
    ∃ record, Alone plainModel zeros 0
      (Program.retry plainModel attemptSite 2 (giveCount.run talking 0)) record
      (.returned ((), 1)) :=
  Program.retry_returns_at attemptSite (k := 1) (by decide)
    (Program.Phased.under giveCount_through (giveCount_quiet _) attemptSite talking 0
      talking_once)
    (fun j below => by
      obtain rfl : j = 0 := by omega
      rw [giveCount_through.atAttempts]
      exact ⟨_, _, .own (v := (0 : Nat)) rfl (.give .halt), rfl⟩)
    (by
      rw [giveCount_through.atAttempts]
      exact ⟨_, .own (v := (0 : Nat)) rfl (.give .done)⟩)

/-- **An abort after the end of the body is no abort of the body**: the process that aborts
after its attempt does not meet `Program.AbortsInside`, and its retry does not run the attempt
again (`abortsAfter_not_retried`). -/
theorem abortsAfter_not_inside : ¬ Program.AbortsInside plainModel attemptSite abortsAfter := by
  intro inside
  have body := Program.beginsOnce_begin.mp inside
  rw [ite_eq_left at_attemptSite] at body
  have rest := (Program.endsOnce_call (by intro _ eq; cases eq)).mp (body 0) (0 : Nat)
  have after := Program.endsOnce_settle.mp rest
  rw [ite_eq_left at_attemptSite] at after
  have stop : (Stop.declared Reason.abort ⟨[], ⟨6⟩⟩).isAbort = false :=
    (Program.noBegin_call.mp after).2 (0 : Nat)
  exact absurd stop (by decide)

/-- A process that aborts before its attempt. -/
def abortsBefore : Program plainModel Unit :=
  .call (.own (.coin ()) [] ⟨[], ⟨5⟩⟩ [] .nil .nat) fun _ =>
  .halt (.declared .abort ⟨[], ⟨6⟩⟩)

/-- A process whose attempt ends at once and which, after it, aborts below the number 1: it
reads the attempt's number after the end of the body. -/
def readsAfter : Program plainModel Unit :=
  .call (.begin ⟨[], ⟨2⟩⟩) fun n =>
  .call (.settle ⟨[], ⟨2⟩⟩) fun _ =>
  if n < 1 then .halt (.declared .abort ⟨[], ⟨4⟩⟩) else .done ()

/-- **An abort outside the body, and why the retry's statement at numbers asks that there is
none.** A process that aborts before its attempt does not meet `Program.AbortsInside`, nor
does one that aborts after the end of the body by the attempt's number. The second meets the
other hypotheses of `Program.retry_returns_at`: at the number 0 it stops with `abort` and at
the number 1 it returns. Its retry does not return: the abort is after the body's end and is
not run again. -/
theorem abort_outside_is_not_inside :
    ¬ Program.AbortsInside plainModel attemptSite abortsBefore ∧
      ¬ Program.AbortsInside plainModel attemptSite readsAfter ∧
      (∃ record why,
        Alone plainModel zeros 0
          (Program.atAttempts plainModel attemptSite (fun _ => 0) readsAfter) record
          (.stopped why) ∧ why.isAbort = true) ∧
      (∃ record,
        Alone plainModel zeros 0
          (Program.atAttempts plainModel attemptSite (fun _ => 1) readsAfter) record
          (.returned ())) ∧
      (trace (Program.retry plainModel attemptSite 3 readsAfter)).2 =
        some (.declared .abort ⟨[], ⟨4⟩⟩) := by
  refine ⟨fun inside => ?_, fun inside => ?_, ⟨_, _, .halt, rfl⟩, ⟨_, .done⟩, by decide⟩
  · have stop : (Stop.declared Reason.abort ⟨[], ⟨6⟩⟩).isAbort = false :=
      (Program.beginsOnce_call (by intro _ eq; cases eq)).mp inside (0 : Nat)
    exact absurd stop (by decide)
  · have body := Program.beginsOnce_begin.mp inside
    rw [ite_eq_left at_attemptSite] at body
    have after := Program.endsOnce_settle.mp (body 0)
    rw [ite_eq_left at_attemptSite] at after
    have stop : (Stop.declared Reason.abort ⟨[], ⟨4⟩⟩).isAbort = false := after
    exact absurd stop (by decide)

/-! ## A line that lets attempts through and aborts after the body -/

/-- One attempt that ends at once; after it, the attempt's number is given as a message. -/
def givesNumber : Program plainModel Unit :=
  .call (.begin ⟨[], ⟨2⟩⟩) fun n =>
  .call (.settle ⟨[], ⟨2⟩⟩) fun _ =>
  .call (.give .message [1] ⟨[], ⟨5⟩⟩ .nat n) fun _ => .done ()

/-- A line that aborts at a message `0`, and asks everything else below as it is. -/
def abortOnZero : Channel (RSig plainModel) (RSig plainModel) Stop Unit where
  clause
    | .give kind getters at_ .nat x, u =>
        if (x : Nat) = 0 then .halt (.declared .abort ⟨[], ⟨7⟩⟩)
        else .call (.give kind getters at_ .nat x) fun r => .done (r, u)
    | op, u => .call op fun r => .done (r, u)

theorem abortOnZero_through : abortOnZero.LetsAttemptsThrough where
  marks := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  coins := fun _ _ _ _ _ _ => rfl
  others := fun op _ is => by
    cases op with
    | «begin» => exact nomatch is
    | settle => exact nomatch is
    | give kind getters at_ τ x =>
        cases τ <;> first
          | (show Program.AsksNoAttempt (if _ then _ else _)
             split <;> first | trivial | exact ⟨rfl, fun _ _ => trivial⟩)
          | exact ⟨rfl, fun _ _ => trivial⟩
    | own => exact ⟨is, fun _ _ => trivial⟩
    | _ => exact ⟨rfl, fun _ _ => trivial⟩

theorem givesNumber_inside : Program.AbortsInside plainModel attemptSite givesNumber := by
  refine Program.beginsOnce_begin.mpr ?_
  rw [ite_eq_left at_attemptSite]
  intro n
  refine Program.endsOnce_settle.mpr ?_
  rw [ite_eq_left at_attemptSite]
  exact Program.noBegin_call.mpr ⟨fun _ same => (nomatch same), fun _ => trivial⟩

/-- **A line that aborts after the body.** Every hypothesis of `Program.retry_returns_at` but
`once` on the process under the line holds: the process's own `once`, the line lets attempts
through, at `0` the attempt under the line aborts, at `1` it returns. And the retry around the
process under the line stops with the line's abort: that no line stops with the reason `abort`
(`quiet` of `Program.Phased.under`) is needed. -/
theorem line_abort_control :
    (∃ record why,
        Alone plainModel zeros 0
          (Program.atAttempts plainModel attemptSite (fun _ => 0) (abortOnZero.run givesNumber ()))
          record (.stopped why) ∧ why.isAbort = true) ∧
      (∃ record,
        Alone plainModel zeros 0
          (Program.atAttempts plainModel attemptSite (fun _ => 1) (abortOnZero.run givesNumber ()))
          record (.returned ((), ()))) ∧
      (trace (Program.retry plainModel attemptSite 3 (abortOnZero.run givesNumber ()))).2 =
        some (.declared .abort ⟨[], ⟨7⟩⟩) := by
  refine ⟨?_, ?_, by decide⟩
  · rw [abortOnZero_through.atAttempts]
    exact ⟨[], .declared .abort ⟨[], ⟨7⟩⟩, .halt, rfl⟩
  · rw [abortOnZero_through.atAttempts]
    exact ⟨_, .give .done⟩

/-- And the process under the line is no longer one whose every abort is the body's. -/
theorem line_abort_not_inside :
    ¬ Program.AbortsInside plainModel attemptSite (abortOnZero.run givesNumber ()) := by
  intro h
  have body := Program.beginsOnce_begin.mp h
  rw [ite_eq_left at_attemptSite] at body
  have after := Program.endsOnce_settle.mp (body 0)
  rw [ite_eq_left at_attemptSite] at after
  have stop : (Stop.declared Reason.abort ⟨[], ⟨7⟩⟩).isAbort = false := after
  exact absurd stop (by decide)

/-! ## A role's part of a run -/

/-- The run of `shown`, resolved as written, against the source: the coin is `0` and is given. -/
theorem shown_runs :
    GRun plainModel zeros (Marked.plain plainModel shown)
      [.given (.coin ()) 0 [] ⟨[], ⟨2⟩⟩ .nat (0 : Nat),
       .flow .message 0 [1] ⟨[], ⟨3⟩⟩ .nat (0 : Nat)] (.returned ()) :=
  show GRun plainModel zeros
    (.call (.given (.coin ()) 0 [] ⟨[], ⟨2⟩⟩ [] .nil .nat) fun (v : Nat) =>
      .call (.flow .message 0 [1] ⟨[], ⟨3⟩⟩ .nat v) fun _ => .done ()) _ _ from
  .given rfl (.flow .done)

/-- **The owner's run is its part of that run**: alone against the source it gave the message
and returned. -/
theorem shown_restricted :
    ∃ b, Served zeros shownOwner [.gave [1] ⟨[], ⟨3⟩⟩ .nat (0 : Nat)] b :=
  let ⟨b, served, _⟩ := Proj.restricted (MProj.plain plainModel shown_owner) shown_runs
  ⟨b, served⟩

/-- **That run is a returning path of the owner's process**, answered by the source, whose
one give is the message (`Served.iff_path`). -/
theorem shown_served_path :
    ∃ b steps, Process.Path shownOwner steps (.returned b) ∧
      (∀ step ∈ steps, Served.Answered zeros step) ∧
      steps.filterMap Item.ofStep = [.gave [1] ⟨[], ⟨3⟩⟩ .nat (0 : Nat)] :=
  let ⟨b, served⟩ := shown_restricted
  ⟨b, Served.iff_path.mp served⟩

/-- **The protocol's run is a path of it** (`GRun.iff_path`): its two steps are answered by
the source, its events are the steps, and the path returns. -/
theorem shown_run_is_a_path :
    ∃ steps pe, Process.Path (Marked.plain plainModel shown) steps pe ∧
      (∀ step ∈ steps, GRun.Answered zeros step) ∧
      [.given (.coin ()) 0 [] ⟨[], ⟨2⟩⟩ .nat (0 : Nat),
        .flow .message 0 [1] ⟨[], ⟨3⟩⟩ .nat (0 : Nat)] = steps.map Event.ofStep ∧
      GEnd.ofPath pe = some (.returned ()) :=
  GRun.iff_path.mp shown_runs

/-- **A path whose steps are answered is a run alone** (`Alone.iff_path`): the owner's process
on the path where its beginning is answered `0`, its coin `0` by the source and its message is
given; the record is read off the four steps. -/
theorem shown_owner_alone_from_a_path :
    Alone plainModel zeros 0 shownOwner
      [.began 0 ⟨[], ⟨1⟩⟩, .owned 0 (.coin ()) ⟨[], ⟨2⟩⟩ .nat (0 : Nat),
        .gave 0 .message [1] ⟨[], ⟨3⟩⟩ .nat (0 : Nat), .settled 0 ⟨[], ⟨1⟩⟩] (.returned ()) :=
  Alone.iff_path.mpr
    ⟨[⟨.begin ⟨[], ⟨1⟩⟩, (0 : Nat)⟩, ⟨.own (.coin ()) [] ⟨[], ⟨2⟩⟩ [] .nil .nat, (0 : Nat)⟩,
        ⟨.give .message [1] ⟨[], ⟨3⟩⟩ .nat (0 : Nat), ()⟩, ⟨.settle ⟨[], ⟨1⟩⟩, ()⟩],
      _, .step (.step (.step (.step .done))),
      (by
        intro step mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl <;> first | rfl | trivial),
      rfl, rfl⟩

/-- **A path that ends where the process asks is a legal prefix of a run alone**
(`AlonePrefix.iff_path`): the owner's process after its beginning and its coin, where it is
about to give its message. -/
theorem shown_owner_prefix_from_a_path :
    AlonePrefix plainModel zeros 0 shownOwner
      [.began 0 ⟨[], ⟨1⟩⟩, .owned 0 (.coin ()) ⟨[], ⟨2⟩⟩ .nat (0 : Nat)] :=
  AlonePrefix.iff_path.mpr
    ⟨[⟨.begin ⟨[], ⟨1⟩⟩, (0 : Nat)⟩, ⟨.own (.coin ()) [] ⟨[], ⟨2⟩⟩ [] .nil .nat, (0 : Nat)⟩],
      _, .step (.step .asks),
      (by
        intro step mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl <;> first | rfl | trivial),
      rfl⟩

/-! ## A path under a channel -/

/-- **A returning path under a channel is a path of the process and what the channel carried**:
`shown` under the counting channel, answered `5` at its coin. -/
theorem shown_carried :
    ∃ upper, Process.Path (Marked.plain plainModel shown) upper (.returned ()) ∧
      Channel.Carried (countOnProtocol 0 1) 0 upper
        [⟨.given (.coin ()) 0 [] ⟨[], ⟨2⟩⟩ [] .nil .nat, (5 : Nat)⟩,
         ⟨.flow .message 0 [1] ⟨[], ⟨3⟩⟩ .nat (5 : Nat), ()⟩] 1 :=
  (Channel.run_returned (countOnProtocol 0 1) (Marked.plain plainModel shown)).mp
    (.step (.step .done))

/-- A protocol that stops after its coin. -/
def stopping : Protocol plainModel Unit :=
  .call (.given (.coin ()) 0 [] ⟨[], ⟨2⟩⟩ [] .nil .nat) fun _ =>
  .halt ([0], .declared .reject ⟨[], ⟨3⟩⟩)

/-- **A stopping path under a channel**: the process's own stop, with what the channel carried
up to it. -/
theorem stopping_carried :
    (∃ upper s', Process.Path stopping upper (.stopped ([0], .declared .reject ⟨[], ⟨3⟩⟩)) ∧
        Channel.Carried (countOnProtocol 0 1) 0 upper
          [⟨.given (.coin ()) 0 [] ⟨[], ⟨2⟩⟩ [] .nil .nat, (5 : Nat)⟩] s') ∨
      (∃ upper op s₁ before last, Process.Path stopping upper (.asks op) ∧
        Channel.Carried (countOnProtocol 0 1) 0 upper before s₁ ∧
        Process.Path ((countOnProtocol 0 1).clause op s₁) last
          (.stopped ([0], .declared .reject ⟨[], ⟨3⟩⟩)) ∧
        [⟨.given (.coin ()) 0 [] ⟨[], ⟨2⟩⟩ [] .nil .nat, (5 : Nat)⟩] = before ++ last) :=
  (Channel.run_stopped (countOnProtocol 0 1) stopping).mp (.step .halt)

end Zkc.Core.RetryTests
