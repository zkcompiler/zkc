import Zkc.Core.Process.Paths
import Zkc.Core.World.Restricted
import Zkc.Core.World.Retry
import Zkc.Tests.Core.Channels

/-!
The retry as a function, a role's part of a run, and paths under a channel, on processes of the
tests.

The retry: a process whose attempt aborts below the number 2 (`aborting`). Alone against a
source that answers every natural by `0`, the attempts at the numbers 0 and 1 stop inside the
body with `abort` and the attempt at 2 returns, so by `Program.retry_returns` the retry of three
attempts returns (`aborting_retried`); the attempt begins once, so the attempt at a number is
the process at the constant numbering (`aborting_at_numbering`). Beside the retry inside the
handler's run of the deployment stage, the retry as a function asks the same coins at the same
occurrences and ends alike, on this process and on the process of `AttemptMarks.lean` that
begins the attempt twice (`aborting_as_handler`, `twice_as_handler`).

A role's part of a run: the run of `shown`, resolved as written, against the source restricts
to the owner's run, which gave the message (`shown_restricted`). A path under a channel taken
apart: the returning path of `shown` under the counting channel is a path of `shown` and what
the channel carried (`shown_carried`).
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

/-- The attempt begins once. -/
theorem aborting_once : Program.BeginsOnce plainModel attemptSite aborting := by
  intro n
  show Program.EndsOnce plainModel attemptSite _
  intro v
  by_cases low : n < 2
  · simp only [low, ite_true]; trivial
  · simp [low, Program.EndsOnce, Program.NoBegin, attemptSite, Occurrence.site,
      Frame.applications]

/-- **So the attempt at the number `k` is the process at the constant numbering `k`.** -/
theorem aborting_at_numbering (k : Nat) :
    (Program.attemptAt plainModel attemptSite 3 k aborting).mapHalt Prod.snd =
      Program.atAttempts plainModel attemptSite (fun _ => k) aborting :=
  Program.attemptAt_eq_atAttempts attemptSite 3 k aborting_once

/-- **Beside the retry of the deployment stage**: the same coins at the same occurrences, and
both return. -/
theorem aborting_as_handler :
    sampled (Program.retry plainModel attemptSite 3 aborting) =
      sampled (retried attemptSite aborting) := by
  decide

/-- And on the process that begins the attempt twice, each beginning retried on its own. -/
theorem twice_as_handler :
    sampled (Program.retry plainModel loopSite 3 twice) = sampled (retried loopSite twice) := by
  decide

/-- With one attempt allowed, the retry stops with `exhausted`, as the handler's does. -/
theorem aborting_exhausted :
    sampled (Program.retry plainModel attemptSite 1 aborting) =
      ([⟨[.attempt ⟨2⟩ 0], ⟨3⟩⟩], false) := by
  decide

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
    ∃ b, Served zeros 0 shownOwner [.gave [1] ⟨[], ⟨3⟩⟩ .nat (0 : Nat)] b :=
  let ⟨b, served, _⟩ := Proj.restricted (MProj.plain plainModel shown_owner) shown_runs
  ⟨b, served⟩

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

end Zkc.Core.RetryTests
