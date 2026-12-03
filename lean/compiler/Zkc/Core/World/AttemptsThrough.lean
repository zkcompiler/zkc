module

public import Zkc.Core.World.Retry

@[expose] public section

/-!
A role's channel that lets attempts through.

What a numbering of attempts answers or moves in a role's process is three kinds of effect:
the beginning of an attempt, its end, and a coin of the role's that nobody hears, which inside
a numbered body is asked under the frame of the attempt (`ROp.ofAttempt`). A channel lets
attempts through when it asks each of those below as it is, at every occurrence, and answers
every other effect by a process that asks none of them (`Channel.LetsAttemptsThrough`).

For such a channel and every process:

- the process under the channel, at a numbering, is the process at the numbering under the
  channel (`Channel.LetsAttemptsThrough.atAttempts`). The numbering is a channel too
  (`Numbering.onRole`), so this is that the two channels commute, in the state of both
  (`Channel.LetsAttemptsThrough.run_numbering`);
- where the attempt at a site begins once and each stop outside its body meets a condition
  that every stop of the channel meets, the same holds under the channel, as it does at each
  phase of the attempt (`Program.Phased.under`). With the condition that the reason is not
  `abort`: a process whose every abort is the body's stays one under a channel that does not
  abort.

So a retry around a role under such channels (`Program.retry_returns_at`) is reached from the
role's own process at each number, under the channels: the channels are above the retry, each
attempt begins with the state that the channel had at the attempt's beginning, and the attempt
at the number `j` is the channel over the role's attempt `j`.

A channel that asks a private coin of its own, or a mark, in answer to another effect does not
let attempts through: under a numbering that coin would move, and over the numbered process it
would not. Nor does a channel that changes its state at an effect of an attempt, a count of
the private coins say: the definition asks that the state is kept there, and no statement here
reaches such a channel.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} {M : Model V}

/-- **An effect of an attempt**: its beginning, its end, or a coin of the role's that nobody
hears. These are what a numbering of attempts answers or moves; every other effect it asks
below as it is (`Numbering.onRole_other`). -/
def ROp.ofAttempt : ROp M → Bool
  | .begin _ => true
  | .settle _ => true
  | .own (.coin _) [] _ _ _ _ => true
  | _ => false

/-- A process that asks no effect of an attempt. -/
abbrev Program.AsksNoAttempt {H A : Type} (p : Process (RSig M) H A) : Prop :=
  p.Each (fun _ _ => True) (fun op => ROp.ofAttempt op = false) (fun _ => True) (fun _ => True)

/-- **A role's channel lets attempts through**: the two marks of an attempt and a coin that
nobody hears are asked below as they are, at every occurrence, and the clause of every other
effect asks none of them. -/
structure Channel.LetsAttemptsThrough {ρ : Type} (R : Channel (RSig M) (RSig M) Stop ρ) :
    Prop where
  marks : R.PassesMarks
  coins : ∀ law at_ ins payload τ s,
    R.clause (.own (.coin law) [] at_ ins payload τ) s =
      .call (.own (.coin law) [] at_ ins payload τ) fun v => .done (v, s)
  others : ∀ op s, ROp.ofAttempt op = false → Program.AsksNoAttempt (R.clause op s)

/-! ## A numbering at the other effects -/

/-- A numbering asks every effect that is not of an attempt below as it is. -/
theorem Numbering.onRole_other (site : Site) (ν : Occurrence → Nat) :
    ∀ (op : ROp M) (inside : Option Nat), ROp.ofAttempt op = false →
      (Numbering.onRole M site ν).clause op inside = .call op fun x => .done (x, inside)
  | .begin _, _, is => nomatch is
  | .settle _, _, is => nomatch is
  | .own (.coin _) [] _ _ _ _, _, is => nomatch is
  | .own (.coin _) (_ :: _) _ _ _ _, inside, _ => by cases inside <;> rfl
  | .own (.request _) hearers _ _ _ _, inside, _ => by cases inside <;> cases hearers <;> rfl
  | .give .., _, _ => rfl
  | .get .., _, _ => rfl
  | .hear .., _, _ => rfl

/-- So a process that asks no effect of an attempt is itself under a numbering. -/
theorem Numbering.run_asksNoAttempt (site : Site) (ν : Occurrence → Nat) (inside : Option Nat)
    {A : Type} :
    ∀ {p : Program M A}, Program.AsksNoAttempt p →
      (Numbering.onRole M site ν).run p inside = p.map fun a => (a, inside)
  | .done _, _ => rfl
  | .halt _, _ => rfl
  | .call op k, ⟨here, later⟩ => by
      simp only [Channel.run, Numbering.onRole_other site ν op inside here, Process.bind,
        Process.map]
      exact congrArg _ (funext fun x =>
        Numbering.run_asksNoAttempt site ν inside (later x trivial))

/-! ## The channel at an effect of an attempt -/

namespace Channel.LetsAttemptsThrough

variable {ρ : Type} {R : Channel (RSig M) (RSig M) Stop ρ}

/-- An effect of an attempt is asked below as it is. -/
theorem passes (through : R.LetsAttemptsThrough) :
    ∀ (op : ROp M) (s : ρ), ROp.ofAttempt op = true →
      R.clause op s = .call op fun x => .done (x, s)
  | .begin at_, s, _ => through.marks.begins at_ s
  | .settle at_, s, _ => through.marks.settles at_ s
  | .own (.coin law) [] at_ ins payload τ, s, _ => through.coins law at_ ins payload τ s
  | .own (.coin _) (_ :: _) _ _ _ _, _, is => nomatch is
  | .own (.request _) _ _ _ _ _, _, is => nomatch is
  | .give .., _, is => nomatch is
  | .get .., _, is => nomatch is
  | .hear .., _, is => nomatch is

/-- The run at an effect of an attempt: the effect, then the run of the rest from the same
state. -/
theorem run_call (through : R.LetsAttemptsThrough) {op : ROp M}
    (is : ROp.ofAttempt op = true) {A : Type} (k : (RSig M).Reply op → Program M A) (s : ρ) :
    R.run (.call op k) s = .call op fun x => R.run (k x) s := by
  simp only [Channel.run, through.passes op s is, Process.bind]

/-- **A channel that lets attempts through commutes with a numbering**, from every state of
both. -/
theorem run_numbering (through : R.LetsAttemptsThrough) (site : Site) (ν : Occurrence → Nat)
    {A : Type} (q : Program M A) :
    ∀ (s : ρ) (inside : Option Nat),
      ((Numbering.onRole M site ν).run (R.run q s) inside).map
          (fun out => ((out.1.1, out.2), out.1.2)) =
        R.run ((Numbering.onRole M site ν).run q inside) s := by
  induction q with
  | done a => intro s inside; rfl
  | halt why => intro s inside; rfl
  | call op k ih =>
      intro s inside
      cases is : ROp.ofAttempt op with
      | true =>
          rw [through.run_call is]
          cases op with
          | «begin» at_ =>
              by_cases numbered : inside.isNone ∧ at_.site = site
              · simp only [Channel.run, Numbering.onRole, numbered, and_self, ite_true,
                  Process.bind]
                exact ih _ s _
              · simp only [Channel.run, Numbering.onRole, numbered, ite_false, Process.bind]
                rw [through.passes _ s is]
                simp only [Process.bind, Process.map]
                exact congrArg _ (funext fun n => ih n s inside)
          | settle at_ =>
              by_cases closes : inside.isSome ∧ at_.site = site
              · simp only [Channel.run, Numbering.onRole, closes, and_self, ite_true,
                  Process.bind]
                exact ih _ s _
              · simp only [Channel.run, Numbering.onRole, closes, ite_false, Process.bind]
                rw [through.passes _ s is]
                simp only [Process.bind, Process.map]
                exact congrArg _ (funext fun u => ih u s inside)
          | own kind hearers at_ ins payload τ =>
              cases kind with
              | coin law =>
                  cases hearers with
                  | nil =>
                      simp only [Channel.run, Numbering.onRole, Process.bind]
                      rw [through.passes (.own (.coin law) [] _ ins payload τ) s rfl]
                      simp only [Process.bind, Process.map]
                      exact congrArg _ (funext fun v => ih v s inside)
                  | cons => exact nomatch is
              | request => exact nomatch is
          | give => exact nomatch is
          | get => exact nomatch is
          | hear => exact nomatch is
      | false =>
          simp only [Channel.run, Numbering.onRole_other site ν op inside is, Process.bind]
          rw [Channel.run_bind, Numbering.run_asksNoAttempt site ν inside (through.others op s is),
            Process.bind_map, Process.map_bind]
          exact congrArg _ (funext fun out => ih out.1 out.2 inside)

/-- **The process under the channel, at a numbering of its attempts, is the process at the
numbering under the channel.** -/
theorem atAttempts (through : R.LetsAttemptsThrough) (site : Site) (ν : Occurrence → Nat)
    {A : Type} (q : Program M A) (s : ρ) :
    Program.atAttempts M site ν (R.run q s) = R.run (Program.atAttempts M site ν q) s := by
  unfold Program.atAttempts
  rw [Channel.run_map, ← through.run_numbering site ν q s none, Process.map_map]

end Channel.LetsAttemptsThrough

/-! ## Beginning once, under the channel -/

section
variable {ρ : Type} {R : Channel (RSig M) (RSig M) Stop ρ} {outside : Stop → Prop}

/-- An effect that is not of an attempt is no mark at any site. -/
theorem ROp.otherThanMarkAt_of_other (site : Site) {op : ROp M}
    (other : ROp.ofAttempt op = false) : ROp.OtherThanMarkAt M site op := by
  cases op with
  | «begin» => exact nomatch other
  | settle => exact nomatch other
  | _ => trivial

/-- A process that asks no effect of an attempt, and whose stops meet the condition, ends in
the phase that it is run from. -/
theorem Program.AsksNoAttempt.keeps (site : Site) (phase : Program.Phase) {A : Type} :
    ∀ {p : Program M A}, Program.AsksNoAttempt p → p.Stops outside →
      Process.Follows (fun _ _ => True) (Program.Phase.allows M site)
        (fun phase op _ => Program.Phase.moved M site phase op) (fun reached _ => reached = phase)
        (Program.Phase.stops outside) phase p
  | .done _, _, _ => rfl
  | .halt _, _, quiet => by cases phase <;> first | trivial | exact quiet
  | .call _ _, none_, quiet => by
      have kept := Program.Phase.step_notMark site phase
        (ROp.otherThanMarkAt_of_other site none_.1)
      rw [Process.Follows, Program.Phase.allows, Program.Phase.moved, kept]
      exact ⟨rfl, fun x _ =>
        Program.AsksNoAttempt.keeps site phase (none_.2 x trivial) (quiet x trivial)⟩

/-- A process that follows the automaton of an attempt, with its results mapped. -/
theorem Program.Phased.map (site : Site) {A B : Type} (f : A → B) {phase : Program.Phase}
    {p : Program M A} (once : Program.Phased M site outside phase p) :
    Program.Phased M site outside phase (p.map f) :=
  (Process.Follows.map_iff f p phase).mpr once

/-- **Under a channel that lets attempts through and whose stops meet the condition, a process
that follows the automaton of an attempt from a phase follows it from that phase.** From
before the body: the attempt still begins once, each stop outside the body meeting the
condition. With the condition that the reason is not `abort`: every abort stays the body's
under a channel that does not abort. It is the lifting of an automaton under a channel
(`Process.Follows.under`), with the phase above and the phase below the same: an effect of an
attempt is asked below as it is, and the clause of another effect asks none and keeps the
phase. -/
theorem Program.Phased.under (through : R.LetsAttemptsThrough)
    (quiet : ∀ op s, (R.clause op s).Stops outside) (site : Site) {A : Type}
    (q : Program M A) (s : ρ) {phase : Program.Phase}
    (once : Program.Phased M site outside phase q) :
    Program.Phased M site outside phase (R.run q s) :=
  Process.Follows.mono (fun _ _ ok => ok) (fun _ _ ok => ok) (fun _ _ _ => trivial)
    (fun _ _ stop => stop) _ phase
    (Process.Follows.under R (fun above below _ => above = below)
      (fun op s above below allowed same => by
        subst same
        cases is : ROp.ofAttempt op with
        | true =>
            rw [through.passes op s is]
            exact ⟨allowed, fun _ _ => ⟨trivial, rfl⟩⟩
        | false =>
            have kept := Program.Phase.step_notMark site above
              (ROp.otherThanMarkAt_of_other site is)
            exact Process.Follows.mono (fun _ _ ok => ok) (fun _ _ ok => ok)
              (fun reached _ at_ => ⟨trivial, by
                rw [at_]; simp only [Program.Phase.moved, kept, Option.getD_some]⟩)
              (fun _ _ stop => stop) _ _
              (Program.AsksNoAttempt.keeps site above (through.others op s is) (quiet op s)))
      (fun _ _ _ _ same stop => same ▸ stop) q s phase phase rfl once)

end

end

end Zkc.Core
