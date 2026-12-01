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
  that every stop of the channel meets, the same holds under the channel
  (`Program.BeginsOnce.under`). With the condition that the reason is not `abort`: a process
  whose every abort is the body's stays one under a channel that does not abort.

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

/-- A process that asks no effect of an attempt and whose stops meet a condition begins no
attempt, with that condition on its stops. -/
theorem Program.AsksNoAttempt.noBegin (site : Site) {A : Type} {p : Program M A}
    (none_ : Program.AsksNoAttempt p) (quiet : p.Stops outside) :
    Program.NoBegin M site outside p :=
  Process.Each.mono (fun _ _ allowed => allowed)
    (fun _ is _ same => by subst same; exact nomatch is.1)
    (fun _ _ => trivial) (fun _ stop => stop.2) (none_.and (Process.Each.of_every quiet))

/-- Inside the body, with the results mapped. -/
theorem Program.EndsOnce.map (site : Site) {A B : Type} (f : A → B) {p : Program M A}
    (once : Program.EndsOnce M site outside p) : Program.EndsOnce M site outside (p.map f) := by
  induction p with
  | done => trivial
  | halt => trivial
  | call op k ih =>
      cases op with
      | settle at_ =>
          by_cases here : at_.site = site
          · simp only [Process.map, Program.EndsOnce, here, ite_true] at once ⊢
            exact Process.Each.map f
              (Process.Each.mono (fun _ _ allowed => allowed) (fun _ at_ => at_)
                (fun _ _ => trivial) (fun _ stop => stop) once)
          · simp only [Process.map, Program.EndsOnce, here, ite_false] at once ⊢
            exact ih () once
      | _ =>
          simp only [Process.map, Program.EndsOnce] at once ⊢
          exact fun x => ih x (once x)

/-- A process whose attempt begins once, with its results mapped. -/
theorem Program.BeginsOnce.map (site : Site) {A B : Type} (f : A → B) {p : Program M A}
    (once : Program.BeginsOnce M site outside p) :
    Program.BeginsOnce M site outside (p.map f) := by
  induction p with
  | done => trivial
  | halt => exact once
  | call op k ih =>
      cases op with
      | «begin» at_ =>
          by_cases here : at_.site = site
          · simp only [Process.map, Program.BeginsOnce, here, ite_true] at once ⊢
            exact fun n => Program.EndsOnce.map site f (once n)
          · simp only [Process.map, Program.BeginsOnce, here, ite_false] at once ⊢
            exact fun n => ih n (once n)
      | _ =>
          simp only [Process.map, Program.BeginsOnce] at once ⊢
          exact fun x => ih x (once x)

/-- After the body, under the channel. -/
theorem Program.NoBegin.under (through : R.LetsAttemptsThrough)
    (quiet : ∀ op s, (R.clause op s).Stops outside) (site : Site) {A : Type}
    (q : Program M A) (s : ρ) (none_ : Program.NoBegin M site outside q) :
    Program.NoBegin M site outside (R.run q s) :=
  Process.Each.under R (fun op s here => by
    cases is : ROp.ofAttempt op with
    | true => rw [through.passes op s is]; exact ⟨here, fun _ _ => trivial⟩
    | false =>
        exact Process.Each.mono (fun _ _ allowed => allowed) (fun _ at_ => at_)
          (fun _ _ => trivial) (fun _ stop => stop)
          (Program.AsksNoAttempt.noBegin site (through.others op s is) (quiet op s))) q s none_

/-- Inside the body: a process that asks no effect of an attempt, then one that is inside. -/
theorem Program.EndsOnce.bind_asksNoAttempt (site : Site) {A B : Type}
    {f : A → Program M B}
    {p : Program M A} (none_ : Program.AsksNoAttempt p)
    (rest : ∀ a, Program.EndsOnce M site outside (f a)) :
    Program.EndsOnce M site outside (p.bind f) := by
  induction p with
  | done a => exact rest a
  | halt => trivial
  | call op k ih =>
      obtain ⟨here, later⟩ := none_
      cases op with
      | «begin» => exact nomatch here
      | settle => exact nomatch here
      | _ =>
          simp only [Process.bind, Program.EndsOnce]
          exact fun x => ih x (later x trivial)

/-- Before the body: a process that asks no effect of an attempt and whose stops meet the
condition, then one that begins once. -/
theorem Program.BeginsOnce.bind_asksNoAttempt (site : Site) {A B : Type}
    {f : A → Program M B}
    {p : Program M A} (none_ : Program.AsksNoAttempt p) (quiet : p.Stops outside)
    (rest : ∀ a, Program.BeginsOnce M site outside (f a)) :
    Program.BeginsOnce M site outside (p.bind f) := by
  induction p with
  | done a => exact rest a
  | halt => exact quiet
  | call op k ih =>
      obtain ⟨here, later⟩ := none_
      cases op with
      | «begin» => exact nomatch here
      | settle => exact nomatch here
      | _ =>
          simp only [Process.bind, Program.BeginsOnce]
          exact fun x => ih x (later x trivial) (quiet x trivial)

/-- Inside the body, under the channel. -/
theorem Program.EndsOnce.under (through : R.LetsAttemptsThrough)
    (quiet : ∀ op s, (R.clause op s).Stops outside) (site : Site) {A : Type}
    (q : Program M A) :
    ∀ s : ρ, Program.EndsOnce M site outside q → Program.EndsOnce M site outside (R.run q s) := by
  induction q with
  | done => intro _ _; trivial
  | halt => intro _ _; trivial
  | call op k ih =>
      intro s once
      cases is : ROp.ofAttempt op with
      | true =>
          rw [through.run_call is]
          cases op with
          | settle at_ =>
              by_cases here : at_.site = site
              · simp only [Program.EndsOnce, here, ite_true] at once ⊢
                exact Program.NoBegin.under through quiet site _ s once
              · simp only [Program.EndsOnce, here, ite_false] at once ⊢
                exact ih () s once
          | «begin» =>
              simp only [Program.EndsOnce] at once ⊢
              exact fun n => ih n s (once n)
          | own =>
              simp only [Program.EndsOnce] at once ⊢
              exact fun v => ih v s (once v)
          | give => exact nomatch is
          | get => exact nomatch is
          | hear => exact nomatch is
      | false =>
          simp only [Channel.run]
          refine Program.EndsOnce.bind_asksNoAttempt site (through.others op s is) fun out => ?_
          cases op with
          | «begin» => exact nomatch is
          | settle => exact nomatch is
          | _ => simp only [Program.EndsOnce] at once; exact ih out.1 out.2 (once out.1)

/-- **Under a channel that lets attempts through and whose stops meet the condition, a process
whose attempt begins once, each stop outside the body meeting the condition, is such a
process.** With the condition that the reason is not `abort`: every abort stays the body's
under a channel that does not abort. -/
theorem Program.BeginsOnce.under (through : R.LetsAttemptsThrough)
    (quiet : ∀ op s, (R.clause op s).Stops outside) (site : Site) {A : Type}
    (q : Program M A) :
    ∀ s : ρ, Program.BeginsOnce M site outside q →
      Program.BeginsOnce M site outside (R.run q s) := by
  induction q with
  | done => intro _ _; trivial
  | halt => intro _ once; exact once
  | call op k ih =>
      intro s once
      cases is : ROp.ofAttempt op with
      | true =>
          rw [through.run_call is]
          cases op with
          | «begin» at_ =>
              by_cases here : at_.site = site
              · simp only [Program.BeginsOnce, here, ite_true] at once ⊢
                exact fun n => Program.EndsOnce.under through quiet site _ s (once n)
              · simp only [Program.BeginsOnce, here, ite_false] at once ⊢
                exact fun n => ih n s (once n)
          | settle =>
              simp only [Program.BeginsOnce] at once ⊢
              exact fun u => ih u s (once u)
          | own =>
              simp only [Program.BeginsOnce] at once ⊢
              exact fun v => ih v s (once v)
          | give => exact nomatch is
          | get => exact nomatch is
          | hear => exact nomatch is
      | false =>
          simp only [Channel.run]
          refine Program.BeginsOnce.bind_asksNoAttempt site (through.others op s is) (quiet op s)
            fun out => ?_
          cases op with
          | «begin» => exact nomatch is
          | settle => exact nomatch is
          | _ => simp only [Program.BeginsOnce] at once; exact ih out.1 out.2 (once out.1)

end

end

end Zkc.Core
