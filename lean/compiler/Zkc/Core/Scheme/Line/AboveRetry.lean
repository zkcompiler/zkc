module

public import Zkc.Core.World.AttemptsThrough
public import Zkc.Core.Scheme.Line.Telling
public import Zkc.Core.Scheme.Line.Transport

@[expose] public section

/-!
The lines of a role above its retry.

A retry is around a role under its lines and the transport's writer, so each attempt begins
with the lines' states as they were at its beginning. What a statement about the retried role
needs of each line is two properties of the role's channel, and of the line's start:

- it lets attempts through (`Channel.LetsAttemptsThrough`), so that the role under the line at
  a number of its attempt is the line over the role at that number
  (`RoleLine.atAttempts_under`, and `underRoles_atAttempts` for a list);
- its stops, of the start and of every clause, meet a condition (`RoleLine.StopsOnly`), so
  that a role whose attempt begins once, each stop outside the body meeting the condition, is
  such a process under the line (`RoleLine.beginsOnce_under`, `underRoles_beginsOnce`). With
  the condition that the reason is not `abort`, every abort of the role under its lines is the
  body's.

They are asked where a theorem uses them and are no fields of a line: the verifier's side of
a line needs neither.

The prover's side of every telling line lets attempts through (`Telling.onProver_through`),
and so does the writer of every transport (`Transport.writer_through`). Their stops are those
of what they compute: of an absorption and a derivation (`Telling.StopsOnly`,
`Telling.onProver_stops`), of a write and of a told value (`Transport.WritesOnly`,
`Transport.writer_stops`).
-/

namespace Zkc.Core

section
variable {V : Vocabulary} {M : Model V}

/-! ## A role's side of a line -/

/-- **Every stop of a role's side of a line meets a condition**: the stop of its start, and
each stop of each clause. -/
def RoleLine.StopsOnly (l : RoleLine M) (outside : Stop → Prop) : Prop :=
  (∀ why, l.start = .error why → outside why) ∧ ∀ op s, (l.channel.clause op s).Stops outside

/-- **A role under a line, at a numbering of its attempts, is the line over the role at the
numbering.** -/
theorem RoleLine.atAttempts_under (l : RoleLine M) (through : l.channel.LetsAttemptsThrough)
    (site : Site) (ν : Occurrence → Nat) {A : Type} (q : Program M A) :
    Program.atAttempts M site ν (l.under q) = l.under (Program.atAttempts M site ν q) := by
  unfold RoleLine.under
  cases l.start with
  | error why => rfl
  | ok s =>
      show Program.atAttempts M site ν ((l.channel.run q s).map (·.1)) =
        (l.channel.run (Program.atAttempts M site ν q) s).map (·.1)
      rw [← through.atAttempts site ν q s]
      unfold Program.atAttempts
      rw [Channel.run_map, Process.map_map, Process.map_map]

/-- **A role whose attempt begins once, each stop outside the body meeting a condition that
the line's stops meet, is such a process under the line.** -/
theorem RoleLine.beginsOnce_under (l : RoleLine M) (through : l.channel.LetsAttemptsThrough)
    {outside : Stop → Prop} (quiet : l.StopsOnly outside) (site : Site) {A : Type}
    {q : Program M A} (once : Program.BeginsOnce M site outside q) :
    Program.BeginsOnce M site outside (l.under q) := by
  unfold RoleLine.under
  cases start : l.start with
  | error why => exact quiet.1 why start
  | ok s =>
      exact Program.BeginsOnce.map site _
        (Program.BeginsOnce.under through quiet.2 site q s once)

/-- **For a list of lines that let attempts through**: the role under the lines at a numbering
is the lines over the role at the numbering. -/
theorem underRoles_atAttempts (site : Site) (ν : Occurrence → Nat) {A : Type} :
    ∀ (lines : List (RoleLine M)), (∀ l ∈ lines, l.channel.LetsAttemptsThrough) →
      ∀ q : Program M A,
        Program.atAttempts M site ν (underRoles lines q) =
          underRoles lines (Program.atAttempts M site ν q)
  | [], _, _ => rfl
  | l :: ls, through, q => by
      show Program.atAttempts M site ν (underRoles ls (l.under q)) =
        underRoles ls (l.under (Program.atAttempts M site ν q))
      rw [underRoles_atAttempts site ν ls (fun l' mem => through l' (List.mem_cons_of_mem _ mem)),
        l.atAttempts_under (through l List.mem_cons_self)]

/-- **And a role whose attempt begins once stays one under the lines**, where each line's
stops meet the condition on the stops outside the body. -/
theorem underRoles_beginsOnce (site : Site) {outside : Stop → Prop} {A : Type} :
    ∀ (lines : List (RoleLine M)), (∀ l ∈ lines, l.channel.LetsAttemptsThrough) →
      (∀ l ∈ lines, l.StopsOnly outside) →
      ∀ {q : Program M A}, Program.BeginsOnce M site outside q →
        Program.BeginsOnce M site outside (underRoles lines q)
  | [], _, _, _, once => once
  | l :: ls, through, quiet, _, once =>
      underRoles_beginsOnce site ls (fun l' mem => through l' (List.mem_cons_of_mem _ mem))
        (fun l' mem => quiet l' (List.mem_cons_of_mem _ mem))
        (l.beginsOnce_under (through l List.mem_cons_self) (quiet l List.mem_cons_self) site
          once)

/-! ## The telling line on the prover -/

section
variable {σ : Type}

/-- **The prover's side of a telling line lets attempts through**: it asks the marks and the
prover's own effects below as they are, and what it adds is a message and the hearing of a
request. -/
theorem Telling.onProver_through (t : Telling M σ) (verifier : Role) (tell : Key) :
    (t.onProver verifier tell).LetsAttemptsThrough where
  marks := t.onProver_marks verifier tell
  coins := fun _ _ _ _ _ _ => rfl
  others := fun op s is => by
    cases op with
    | give kind getters at_ τ x =>
        refine ⟨rfl, fun u _ => ?_⟩
        show Program.AsksNoAttempt (if _ then t.absorbed id s at_.slot τ x u else .done (u, s))
        split
        · unfold Telling.absorbed
          split <;> trivial
        · trivial
    | hear kind owner at_ τ =>
        cases kind with
        | coin law =>
            show Program.AsksNoAttempt
              (if owner = verifier then t.step.onProver verifier tell s law at_ τ else _)
            split
            · unfold Telling.Step.onProver
              cases t.step with
              | derived derive =>
                  show Program.AsksNoAttempt (match derive s at_.slot law τ with
                    | .ok out => _
                    | .error why => _)
                  split
                  · exact ⟨rfl, fun _ _ => trivial⟩
                  · trivial
              | asked service => exact ⟨rfl, fun _ _ => ⟨rfl, fun _ _ => trivial⟩⟩
            · exact ⟨rfl, fun _ _ => trivial⟩
        | request service => exact ⟨rfl, fun _ _ => trivial⟩
    | get => exact ⟨rfl, fun _ _ => trivial⟩
    | own => exact ⟨is, fun _ _ => trivial⟩
    | «begin» => exact nomatch is
    | settle => exact nomatch is

/-- **Every stop of what a telling line computes meets a condition**: of an absorption, and of
a derivation where the line derives its coins. -/
def Telling.StopsOnly (t : Telling M σ) (outside : Stop → Prop) : Prop :=
  (∀ s slot τ x why, t.absorb s slot τ x = .error why → outside why) ∧
    ∀ derive, t.step = .derived derive →
      ∀ s slot law τ why, derive s slot law τ = .error why → outside why

/-- **The stops of the prover's side of a telling line are those of what the line
computes.** -/
theorem Telling.onProver_stops (t : Telling M σ) (verifier : Role) (tell : Key)
    {outside : Stop → Prop} (quiet : t.StopsOnly outside) :
    ∀ op s, ((t.onProver verifier tell).clause op s).Stops outside := by
  intro op s
  cases op with
  | give kind getters at_ τ x =>
      intro u _
      show Process.Stops outside (if _ then t.absorbed id s at_.slot τ x u else .done (u, s))
      split
      · unfold Telling.absorbed
        split
        · trivial
        · next why failed => exact quiet.1 _ _ _ _ why failed
      · trivial
  | hear kind owner at_ τ =>
      cases kind with
      | coin law =>
          show Process.Stops outside
            (if owner = verifier then t.step.onProver verifier tell s law at_ τ else _)
          split
          · unfold Telling.Step.onProver
            cases step : t.step with
            | derived derive =>
                show Process.Stops outside (match derive s at_.slot law τ with
                  | .ok out => _
                  | .error why => _)
                split
                · exact fun _ _ => trivial
                · next why failed => exact quiet.2 derive step _ _ _ _ why failed
            | asked service => exact fun _ _ _ _ => trivial
          · exact fun _ _ => trivial
      | request service => exact fun _ _ => trivial
  | get => exact fun _ _ => trivial
  | own => exact fun _ _ => trivial
  | «begin» => exact fun _ _ => trivial
  | settle => exact fun _ _ => trivial

/-- The prover's side of a telling line, as a role's side of a line: its stops are the
start's and those of what the line computes. -/
theorem Telling.proverLine_stops (t : Telling M σ) (verifier : Role) (tell : Key)
    {start : Except Stop σ} {outside : Stop → Prop} (quiet : t.StopsOnly outside)
    (starts : ∀ why, start = .error why → outside why) :
    (t.proverLine verifier tell start).StopsOnly outside :=
  ⟨starts, t.onProver_stops verifier tell quiet⟩

end

/-! ## The transport's writer -/

section
variable {W R : Type}

/-- **The writer of a transport lets attempts through**: it asks below everything but a
message that it writes or is told, which it answers itself. -/
theorem Transport.writer_through (p : Transport M W R) (verifier : Role) :
    (p.writer verifier).LetsAttemptsThrough where
  marks := p.writer_marks verifier
  coins := fun _ _ _ _ _ _ => rfl
  others := fun op w is => by
    cases op with
    | give kind getters at_ τ x =>
        show Program.AsksNoAttempt
          (if verifier ∈ getters then Transport.after (p.write w at_ τ x) ()
            else if getters = [] ∧ at_.addedByLine = true then
              Transport.after (p.tell w at_ τ x) ()
            else .call (.give kind getters at_ τ x) fun u => .done (u, w))
        split
        · unfold Transport.after
          split <;> trivial
        · split
          · unfold Transport.after
            split <;> trivial
          · exact ⟨rfl, fun _ _ => trivial⟩
    | get => exact ⟨rfl, fun _ _ => trivial⟩
    | own => exact ⟨is, fun _ _ => trivial⟩
    | hear => exact ⟨rfl, fun _ _ => trivial⟩
    | «begin» => exact nomatch is
    | settle => exact nomatch is

/-- **Every stop of what a transport does for the prover meets a condition**: of a write, and
of a told value. -/
def Transport.WritesOnly (p : Transport M W R) (outside : Stop → Prop) : Prop :=
  (∀ w at_ τ x why, p.write w at_ τ x = .error why → outside why) ∧
    ∀ w at_ τ x why, p.tell w at_ τ x = .error why → outside why

/-- **The stops of a transport's writer are those of its writes.** -/
theorem Transport.writer_stops (p : Transport M W R) (verifier : Role)
    {outside : Stop → Prop} (quiet : p.WritesOnly outside) :
    ∀ op w, ((p.writer verifier).clause op w).Stops outside := by
  intro op w
  cases op with
  | give kind getters at_ τ x =>
      show Process.Stops (S := RSig M) outside
        (if verifier ∈ getters then Transport.after (p.write w at_ τ x) ()
          else if getters = [] ∧ at_.addedByLine = true then
            Transport.after (p.tell w at_ τ x) ()
          else .call (ROp.give kind getters at_ τ x) fun u => .done (u, w))
      split
      · unfold Transport.after
        split
        · trivial
        · next why failed => exact quiet.1 _ _ _ _ why failed
      · split
        · unfold Transport.after
          split
          · trivial
          · next why failed => exact quiet.2 _ _ _ _ why failed
        · exact fun _ _ => trivial
  | get => exact fun _ _ => trivial
  | own => exact fun _ _ => trivial
  | hear => exact fun _ _ => trivial
  | «begin» => exact fun _ _ => trivial
  | settle => exact fun _ _ => trivial

end

end

end Zkc.Core
