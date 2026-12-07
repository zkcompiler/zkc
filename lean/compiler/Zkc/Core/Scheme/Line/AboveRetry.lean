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
of what they compute: of an absorption and of a coin's draws (`Telling.StopsOnly`,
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
      exact Program.Phased.map site _
        (Program.Phased.under through quiet.2 site q s once)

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
variable {fns : List (FnHeader V)} {σ : Type}

/-- The prover's part of a telling line's source asks no effect of an attempt: it computes, or
hears a request. -/
theorem Telling.Source.onProver_asksNoAttempt {unitTy : V.Ty}
    (source : Telling.Source M σ unitTy) (verifier : Role) (own : Key) (at_ : Occurrence)
    (s : σ) (reach : Nat) :
    Program.AsksNoAttempt (source.onProver verifier own at_ s reach) := by
  unfold Telling.Source.onProver
  split
  · trivial
  · cases source with
    | squeezed squeeze =>
        dsimp only
        cases squeeze s reach <;> trivial
    | asked service ins question => exact ⟨rfl, fun _ _ => trivial⟩

/-- **The prover's side of a telling line lets attempts through**: it asks the marks and the
prover's own effects below as they are, and what it adds is a message and the hearing of a
request. -/
theorem Telling.onProver_through (t : Telling M fns σ) (verifier : Role) (tell own : Key) :
    (t.onProver verifier tell own).LetsAttemptsThrough where
  marks := t.onProver_marks verifier tell own
  coins := fun _ _ _ _ _ _ => rfl
  others := fun op s is => by
    cases op with
    | give kind getters at_ τ x =>
        refine ⟨rfl, fun u _ => ?_⟩
        show Program.AsksNoAttempt (if _ then t.absorbed id s at_ τ x u else .done (u, s))
        split
        · unfold Telling.absorbed
          split <;> trivial
        · trivial
    | hear kind owner at_ τ =>
        cases kind with
        | coin law =>
            show Program.AsksNoAttempt
              (if owner = verifier then t.coinOnProver verifier tell own s law at_ τ else _)
            split
            · unfold Telling.coinOnProver
              cases t.begin s at_ law τ with
              | error why => trivial
              | ok begun =>
                  refine Process.Each.bind
                    (t.source.onProver_asksNoAttempt verifier own at_ begun.2
                      (Draw.reach begun.1))
                    fun got _ => ?_
                  split
                  · trivial
                  · exact ⟨rfl, fun _ _ => trivial⟩
            · exact ⟨rfl, fun _ _ => trivial⟩
        | request service => exact ⟨rfl, fun _ _ => trivial⟩
    | get => exact ⟨rfl, fun _ _ => trivial⟩
    | own => exact ⟨is, fun _ _ => trivial⟩
    | «begin» => exact nomatch is
    | settle => exact nomatch is

/-- **Every stop of what a telling line computes meets a condition**: of the units of a
message and of a label, of the state's taking them, of a decoder's function, of a squeeze
where the line squeezes its units, the stop `undefined`, and the stop of a coin whose draws
ran out. -/
structure Telling.StopsOnly (t : Telling M fns σ) (outside : Stop → Prop) : Prop where
  units : ∀ at_ τ x why, t.units at_ τ x = .error why → outside why
  take : ∀ s units why, t.take s units = .error why → outside why
  label : ∀ at_ why, t.label at_ = .error why → outside why
  decoders : ∀ {τ : V.Ty} (decoder : Decoder V fns t.unitTy τ) units why,
    decoder.decodeAt M t.fnTable units = .error why → outside why
  squeezes : ∀ squeeze, t.source = .squeezed squeeze →
    ∀ s count why, squeeze s count = .error why → outside why
  undefined : outside .undefined
  exhausted : ∀ own at_, outside (Telling.exhaustedAt own at_)

/-- A stop of an absorption is one of what the line computes. -/
theorem Telling.StopsOnly.absorb {t : Telling M fns σ} {outside : Stop → Prop}
    (quiet : t.StopsOnly outside) {s : σ} {at_ : Occurrence} {τ : V.Ty} {x : M.Val τ}
    {why : Stop} (failed : t.absorb s at_ τ x = .error why) : outside why := by
  unfold Telling.absorb at failed
  cases made : t.units at_ τ x with
  | error stop =>
      rw [made] at failed
      cases failed
      exact quiet.units _ _ _ _ made
  | ok units =>
      rw [made] at failed
      exact quiet.take _ _ _ failed

/-- And a stop before a coin's draws. -/
theorem Telling.StopsOnly.begin {t : Telling M fns σ} {outside : Stop → Prop}
    (quiet : t.StopsOnly outside) {s : σ} {at_ : Occurrence} {law : V.LawKey} {τ : V.Ty}
    {why : Stop} (failed : t.begin s at_ law τ = .error why) : outside why := by
  unfold Telling.begin at failed
  cases planned : t.plan at_.slot law τ with
  | none => rw [planned] at failed; cases failed; exact quiet.undefined
  | some draw =>
      rw [planned] at failed
      dsimp only at failed
      cases made : t.label at_ with
      | error stop =>
          rw [made] at failed
          cases failed
          exact quiet.label _ _ made
      | ok label =>
          rw [made] at failed
          cases taken : t.take s label with
          | error stop =>
              have stops : (Except.error stop : Except Stop (Draw V fns t.unitTy τ × σ)) =
                  .error why := by simpa only [bind, Except.bind, taken] using failed
              cases stops
              exact quiet.take _ _ _ taken
          | ok next =>
              have stops : (Except.ok (draw, next) : Except Stop (Draw V fns t.unitTy τ × σ)) =
                  .error why := by simpa only [bind, Except.bind, taken] using failed
              cases stops

/-- **The stops of the prover's side of a telling line are those of what the line
computes.** -/
theorem Telling.onProver_stops (t : Telling M fns σ) (verifier : Role) (tell own : Key)
    {outside : Stop → Prop} (quiet : t.StopsOnly outside) :
    ∀ op s, ((t.onProver verifier tell own).clause op s).Stops outside := by
  intro op s
  cases op with
  | give kind getters at_ τ x =>
      intro u _
      show Process.Stops outside (if _ then t.absorbed id s at_ τ x u else .done (u, s))
      split
      · unfold Telling.absorbed
        split
        · trivial
        · next why failed => exact quiet.absorb failed
      · trivial
  | hear kind owner at_ τ =>
      cases kind with
      | coin law =>
          show Process.Stops outside
            (if owner = verifier then t.coinOnProver verifier tell own s law at_ τ else _)
          split
          · unfold Telling.coinOnProver
            cases began : t.begin s at_ law τ with
            | error why => exact quiet.begin began
            | ok begun =>
                refine Process.Each.every (here := fun _ => True)
                  (Process.Each.bind (onDone := fun _ => True) ?_ fun got _ => ?_)
                · unfold Telling.Source.onProver
                  split
                  · trivial
                  · cases source : t.source with
                    | squeezed squeeze =>
                        dsimp only
                        cases squeezed : squeeze begun.2 (Draw.reach begun.1) with
                        | ok out => trivial
                        | error why => exact quiet.squeezes squeeze source _ _ _ squeezed
                    | asked service ins question => exact ⟨trivial, fun _ _ => trivial⟩
                · cases found : begun.1.read M t.fnTable (Telling.exhaustedAt own at_)
                      got.1 with
                  | error why =>
                      exact Draw.read_stops M (valid := fun _ => True) (quiet.exhausted own at_)
                        (fun decoder units why _ _ failed =>
                          quiet.decoders decoder units why failed)
                        begun.1 (fun _ _ => trivial) (fun _ => quiet.undefined) found
                  | ok value => exact ⟨trivial, fun _ _ => trivial⟩
          · exact fun _ _ => trivial
      | request service => exact fun _ _ => trivial
  | get => exact fun _ _ => trivial
  | own => exact fun _ _ => trivial
  | «begin» => exact fun _ _ => trivial
  | settle => exact fun _ _ => trivial

/-- The prover's side of a telling line, as a role's side of a line: its stops are the
start's and those of what the line computes. -/
theorem Telling.proverLine_stops (t : Telling M fns σ) (verifier : Role) (tell own : Key)
    {start : Except Stop σ} {outside : Stop → Prop} (quiet : t.StopsOnly outside)
    (starts : ∀ why, start = .error why → outside why) :
    (t.proverLine verifier tell own start).StopsOnly outside :=
  ⟨starts, t.onProver_stops verifier tell own quiet⟩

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
