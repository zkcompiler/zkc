module

public import Zkc.Core.Scheme.Line.Telling
public import Zkc.Core.Scheme.Line.TransportJoin
public import Zkc.Core.World.RunsAsPaths
public import Zkc.Core.Projection.CoinsThrough
public import Zkc.Core.Format.Compose

@[expose] public section

/-!
What a telling line keeps, on every path.

A telling line draws a coin of the verifier that the prover hears from its own source of
units, and each of the two roles tells it. So a property of a protocol on every path whose
public coins range over their laws becomes, under the line, a property on every path whose
replies are a source's alone, where the line's own computations are defined and what it draws
is a value that the coin's law allows.

`Telling.Kept` is what the line owes at one clause, for an invariant of its state and a
condition on the protocol's events: an absorbed message leaves a state in the invariant; a
coin has its plan; the line's source of units gives valid units at the reach of a plan,
asking the world only what the source of answers has (nothing, where it computes); a decoder
gives a valid value or nothing. `Telling.onProtocol_kept` is the clause at one event, and
`Telling.run_kept` the protocol under the line (`Process.Follows.under`).

The property is an automaton whose state is the wire of the path as the prover has it
(`Transport.Wire`). Above the line an event adds a message of the prover to the verifier,
and at a coin that the line derives the value told at the prover's occurrence
(`Telling.wireStep`). Below the line an event adds what `Transport.wireOf` reads of it
(`Telling.wireAfter`), so the state reached on a run is the wire of the run's events. The
line's one stop of its own is a coin whose draws run out (`Telling.Exhausted`); a stop of the
protocol above the line is a stop below it, with the condition that it had.

The line asks a private coin of the prover below as it is, and no clause of another event asks
one (`Telling.onProtocol_letsCoinsThrough`). So the line commutes with a numbering of the
prover's attempts, which moves those coins and nothing else: the protocol under the line at a
number of an attempt is the line's run on the protocol at that number.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} {M : Model V} {fns : List (FnHeader V)} {σ : Type}

/-- **What an event of a protocol adds to the wire of a path**, as the prover has it under a
telling line: its message to the verifier; at a coin of the verifier that it hears, the value
told at its occurrence under the line; nothing else. -/
def Telling.wireStep (prover verifier : Role) (tellP : Key) :
    (op : GOp M) → (GSig M).Reply op → Transport.Wire M
  | .flow _ giver getters at_ τ x, _ =>
      if giver = prover ∧ verifier ∈ getters then [.message at_ τ x] else []
  | .given (.coin _) owner hearers at_ _ _ τ, v =>
      if owner = verifier ∧ prover ∈ hearers then [.told (at_.under (.line tellP)) τ v] else []
  | .given (.request _) .., _ => []

/-- The wire after an event below a line: what `Transport.wireOf` reads of the event, after
the wire before it. -/
def Telling.wireAfter (prover verifier : Role) (wire : Transport.Wire M) (op : GOp M)
    (reply : (GSig M).Reply op) : Transport.Wire M :=
  wire ++ Transport.wireOf prover verifier prover [Event.ofStep ⟨op, reply⟩]

/-- At a flow at an occurrence that no line added, the wire after it below a line is the wire
with what the flow adds above. -/
theorem Telling.wireAfter_flow (prover verifier : Role) (tellP : Key)
    (wire : Transport.Wire M) {kind : FlowKind} {giver : Role} {getters : List Role}
    {at_ : Occurrence} {τ : V.Ty} {x : M.Val τ} (written : at_.addedByLine = false) (u : Unit) :
    Telling.wireAfter prover verifier wire (.flow kind giver getters at_ τ x) u =
      wire ++ Telling.wireStep prover verifier tellP (.flow kind giver getters at_ τ x) u := by
  simp only [Telling.wireAfter, Event.ofStep, Transport.wireOf, Telling.wireStep, written]
  by_cases message : giver = prover ∧ verifier ∈ getters
  · rw [ite_eq_left message, ite_eq_left message]
  · rw [ite_eq_right message, ite_eq_right message]
    simp

/-- At a value that the world gives and that is no coin of the verifier that the prover
hears, the wire after it below a line is the wire with what it adds above: nothing. -/
theorem Telling.wireAfter_other (prover verifier : Role) (tellP : Key)
    (wire : Transport.Wire M) {kind : GivenKind V} {owner : Role} {hearers : List Role}
    {at_ : Occurrence} {ins : List V.Ty} {payload : HList M.Val ins} {τ : V.Ty}
    (other : ∀ law, kind = .coin law → ¬(owner = verifier ∧ prover ∈ hearers)) (v : M.Val τ) :
    Telling.wireAfter prover verifier wire (.given kind owner hearers at_ ins payload τ) v =
      wire ++ Telling.wireStep prover verifier tellP
        (.given kind owner hearers at_ ins payload τ) v := by
  cases kind with
  | request service =>
      simp [Telling.wireAfter, Event.ofStep, Transport.wireOf, Telling.wireStep]
  | coin law =>
      simp [Telling.wireAfter, Event.ofStep, Transport.wireOf, Telling.wireStep, other law rfl]

/-- A value that the world gives adds nothing to the wire below a line. -/
theorem Telling.wireAfter_given (prover verifier : Role) (wire : Transport.Wire M)
    {kind : GivenKind V} {owner : Role} {hearers : List Role} {at_ : Occurrence}
    {ins : List V.Ty} {payload : HList M.Val ins} {τ : V.Ty} (v : M.Val τ) :
    Telling.wireAfter prover verifier wire (.given kind owner hearers at_ ins payload τ) v =
      wire := by
  simp [Telling.wireAfter, Event.ofStep, Transport.wireOf]

/-- **What is asked of an event below a telling line**: a value that the prover gives
crosses, and the source has an answer at a value that the world gives. -/
def Telling.Below (prover : Role) (source : Zkc.Core.Source M) : GOp M → Prop
  | .flow _ giver _ _ τ x => giver = prover → Ty.Crosses M.toCarriers τ x
  | .given _ _ _ at_ _ _ τ => (source at_ τ).isSome = true

/-- What a line's source may ask below while a coin is drawn: a value that the world gives,
for which the source has an answer. A source that computes asks nothing; one that asks a
service asks its request. -/
def Telling.Asks (source : Zkc.Core.Source M) : GOp M → Prop
  | .flow .. => False
  | .given _ _ _ at_ _ _ τ => (source at_ τ).isSome = true

/-- A stop of the line that is a coin's draws run out. -/
def Telling.Exhausted (own : Key) (stop : List Role × Stop) : Prop :=
  ∃ at_, stop.2 = Telling.exhaustedAt own at_

/-- **What a telling line owes at one clause**, for an invariant of its state, a condition on
the protocol's events, a condition on the counts that a plan reads and a source of the
world's answers: a message that it absorbs leaves a state in the invariant; a coin that it
derives has its plan, whose counts meet the condition, and the state after the coin's label is
in the invariant; a decoder on the units of one draw gives a valid value or nothing; and the
line's own source of units, at such a count and from a state in the invariant, on every path
of the world's answers, asks only values that the world gives and has an answer for, never
stops, and returns the units of one draw, valid, with a state in the invariant. A source that
computes asks nothing, so this is that its computation is defined; for one that asks a service
it is a condition on the service's answers. -/
structure Telling.Kept (t : Telling M fns σ) (prover verifier : Role) (inv : σ → Prop)
    (here : GOp M → Prop) (asks : Nat → Prop) (source : Zkc.Core.Source M) : Prop where
  absorbs : ∀ s kind getters at_ τ (x : M.Val τ), inv s →
    here (.flow kind prover getters at_ τ x) → verifier ∈ getters →
    t.absorbs at_.slot kind τ = true → ∃ s', t.absorb s at_ τ x = .ok s' ∧ inv s'
  begins : ∀ s law hearers at_ ins (payload : HList M.Val ins) τ, inv s →
    here (.given (.coin law) verifier hearers at_ ins payload τ) → prover ∈ hearers →
    ∃ draw s', t.begin s at_ law τ = .ok (draw, s') ∧ inv s' ∧
      (Draw.reach draw ≠ 0 → asks (Draw.reach draw))
  decodes : ∀ {τ : V.Ty} (decoder : Decoder V fns t.unitTy τ) units,
    Draw.UnitsOf M t.unitTy decoder.count units →
      match decoder.decodeAt M t.fnTable units with
      | .ok (some v) => M.Valid τ v
      | .ok none => True
      | .error _ => False
  draws : ∀ (own : Key) (hearers : List Role) (at_ : Occurrence) (state : σ) count,
    count ≠ 0 → asks count → inv state →
      (t.source.onProtocol prover verifier own hearers at_ state count).Each
        (Source.Gives M source) (Telling.Asks source)
        (fun out => Draw.UnitsOf M t.unitTy count out.1 ∧ inv out.2) (fun _ => False)

variable (t : Telling M fns σ) {prover verifier : Role} {inv : σ → Prop} {here : GOp M → Prop}
  {asks : Nat → Prop} {permitted : ∀ op, (GSig M).Reply op → Prop}

/-- **The clause of a telling line at one event, on every path of a source's replies.** From
a state in the invariant, at an event that meets the condition: every value that the prover
gives below crosses and the source has an answer at every value asked of it; the clause
returns a reply that is permitted above, with the wire that the event adds above and a state
in the invariant; or it stops with a coin's draws run out. Asked of the condition: at a flow,
its reply is permitted, its occurrence is the program's and a message of the prover crosses;
at a coin that the line derives, every valid value is permitted and crosses; at every other
given value, the source has an answer, which is permitted. -/
theorem Telling.onProtocol_kept (apart : prover ≠ verifier)
    {source : Zkc.Core.Source M} (kept : t.Kept prover verifier inv here asks source)
    (tellP tellV own : Key)
    (flows : ∀ kind giver getters at_ τ (x : M.Val τ),
      here (.flow kind giver getters at_ τ x) →
        permitted (.flow kind giver getters at_ τ x) () ∧ at_.addedByLine = false ∧
          (giver = prover → Ty.Crosses M.toCarriers τ x))
    (heard : ∀ law hearers at_ ins (payload : HList M.Val ins) τ,
      here (.given (.coin law) verifier hearers at_ ins payload τ) → prover ∈ hearers →
        ∀ v, M.Valid τ v →
          permitted (.given (.coin law) verifier hearers at_ ins payload τ) v ∧
            Ty.Crosses M.toCarriers τ v)
    (others : ∀ kind owner hearers at_ ins (payload : HList M.Val ins) τ,
      here (.given kind owner hearers at_ ins payload τ) →
      (∀ law, kind = .coin law → ¬(owner = verifier ∧ prover ∈ hearers)) →
        (source at_ τ).isSome = true ∧
          ∀ v, source at_ τ = some v →
            permitted (.given kind owner hearers at_ ins payload τ) v)
    (op : GOp M) (s : σ) (wire : Transport.Wire M) (meets : here op) (holds : inv s) :
    Process.Follows (Source.Gives M source) (fun _ op => Telling.Below prover source op)
      (Telling.wireAfter prover verifier)
      (fun wire' out => permitted op out.1 ∧
        (wire' = wire ++ Telling.wireStep prover verifier tellP op out.1 ∧ inv out.2))
      (fun _ stop => Telling.Exhausted own stop) wire
      ((t.onProtocol prover verifier tellP tellV own).clause op s) := by
  cases op with
  | flow kind giver getters at_ τ x =>
      obtain ⟨ok, written, crosses⟩ := flows kind giver getters at_ τ x meets
      refine ⟨crosses, fun u _ => ?_⟩
      have step := Telling.wireAfter_flow prover verifier tellP wire (τ := τ) (x := x)
        (kind := kind) (giver := giver) (getters := getters) written u
      show Process.Follows _ _ _ _ _ _ (if _ then _ else _)
      split
      · next absorbed =>
          obtain ⟨same, gets, flagged⟩ := absorbed
          have same' := same.symm
          subst same'
          obtain ⟨s', taken, again⟩ := kept.absorbs s kind getters at_ τ x holds meets gets flagged
          unfold Telling.absorbed
          rw [taken]
          exact ⟨ok, step, again⟩
      · exact ⟨ok, step, holds⟩
  | given kind owner hearers at_ ins payload τ =>
      cases kind with
      | request service =>
          obtain ⟨answers, lifts⟩ := others (.request service) owner hearers at_ ins payload τ
            meets (fun _ same => nomatch same)
          exact ⟨answers, fun v given => ⟨lifts v given,
            Telling.wireAfter_other prover verifier tellP wire (kind := .request service)
              (fun _ same => nomatch same) v,
            holds⟩⟩
      | coin law =>
          show Process.Follows _ _ _ _ _ _ (if _ then _ else _)
          split
          · next told =>
              obtain ⟨same, hears⟩ := told
              have same' := same.symm
              subst same'
              obtain ⟨draw, s', begun, again, asked⟩ :=
                kept.begins s law hearers at_ ins payload τ holds meets hears
              unfold Telling.coinOnProtocol
              rw [begun]
              have units :
                  (t.source.onProtocol prover verifier own hearers at_ s'
                    (Draw.reach draw)).Each
                    (Source.Gives M source) (Telling.Asks source)
                    (fun out => Draw.UnitsOf M t.unitTy (Draw.reach draw) out.1 ∧ inv out.2)
                    (Telling.Exhausted own) := by
                by_cases zero : Draw.reach draw = 0
                · unfold Telling.Source.onProtocol
                  rw [ite_eq_left zero]
                  exact ⟨⟨fun _ inside => (nomatch inside), zero.symm⟩, again⟩
                · exact Process.Each.mono (fun _ _ ok => ok) (fun _ ok => ok) (fun _ ok => ok)
                    (fun _ no => False.elim no)
                    (kept.draws own hearers at_ s' _ zero (asked zero) again)
              refine Process.Follows.bind
                (Process.Each.followsAt wire
                  (fun op asked' => by
                    cases op with
                    | flow => exact asked'.elim
                    | given => exact ⟨asked', fun v => Telling.wireAfter_given prover verifier wire v⟩)
                  _ units) fun q' got result => ?_
              obtain ⟨rfl, ⟨each, len⟩, more⟩ := result
              cases found : draw.read M t.fnTable (Telling.exhaustedAt own at_) got.1 with
              | error why =>
                  exact Draw.read_stops M
                    (P := fun why => Telling.Exhausted own ([prover, verifier], why))
                    ⟨at_, rfl⟩
                    (fun decoder taken why first count failed => by
                      have given := kept.decodes decoder taken ⟨first, count⟩
                      rw [failed] at given
                      exact given.elim)
                    draw each (fun few => absurd len (Nat.ne_of_lt few)) found
              | ok value =>
                  have valid : M.Valid τ value :=
                    Draw.read_valid M
                      (fun decoder taken v ok read => by
                        have given := kept.decodes decoder taken ok
                        rw [read] at given
                        exact given)
                      draw each found
                  obtain ⟨allowed, crosses⟩ := heard law hearers at_ ins payload τ meets hears value
                    valid
                  refine ⟨fun _ => crosses, fun _ _ =>
                    ⟨fun same => absurd same.symm apart, fun _ _ => ⟨allowed, ?_, more⟩⟩⟩
                  simp [Telling.wireAfter, Event.ofStep, Transport.wireOf, Telling.wireStep,
                    Occurrence.addedByLine_under, hears, Ne.symm apart]
          · next untold =>
              obtain ⟨answers, lifts⟩ := others (.coin law) owner hearers at_ ins payload τ
                meets (fun _ same => by cases same; exact untold)
              exact ⟨answers, fun v given => ⟨lifts v given,
                Telling.wireAfter_other prover verifier tellP wire
                  (fun _ same => by cases same; exact untold) v,
                holds⟩⟩

/-- **The protocol under a telling line, on every path of a source's replies.** A protocol
that, on every path of the replies permitted above, meets the condition at each event, returns
with a condition on the path's wire and its result, and stops with a condition on the path's
wire and the stop: under the line, from a state in the invariant, on every path whose replies
are the source's, every value that the prover gives crosses and the source has an answer at
every value asked of it; and it returns with that condition, on the wire that
`Transport.wireOf` reads of the events, and a state in the invariant, or stops with the
condition above or with a coin's draws run out. -/
theorem Telling.run_kept (apart : prover ≠ verifier)
    {source : Zkc.Core.Source M} (kept : t.Kept prover verifier inv here asks source)
    (tellP tellV own : Key)
    (flows : ∀ kind giver getters at_ τ (x : M.Val τ),
      here (.flow kind giver getters at_ τ x) →
        permitted (.flow kind giver getters at_ τ x) () ∧ at_.addedByLine = false ∧
          (giver = prover → Ty.Crosses M.toCarriers τ x))
    (heard : ∀ law hearers at_ ins (payload : HList M.Val ins) τ,
      here (.given (.coin law) verifier hearers at_ ins payload τ) → prover ∈ hearers →
        ∀ v, M.Valid τ v →
          permitted (.given (.coin law) verifier hearers at_ ins payload τ) v ∧
            Ty.Crosses M.toCarriers τ v)
    (others : ∀ kind owner hearers at_ ins (payload : HList M.Val ins) τ,
      here (.given kind owner hearers at_ ins payload τ) →
      (∀ law, kind = .coin law → ¬(owner = verifier ∧ prover ∈ hearers)) →
        (source at_ τ).isSome = true ∧
          ∀ v, source at_ τ = some v →
            permitted (.given kind owner hearers at_ ins payload τ) v)
    {A : Type} {onDone : Transport.Wire M → A → Prop}
    {onStop : Transport.Wire M → List Role × Stop → Prop} (p : Protocol M A) (s : σ)
    (wire : Transport.Wire M) (holds : inv s)
    (does : Process.Follows permitted (fun _ op => here op)
      (fun wire op reply => wire ++ Telling.wireStep prover verifier tellP op reply) onDone
      onStop wire p) :
    Process.Follows (Source.Gives M source) (fun _ op => Telling.Below prover source op)
      (Telling.wireAfter prover verifier) (fun wire' out => onDone wire' out.1 ∧ inv out.2)
      (fun wire' stop => onStop wire' stop ∨ Telling.Exhausted own stop) wire
      ((t.onProtocol prover verifier tellP tellV own).run p s) :=
  Process.Follows.mono (fun _ _ ok => ok) (fun _ _ ok => ok)
    (fun _ _ result => by
      obtain ⟨_, ⟨rfl, kept'⟩, done⟩ := result
      exact ⟨done, kept'⟩)
    (fun _ _ stop => stop) _ _
    (Process.Follows.under (t.onProtocol prover verifier tellP tellV own)
      (fun above below state => below = above ∧ inv state)
      (fun op s above below meets related => by
        obtain ⟨rfl, holds'⟩ := related
        exact Process.Follows.mono (fun _ _ ok => ok) (fun _ _ ok => ok) (fun _ _ done => done)
          (fun _ _ stop => .inr stop) _ _
          (t.onProtocol_kept apart kept tellP tellV own flows heard others op s below meets
            holds'))
      (fun _ _ _ _ related stop => by obtain ⟨rfl, _⟩ := related; exact .inl stop)
      p s wire wire ⟨rfl, holds⟩ does)

/-- **A telling line lets the prover's private coins through**: a coin of the prover's that
nobody hears is asked below as it is, and no clause of another event asks one. So the line
commutes with a numbering of the prover's attempts (`Channel.LetsCoinsThrough.run_numbering`):
the protocol under the line at a number of an attempt is the protocol at that number under
the line. -/
theorem Telling.onProtocol_letsCoinsThrough (apart : prover ≠ verifier)
    (tellP tellV own : Key) :
    (t.onProtocol prover verifier tellP tellV own).LetsCoinsThrough prover where
  coins := by
    intro law at_ ins payload τ s
    show (if prover = verifier ∧ prover ∈ ([] : List Role) then _ else _) = _
    rw [ite_eq_right (fun both => apart both.1)]
  others := by
    intro op s unmoved
    cases op with
    | flow kind giver getters at_ τ x =>
        refine ⟨rfl, fun u _ => ?_⟩
        show Process.Each _ _ _ _ (if _ then _ else _)
        split
        · unfold Telling.absorbed
          split <;> trivial
        · trivial
    | given kind owner hearers at_ ins payload τ =>
        cases kind with
        | request service => exact ⟨unmoved, fun _ _ => trivial⟩
        | coin law =>
            show Process.Each _ _ _ _ (if _ then _ else _)
            split
            · unfold Telling.coinOnProtocol
              split
              · trivial
              · refine Process.Each.bind (onDone := fun _ => True) ?_ fun _ _ => ?_
                · unfold Telling.Source.onProtocol
                  split
                  · trivial
                  · split
                    · split <;> trivial
                    · exact ⟨rfl, fun _ _ => trivial⟩
                · split
                  · trivial
                  · exact ⟨rfl, fun _ _ => ⟨rfl, fun _ _ => trivial⟩⟩
            · exact ⟨unmoved, fun _ _ => trivial⟩

end

end Zkc.Core
