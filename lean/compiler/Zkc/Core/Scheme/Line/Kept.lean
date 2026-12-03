module

public import Zkc.Core.Scheme.Line.Telling
public import Zkc.Core.Scheme.Line.TransportJoin
public import Zkc.Core.World.RunsAsPaths
public import Zkc.Core.Format.Compose

@[expose] public section

/-!
What a telling line keeps, on every path.

A telling line whose source is squeezed asks nothing of the world: a coin of the verifier that
the prover hears is drawn from the line's state and told by each of the two roles. So a
property of a protocol on every path whose public coins range over their laws becomes, under
the line, a property on every path whose replies are a source's alone, where the line's own
computations are defined and what it draws is a value that the coin's law allows.

`Telling.Kept` is what the line owes at one clause, for an invariant of its state and a
condition on the protocol's events: an absorbed message leaves a state in the invariant; a
coin has its plan; the source gives valid units at each count that a plan reads; a decoder
gives a valid value or nothing. `Telling.onProtocol_kept` is the clause at one event, and
`Telling.run_kept` the protocol under the line (`Process.Follows.under`).

The property is an automaton whose state is the wire of the path as the prover has it
(`Transport.Wire`). Above the line an event adds a message of the prover to the verifier,
and at a coin that the line derives the value told at the prover's occurrence
(`Telling.wireStep`). Below the line an event adds what `Transport.wireOf` reads of it
(`Telling.wireAfter`), so the state reached on a run is the wire of the run's events. The
line's one stop of its own is a coin whose draws run out (`Telling.Exhausted`).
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

/-- The wire of a run's events is the wire of its first event, then the wire of the rest. -/
theorem Transport.wireOf_cons (prover verifier teller : Role) (e : Event M)
    (rest : List (Event M)) :
    Transport.wireOf prover verifier teller (e :: rest) =
      Transport.wireOf prover verifier teller [e] ++
        Transport.wireOf prover verifier teller rest := by
  cases e with
  | flow kind giver getters at_ τ x =>
      simp only [Transport.wireOf]
      split
      · rfl
      · split <;> rfl
  | given => rfl

/-- **The wire that the events of a run reach, one event after another, is the wire of the
events.** -/
theorem Transport.wireOf_foldl (prover verifier teller : Role) :
    ∀ (events : List (Event M)) (wire : Transport.Wire M),
      events.foldl (fun wire e => wire ++ Transport.wireOf prover verifier teller [e]) wire =
        wire ++ Transport.wireOf prover verifier teller events
  | [], wire => (List.append_nil wire).symm
  | e :: rest, wire => by
      rw [List.foldl_cons, Transport.wireOf_foldl prover verifier teller rest,
        Transport.wireOf_cons prover verifier teller e rest, List.append_assoc]

/-- At a flow at an occurrence of the program, the wire after it below a line is the wire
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

/-- **What is asked of an event below a telling line**: a value that the prover gives
crosses, and the source has an answer at a value that the world gives. -/
def Telling.Below (prover : Role) (source : Zkc.Core.Source M) : GOp M → Prop
  | .flow _ giver _ _ τ x => giver = prover → Ty.Crosses M.toCarriers τ x
  | .given _ _ _ at_ _ _ τ => (source at_ τ).isSome = true

/-- A stop of the line that is a coin's draws run out. -/
def Telling.Exhausted (own : Key) (stop : List Role × Stop) : Prop :=
  ∃ at_, stop.2 = Telling.exhaustedAt own at_

/-- **What a telling line with a squeezed source owes at one clause**, for an invariant of
its state, a condition on the protocol's events and a condition on the counts that a plan
reads: a message that it absorbs leaves a state in the invariant; a coin that it derives has
its plan, whose counts meet the condition, and the state after the coin's label is in the
invariant; a decoder on the units of one draw gives a valid value or nothing; and the source
at such a count gives the units of one draw, valid, and a state in the invariant. -/
structure Telling.Kept (t : Telling M fns σ) (prover verifier : Role) (inv : σ → Prop)
    (here : GOp M → Prop) (asks : Nat → Prop) : Prop where
  absorbs : ∀ s kind getters at_ τ (x : M.Val τ), inv s →
    here (.flow kind prover getters at_ τ x) → verifier ∈ getters →
    t.absorbs at_.slot kind τ = true → ∃ s', t.absorb s at_ τ x = .ok s' ∧ inv s'
  begins : ∀ s law hearers at_ ins (payload : HList M.Val ins) τ, inv s →
    here (.given (.coin law) verifier hearers at_ ins payload τ) → prover ∈ hearers →
    ∃ draw s', t.begin s at_ law τ = .ok (draw, s') ∧ inv s' ∧
      ∀ count, count ∈ Draw.counts draw → asks count
  decodes : ∀ {τ : V.Ty} (decoder : Decoder V fns t.unitTy τ) units,
    UnitsOf M t.unitTy decoder.count units →
      match decoder.decodeAt M t.fnTable units with
      | .ok (some v) => M.Valid τ v
      | .ok none => True
      | .error _ => False
  squeezes : ∃ squeeze, t.source = .squeezed squeeze ∧ ∀ s count, asks count → inv s →
    ∃ units s', squeeze s count = .ok (units, s') ∧ UnitsOf M t.unitTy count units ∧ inv s'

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
    (kept : t.Kept prover verifier inv here asks) (tellP tellV own : Key) (source : Zkc.Core.Source M)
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
              obtain ⟨squeeze, squeezed, squeezes⟩ := kept.squeezes
              unfold Telling.coinOnProtocol
              rw [begun]
              have drawn :
                  (draw.run M t.fnTable (t.source.onProtocol prover verifier own hearers at_)
                    (fun why => ([prover, verifier], why))
                    ([prover, verifier], Telling.exhaustedAt own at_) (s', 0)).Each
                    (Source.Gives M source) (fun _ => False)
                    (fun out => M.Valid τ out.1 ∧ inv out.2.1) (Telling.Exhausted own) := by
                refine Draw.run_valid (M := M) (inv := fun state : σ × Nat => inv state.1)
                  (asks := asks) (fun state count wanted kept' => ?_)
                  (fun decoder units ok => ?_) ⟨at_, rfl⟩ draw (s', 0) asked again
                · unfold Telling.Source.onProtocol
                  rw [squeezed]
                  obtain ⟨units, next, gave, valid, more⟩ :=
                    squeezes state.1 count wanted kept'
                  dsimp only
                  rw [gave]
                  exact ⟨valid, more⟩
                · have given := kept.decodes decoder units ok
                  cases found : decoder.decodeAt M t.fnTable units with
                  | ok value =>
                      rw [found] at given
                      cases value with
                      | some v => exact given
                      | none => trivial
                  | error stop => rw [found] at given; exact given.elim
              refine Process.Follows.bind
                (Process.Each.followsAt wire (fun _ no => False.elim no) _ drawn) fun q' out result => ?_
              obtain ⟨rfl, valid, more⟩ := result
              obtain ⟨allowed, crosses⟩ := heard law hearers at_ ins payload τ meets hears out.1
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
that, on every path of the replies permitted above, meets the condition at each event and
returns with a condition on the path's wire and its result: under the line, from a state in
the invariant, on every path whose replies are the source's, every value that the prover
gives crosses and the source has an answer at every value asked of it; and it returns with
that condition, on the wire that `Transport.wireOf` reads of the events, and a state in the
invariant, or stops with a coin's draws run out. -/
theorem Telling.run_kept (apart : prover ≠ verifier)
    (kept : t.Kept prover verifier inv here asks) (tellP tellV own : Key) (source : Zkc.Core.Source M)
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
    {A : Type} {onDone : Transport.Wire M → A → Prop} (p : Protocol M A) (s : σ)
    (wire : Transport.Wire M) (holds : inv s)
    (does : Process.Follows permitted (fun _ op => here op)
      (fun wire op reply => wire ++ Telling.wireStep prover verifier tellP op reply) onDone
      (fun _ _ => False) wire p) :
    Process.Follows (Source.Gives M source) (fun _ op => Telling.Below prover source op)
      (Telling.wireAfter prover verifier) (fun wire' out => onDone wire' out.1 ∧ inv out.2)
      (fun _ stop => Telling.Exhausted own stop) wire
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
        exact t.onProtocol_kept apart kept tellP tellV own source flows heard others op s below
          meets holds')
      (fun _ _ _ _ _ stop => stop.elim) p s wire wire ⟨rfl, holds⟩ does)

end

end Zkc.Core
