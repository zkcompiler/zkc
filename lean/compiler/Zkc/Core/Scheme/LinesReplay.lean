module

public import Zkc.Core.Scheme.LinesApart
public import Zkc.Core.Process.Within

@[expose] public section

/-!
The world in which a scheme's coins are derived, against the world in which they are asked:
the verifier that deploys is the asked verifier under a service that replays the suite.

`Scheme/LinesQuestion.lean` says what the verifier of the asked world puts into the question
of a draw. Here the verifier that deploys, whose line squeezes a coin's units from the
suite's state, is tied to it.

**The replay** (`Lines.Derived.replayed`): the suite's `start` on a session's bytes, then an
entry of a transcript at a time, `absorb` on its units and `squeeze` at each of its counts in
order; the suite's state after it and the units of the last draw of its last entry (none,
where that entry has no count). **The service that replays** (`Lines.Derived.served`) is a
channel below a role, with no state: a request at a draw's occurrence, of the service, that
carries bytes and a transcript and asks units of the suite's type, is answered by those units
of the replay; the count that it asks for is not read, the transcript's last count is. Every
other effect, and a request that does not meet all of that, is asked below as it is.

**The verifier** (`Lines.Derived.verifier_derived_within`). The verifier of a derived scheme
under its own lines where the coins are derived is within (`Process.Within`) its lines where
they are asked, under the service: on every path of replies, until it stops, it asks the same
effects in the same order, and where it returns the other returns the same. It may stop where
the suite's `start` or an `absorb` is not defined, since the asked world's transcript only
records and the replay computes at the next draw. Where it stops with a stop that `start` or
an `absorb` at some state gives (`Lines.Derived.StopsFirst`, a condition on the stop and not
on the place), nothing is said of the other, which may go on, return, or stop with another
stop. Where it
stops with any other stop, the other stops there with that stop. There is no
hypothesis beyond that the scheme is derived: none on the suite, on the values or on the
replies. It is not an equation of the two: for messages and a statement that cross, the
suite's members are defined (`Lines.Derived.takeUnits_valid`) and the derived line does not
stop first, which is not stated here.

**On a run** (`Lines.Derived.deployed_returns`, `Lines.Derived.deployed_draws`). A returning
path of the deployed verifier is a returning path of the asked verifier, answered by the
service: the deployed path's steps are the asked path's without its requests at a draw's
occurrence (`Lines.Derived.served_carried`), and at each such request the reply is the
replay's last units at the session's bytes and the transcript of the verifier's statement and
of everything that it has got, with the draw (`Lines.Derived.transcriptOf`, by
`Lines.Derived.verifier_asks`); and no two of those requests carry the same operands
(`Lines.Derived.verifier_questions_nodup`), so the replay is run at a transcript once a draw.
It is of one run: of two deployed runs that drew the same units nothing follows here, since
the replay is not said to be injective.

Why it holds. The two telling lines (`Lines.Derived.telling`, `Lines.Derived.asking`) have the
same `absorbs`, `units`, `label` and `plan`; they differ in the state, in `take` and in the
source of units. The suite's state is kept the replay of the transcript
(`Lines.Derived.Replays`): an entry more replays to the state after `absorb`
(`Lines.Derived.replayed_take`), a draw more to the state after `squeeze`, with that draw's
units last (`Lines.Derived.replayed_drawn`), and the statement's entries to the first state
(`Lines.Derived.replayedFrom_statement`). A clause at a time (`Lines.Derived.served_clause`),
with the schedule of a coin's draws over the two sources (`Draw.run_within`: a schedule over
one source of units is within the schedule over another under a channel, where each draw is).

The replay applies the suite's members by the functions that the derived line applies them by
(`Lines.Derived.takeUnits`, `Lines.Derived.squeezeAt`) and reads the units and the labels that
both lines write. And the two lines are two records of one telling line (`Telling`), so its
clauses are one code for both: how a coin begins (`Telling.begin`), how a message is absorbed
(`Telling.absorbed`), the verifier's coin (`Telling.coinOnVerifier`) and the schedule of a
coin's draws (`drawWithin`, `Draw.run`). So a fault inside any of those is in both and stops
nothing here; other theorems and the instances are what notice it. What stops here is a
fault in a field of the derived line's record: what its first state takes, which label it
writes, what it absorbs, whether a draw's state is kept.

Not here: the prover's line and the protocol's (the prover hears the verifier's request and
has no operands to replay from, so its statement is of a line with another source, not of a
channel below it); that the derived verifier does not stop first on values that cross; the
service as a function of its operands alone across schemes (the replay is by one record's
members).
-/

namespace Zkc.Core

/-! ## The schedule of a draw, under a channel -/

section
variable {S T : Sig} {H ρ ρ' σ U A : Type} {permitted : ∀ op, T.Reply op → Prop}
  {early : H → Prop} {c : Channel S T H σ} {R : ρ → ρ' → σ → Prop}

/-- What two sources of units, or two schedules over them, return alike: the same value, and
states that are related with the channel's. -/
abbrev DrawnAlike (R : ρ → ρ' → σ → Prop) {A : Type} (out : A × ρ) (out' : (A × ρ') × σ) :
    Prop :=
  out.1 = out'.1.1 ∧ R out.2 out'.1.2 out'.2

/-- The loop of draws over one source is within the loop over another under a channel, where
the sources are. -/
theorem drawWithin_within {left : ρ → Process T H (List U × ρ)}
    {right : ρ' → Process S H (List U × ρ')}
    (sources : ∀ s s' z, R s s' z →
      Process.Within permitted early (DrawnAlike R) (left s) (c.run (right s') z))
    (decode : List U → Except H (Option A)) (exhausted : H) :
    ∀ (bound : Nat) (s : ρ) (s' : ρ') (z : σ), R s s' z →
      Process.Within permitted early (DrawnAlike R) (drawWithin left decode exhausted bound s)
        (c.run (drawWithin right decode exhausted bound s') z)
  | 0, _, _, _, _ => .halt exhausted
  | bound + 1, s, s', z, holds => by
      unfold drawWithin
      rw [Channel.run_bind]
      refine Process.Within.bind (sources s s' z holds) fun out out' kept => ?_
      obtain ⟨⟨units', next'⟩, z'⟩ := out'
      obtain ⟨units, next⟩ := out
      obtain ⟨same, kept⟩ := kept
      cases same
      dsimp only
      cases decode units' with
      | error why => exact .halt why
      | ok found =>
          cases found with
          | some value => exact .done ⟨rfl, kept⟩
          | none => exact drawWithin_within sources decode exhausted bound next next' z' kept

/-- Values drawn one after another: the same. -/
theorem drawEach_within {left : ρ → Process T H (A × ρ)} {right : ρ' → Process S H (A × ρ')}
    (each : ∀ s s' z, R s s' z →
      Process.Within permitted early (DrawnAlike R) (left s) (c.run (right s') z)) :
    ∀ (count : Nat) (s : ρ) (s' : ρ') (z : σ), R s s' z →
      Process.Within permitted early (DrawnAlike R) (drawEach left count s)
        (c.run (drawEach right count s') z)
  | 0, _, _, _, holds => .done ⟨rfl, holds⟩
  | count + 1, s, s', z, holds => by
      unfold drawEach
      rw [Channel.run_bind]
      refine Process.Within.bind (each s s' z holds) fun out out' kept => ?_
      obtain ⟨same, kept⟩ := kept
      rw [Channel.run_map]
      refine Process.Within.map (drawEach_within each count out.2 out'.1.2 out'.2 kept) _ _
        fun rest rest' alike => ?_
      exact ⟨by rw [same, alike.1], alike.2⟩

end

section
variable {V : Vocabulary} {M : Model V} {fns : List (FnHeader V)} {unitTy : V.Ty}
  {S T : Sig} {H ρ ρ' σ : Type} {permitted : ∀ op, T.Reply op → Prop} {early : H → Prop}
  {c : Channel S T H σ} {R : ρ → ρ' → σ → Prop} {fnTable : FnTable M fns}
  {left : ρ → Nat → Process T H (List (M.Val unitTy) × ρ)}
  {right : ρ' → Nat → Process S H (List (M.Val unitTy) × ρ')} {blame : Stop → H}
  {exhausted : H}

mutual
  /-- **The schedule of a draw over one source of units is within the schedule over another
  under a channel**, with the same value and related states, where each draw of the one source
  is within the draw of the other under the channel. The decoders, their bounds and the stops
  of the schedule are the same on the two sides. -/
  theorem Draw.run_within
      (sources : ∀ s s' z count, R s s' z →
        Process.Within permitted early (DrawnAlike R) (left s count)
          (c.run (right s' count) z)) :
      ∀ {τ : V.Ty} (draw : Draw V fns unitTy τ) (s : ρ) (s' : ρ') (z : σ), R s s' z →
        Process.Within permitted early (DrawnAlike R)
          (draw.run M fnTable left blame exhausted s)
          (c.run (draw.run M fnTable right blame exhausted s') z)
    | _, .decoded decoder, s, s', z, holds => by
        unfold Draw.run
        exact drawWithin_within (fun s s' z holds => sources s s' z decoder.count holds) _
          exhausted decoder.draws s s' z holds
    | _, .unit, s, s', z, holds => by
        unfold Draw.run
        rw [Channel.run_bind]
        refine Process.Within.bind (sources s s' z 1 holds) fun out out' kept => ?_
        obtain ⟨⟨units', next'⟩, z'⟩ := out'
        obtain ⟨units, next⟩ := out
        obtain ⟨same, kept⟩ := kept
        cases same
        match units' with
        | [] => exact .halt _
        | [_] => exact .done ⟨rfl, kept⟩
        | _ :: _ :: _ => exact .halt _
    | _, .units count, s, s', z, holds => by
        unfold Draw.run
        exact sources s s' z count holds
    | _, .bool index, s, s', z, holds => by
        unfold Draw.run
        rw [Channel.run_map]
        exact Process.Within.map (Draw.run_within sources index s s' z holds) _ _
          fun out out' kept => ⟨by rw [kept.1], kept.2⟩
    | _, .empty _, _, _, _, holds => .done ⟨rfl, holds⟩
    | _, .each _ count one, s, s', z, holds => by
        unfold Draw.run
        exact drawEach_within
          (fun s s' z holds => Draw.run_within sources one s s' z holds) count s s' z holds
    | _, .tuple _ parts, s, s', z, holds => by
        unfold Draw.run
        exact Draws.run_within sources parts s s' z holds
  theorem Draws.run_within
      (sources : ∀ s s' z count, R s s' z →
        Process.Within permitted early (DrawnAlike R) (left s count)
          (c.run (right s' count) z)) :
      ∀ {τs : Tys V.TypeKey} (draws : Draws V fns unitTy τs) (s : ρ) (s' : ρ') (z : σ),
        R s s' z →
        Process.Within permitted early (DrawnAlike R)
          (draws.run M fnTable left blame exhausted s)
          (c.run (draws.run M fnTable right blame exhausted s') z)
    | _, .nil, _, _, _, holds => .done ⟨rfl, holds⟩
    | _, .cons first others, s, s', z, holds => by
        unfold Draws.run
        rw [Channel.run_bind]
        refine Process.Within.bind (Draw.run_within sources first s s' z holds)
          fun head head' kept => ?_
        rw [Channel.run_map]
        exact Process.Within.map
          (Draws.run_within sources others head.2 head'.1.2 head'.2 kept.2) _ _
          fun rest rest' alike => ⟨by rw [kept.1, alike.1], alike.2⟩
end

end

namespace Lines

section
variable {V : Vocabulary} (M : Model V) (L : Lines V)

/-! ## The suite's replay of a transcript -/

/-- The suite's state after draws of counts in order, with the units of the last draw. -/
def Derived.squeezedAll (d : L.DerivedPart) :
    M.Val d.stateTy × List (M.Val d.unitTy) → List Nat →
      Except Stop (M.Val d.stateTy × List (M.Val d.unitTy))
  | acc, [] => .ok acc
  | acc, count :: rest =>
      match d.squeezeAt M L acc.1 count with
      | .ok out => Derived.squeezedAll d (out.2, out.1) rest
      | .error why => .error why

/-- The suite's state after an entry of a transcript: its units absorbed, then a draw at each
of its counts in order. -/
def Derived.replayedEntry (d : L.DerivedPart) (acc : M.Val d.stateTy × List (M.Val d.unitTy))
    (entry : List (M.Val d.unitTy) × (List Nat × Unit)) :
    Except Stop (M.Val d.stateTy × List (M.Val d.unitTy)) :=
  match d.takeUnits M L acc.1 entry.1 with
  | .ok taken => d.squeezedAll M L (taken, []) entry.2.1
  | .error why => .error why

/-- The suite's state after the entries of a transcript in order, from a state. -/
def Derived.replayedFrom (d : L.DerivedPart) :
    M.Val d.stateTy × List (M.Val d.unitTy) → List (List (M.Val d.unitTy) × (List Nat × Unit)) →
      Except Stop (M.Val d.stateTy × List (M.Val d.unitTy))
  | acc, [] => .ok acc
  | acc, entry :: rest =>
      match d.replayedEntry M L acc entry with
      | .ok next => Derived.replayedFrom d next rest
      | .error why => .error why

/-- **The suite's replay of a session's bytes and a transcript**: `start` on the bytes, then
an entry at a time, `absorb` on its units and `squeeze` at each of its counts in order. It
gives the suite's state after the transcript and the units of the last draw of its last entry,
which are none where that entry has no count or the transcript has no entry; or the stop of
the first member that stops. What a telling line of the derived world computes as it goes
(`Lines.Derived.telling`), computed from what a request of the asked world carries. -/
def Derived.replayed (d : L.DerivedPart) (session : M.Val bytesTy)
    (transcript : List (List (M.Val d.unitTy) × (List Nat × Unit))) :
    Except Stop (M.Val d.stateTy × List (M.Val d.unitTy)) :=
  match Local.result (d.start.eval M (L.fnTable M) (.cons session .nil)) with
  | .ok (.cons s .nil) => d.replayedFrom M L (s, []) transcript
  | .error why => .error why

variable {M L}

/-- Draws at counts and then at one more. -/
theorem Derived.squeezedAll_snoc (d : L.DerivedPart) (count : Nat) :
    ∀ (counts : List Nat) (acc acc' : M.Val d.stateTy × List (M.Val d.unitTy)),
      d.squeezedAll M L acc counts = .ok acc' →
      d.squeezedAll M L acc (counts ++ [count]) =
        (match d.squeezeAt M L acc'.1 count with
        | .ok out => .ok (out.2, out.1)
        | .error why => .error why)
  | [], acc, acc', done => by
      cases done
      show (match d.squeezeAt M L acc.1 count with
        | .ok out => Derived.squeezedAll M L d (out.2, out.1) []
        | .error why => .error why) = _
      cases d.squeezeAt M L acc.1 count <;> rfl
  | first :: rest, acc, acc', done => by
      have step : (match d.squeezeAt M L acc.1 first with
          | .ok out => Derived.squeezedAll M L d (out.2, out.1) rest
          | .error why => .error why) = .ok acc' := done
      show (match d.squeezeAt M L acc.1 first with
        | .ok out => Derived.squeezedAll M L d (out.2, out.1) (rest ++ [count])
        | .error why => .error why) = _
      cases drawn : d.squeezeAt M L acc.1 first with
      | error why => rw [drawn] at step; cases step
      | ok out =>
          rw [drawn] at step
          exact Derived.squeezedAll_snoc d count rest _ acc' step

/-- The entries of a transcript and then more. -/
theorem Derived.replayedFrom_append (d : L.DerivedPart)
    (rest : List (List (M.Val d.unitTy) × (List Nat × Unit))) :
    ∀ (base : List (List (M.Val d.unitTy) × (List Nat × Unit)))
      (acc : M.Val d.stateTy × List (M.Val d.unitTy)),
      d.replayedFrom M L acc (base ++ rest) =
        (match d.replayedFrom M L acc base with
        | .ok next => d.replayedFrom M L next rest
        | .error why => .error why)
  | [], _ => rfl
  | entry :: base, acc => by
      show (match d.replayedEntry M L acc entry with
        | .ok next => Derived.replayedFrom M L d next (base ++ rest)
        | .error why => .error why) =
        (match (match d.replayedEntry M L acc entry with
          | .ok next => Derived.replayedFrom M L d next base
          | .error why => .error why) with
        | .ok next => d.replayedFrom M L next rest
        | .error why => .error why)
      cases d.replayedEntry M L acc entry with
      | error why => rfl
      | ok next => exact Derived.replayedFrom_append d rest base next

/-- The replay of a transcript and then more entries. -/
theorem Derived.replayed_append (d : L.DerivedPart) (session : M.Val bytesTy)
    (base rest : List (List (M.Val d.unitTy) × (List Nat × Unit))) :
    d.replayed M L session (base ++ rest) =
      (match d.replayed M L session base with
      | .ok next => d.replayedFrom M L next rest
      | .error why => .error why) := by
  unfold Derived.replayed
  cases Local.result (d.start.eval M (L.fnTable M) (.cons session .nil)) with
  | error why => rfl
  | ok out =>
      cases out with
      | cons s rest' =>
          cases rest'
          exact Derived.replayedFrom_append d rest base (s, [])

/-- One entry, from a state. -/
theorem Derived.replayedFrom_one (d : L.DerivedPart)
    (acc : M.Val d.stateTy × List (M.Val d.unitTy))
    (entry : List (M.Val d.unitTy) × (List Nat × Unit)) :
    d.replayedFrom M L acc [entry] = d.replayedEntry M L acc entry := by
  show (match d.replayedEntry M L acc entry with
    | .ok next => Derived.replayedFrom M L d next []
    | .error why => .error why) = _
  cases d.replayedEntry M L acc entry <;> rfl

/-- **A transcript with one more entry, of units and no draw, replays to the state that
takes the units.** -/
theorem Derived.replayed_take {d : L.DerivedPart} {session : M.Val bytesTy}
    {transcript : List (List (M.Val d.unitTy) × (List Nat × Unit))}
    {s s' : M.Val d.stateTy} {last units : List (M.Val d.unitTy)}
    (at_ : d.replayed M L session transcript = .ok (s, last))
    (taken : d.takeUnits M L s units = .ok s') :
    d.replayed M L session (transcript ++ [(units, ([], ()))]) = .ok (s', []) := by
  rw [Derived.replayed_append, at_]
  show d.replayedFrom M L (s, last) [(units, ([], ()))] = _
  rw [Derived.replayedFrom_one]
  show (match d.takeUnits M L s units with
    | .ok taken => d.squeezedAll M L (taken, []) []
    | .error why => .error why) = _
  rw [taken]
  rfl

/-- **A transcript with one more draw at its last entry replays to the state after the
suite's `squeeze` at the draw's count, with that draw's units last**; or stops as the
`squeeze` does. -/
theorem Derived.replayed_drawn {d : L.DerivedPart} {session : M.Val bytesTy}
    {transcript : List (List (M.Val d.unitTy) × (List Nat × Unit))}
    {s : M.Val d.stateTy} {last : List (M.Val d.unitTy)} (some_ : transcript ≠ [])
    (at_ : d.replayed M L session transcript = .ok (s, last)) (count : Nat) :
    d.replayed M L session (Transcript.drawn transcript count) =
      (match d.squeezeAt M L s count with
      | .ok out => .ok (out.2, out.1)
      | .error why => .error why) := by
  rcases List.eq_nil_or_concat transcript with none_ | ⟨base, entry, same⟩
  · exact absurd none_ some_
  · rw [List.concat_eq_append] at same
    subst same
    rw [Transcript.drawn_append, Derived.replayed_append]
    rw [Derived.replayed_append] at at_
    cases before : d.replayed M L session base with
    | error why => rw [before] at at_; cases at_
    | ok acc =>
        rw [before] at at_
        have one : d.replayedEntry M L acc entry = .ok (s, last) := by
          rw [← Derived.replayedFrom_one]
          exact at_
        show d.replayedFrom M L acc [(entry.1, (entry.2.1 ++ [count], ()))] = _
        rw [Derived.replayedFrom_one]
        have entered : (match d.takeUnits M L acc.1 entry.1 with
            | .ok taken => d.squeezedAll M L (taken, []) entry.2.1
            | .error why => .error why) = .ok (s, last) := one
        show (match d.takeUnits M L acc.1 entry.1 with
          | .ok taken => d.squeezedAll M L (taken, []) (entry.2.1 ++ [count])
          | .error why => .error why) = _
        cases took : d.takeUnits M L acc.1 entry.1 with
        | error why => rw [took] at entered; cases entered
        | ok taken =>
            rw [took] at entered
            exact Derived.squeezedAll_snoc d count entry.2.1 _ _ entered

/-- **The transcript before the run replays to the first state of the derived world**: the
statement's entries, each absorbed, from `start`. -/
theorem Derived.replayedFrom_statement (d : L.DerivedPart) :
    ∀ (inputs : List (List (M.Val d.unitTy))) (s s' : M.Val d.stateTy)
      (last : List (M.Val d.unitTy)), takeEach (d.takeUnits M L) s inputs = .ok s' →
      ∃ last', d.replayedFrom M L (s, last) (inputs.map fun units => (units, ([], ()))) =
        .ok (s', last')
  | [], s, s', last, taken => by
      cases taken
      exact ⟨last, rfl⟩
  | units :: rest, s, s', last, taken => by
      have step := taken
      unfold takeEach at step
      cases took : d.takeUnits M L s units with
      | error why => rw [took] at step; cases step
      | ok next =>
          rw [took] at step
          obtain ⟨last', rest_⟩ := Derived.replayedFrom_statement d rest next s' [] step
          refine ⟨last', ?_⟩
          show (match d.replayedEntry M L (s, last) (units, ([], ())) with
            | .ok next => Derived.replayedFrom M L d next
                (rest.map fun units => (units, ([], ())))
            | .error why => .error why) = _
          have entry : d.replayedEntry M L (s, last) (units, ([], ())) = .ok (next, []) := by
            show (match d.takeUnits M L s units with
              | .ok taken => d.squeezedAll M L (taken, []) []
              | .error why => .error why) = _
            rw [took]
            rfl
          rw [entry]
          exact rest_

/-! ## The service that replays -/

variable (M L)

/-- What a request carries, where its operands are the line's: bytes, and a transcript of the
suite's units. -/
def Derived.carried (d : L.DerivedPart) :
    ((ins : List V.Ty) × HList M.Val ins) →
      Option (M.Val bytesTy × List (List (M.Val d.unitTy) × (List Nat × Unit)))
  | ⟨[τ₀, τ], .cons session (.cons x .nil)⟩ =>
      if same : τ₀ = bytesTy ∧ τ = transcriptTy d.unitTy then
        some (same.1 ▸ session, (same.2 ▸ x : M.Val (transcriptTy d.unitTy)))
      else none
  | ⟨_ :: _ :: _ :: _, _⟩ => none
  | ⟨[_], _⟩ => none
  | ⟨[], _⟩ => none

/-- **The service that replays the suite**, as a channel below a role: a request at the
occurrence of a draw of the line (`Lines.drawOf`), of the service, that carries bytes and a
transcript and asks units of the suite's unit type, is answered by the units of the last draw
of the suite's replay of those bytes and that transcript, or stops as the replay does. The
count that the request asks units for is not read: the units are of the transcript's last
count, which is the request's where the asked line wrote the transcript
(`Lines.Derived.asksOf`). Every other effect is asked below as it is, and so is a request at a
draw's occurrence that is of another service, asks units of another type, or carries
something else. It keeps no state: its answer is a function of what the request carries. -/
def Derived.served (d : L.DerivedPart) (service own : Key) :
    Channel (RSig M) (RSig M) Stop Unit where
  clause
    | .own (.request asked) hearers at' ins payload (.seq unit (some count)), _ =>
        match drawOf own at', d.carried M L ⟨ins, payload⟩ with
        | some _, some carried =>
            if same : asked = service ∧ unit = d.unitTy then
              match d.replayed M L carried.1 carried.2 with
              | .ok out => .done ((same.2 ▸ out.2 : List (M.Val unit)), ())
              | .error why => .halt why
            else
              .call (.own (.request asked) hearers at' ins payload (.seq unit (some count)))
                fun v => .done (v, ())
        | _, _ =>
            .call (.own (.request asked) hearers at' ins payload (.seq unit (some count)))
              fun v => .done (v, ())
    | op, _ => .call op fun v => .done (v, ())

variable {M L}

/-- **The service's answer to a draw's request of the line**: the last units of the replay of
the bytes and the transcript that it carries. -/
theorem Derived.served_draw (d : L.DerivedPart) (service own : Key) (hearers : List Role)
    {at' at_ : Occurrence} {n : Nat} (draw : drawOf own at' = some (at_, n)) (count : Nat)
    (session : M.Val bytesTy)
    (transcript : List (List (M.Val d.unitTy) × (List Nat × Unit))) :
    (d.served M L service own).clause
        (.own (.request service) hearers at' [bytesTy, transcriptTy d.unitTy]
          (.cons session (.cons transcript .nil)) (.seq d.unitTy (some count))) () =
      (match d.replayed M L session transcript with
      | .ok out => .done (out.2, ())
      | .error why => .halt why) := by
  have carries : d.carried M L
      ⟨[bytesTy, transcriptTy d.unitTy], .cons session (.cons transcript .nil)⟩ =
        some (session, transcript) := by
    show (if same : bytesTy = bytesTy ∧ transcriptTy d.unitTy = transcriptTy d.unitTy then
      some (same.1 ▸ session, (same.2 ▸ transcript : M.Val (transcriptTy d.unitTy)))
      else none) = _
    rw [dite_eq_left ⟨rfl, rfl⟩]
  simp only [Derived.served, draw, carries, and_self, ↓reduceDIte]

/-- A request at an occurrence that is no draw's is asked below as it is. -/
theorem Derived.served_unadded (d : L.DerivedPart) (service own : Key) {asked : Key}
    {hearers : List Role} {at_ : Occurrence} {ins : List V.Ty} {payload : HList M.Val ins}
    {τ : V.Ty} (unadded : drawOf own at_ = none) :
    (d.served M L service own).clause (.own (.request asked) hearers at_ ins payload τ) () =
      .call (.own (.request asked) hearers at_ ins payload τ) fun v => .done (v, ()) := by
  cases τ <;> first
    | rfl
    | (rename_i size
       cases size <;> first
         | rfl
         | simp only [Derived.served, unadded])

variable (M L)

/-- **The suite's state is the replay of the session's bytes and a transcript.** -/
def Derived.Replays (d : L.DerivedPart) (s : M.Val d.stateTy)
    (transcript : List (List (M.Val d.unitTy) × (List Nat × Unit))) : Prop :=
  ∃ last, d.replayed M L (labelValue M d.session d.sessionBytes) transcript = .ok (s, last)

/-- **A stop that the derived world's line makes before the asked world's line computes
anything**: of the suite's `absorb` at some state and units, or of its `start` on the
session's bytes. -/
def Derived.StopsFirst (d : L.DerivedPart) (why : Stop) : Prop :=
  (∃ s units, d.takeUnits M L s units = .error why) ∨
    Local.result (d.start.eval M (L.fnTable M)
      (.cons (labelValue M d.session d.sessionBytes) .nil)) = .error why

variable {M L}

/-- The derived world's line begins no coin that has no plan. -/
theorem Derived.telling_begin_none {d : L.DerivedPart} {s : M.Val d.stateTy} {at_ : Occurrence}
    {law : V.LawKey} {τ : V.Ty} (planned : d.plan L at_.slot law τ = none) :
    (d.telling M L).begin s at_ law τ = .error .undefined := by
  unfold Telling.begin
  rw [show (d.telling M L).plan at_.slot law τ = d.plan L at_.slot law τ from rfl, planned]

/-- Nor the asked world's. -/
theorem Derived.asking_begin_none {d : L.DerivedPart} {service : Key}
    {transcript : List (List (M.Val d.unitTy) × (List Nat × Unit))} {at_ : Occurrence}
    {law : V.LawKey} {τ : V.Ty} (planned : d.plan L at_.slot law τ = none) :
    (d.asking M L service).begin transcript at_ law τ = .error .undefined := by
  unfold Telling.begin
  rw [show (d.asking M L service).plan at_.slot law τ = d.plan L at_.slot law τ from rfl,
    planned]

/-- A coin whose label has no units stops the derived world's line as the label does. -/
theorem Derived.telling_begin_unlabelled {d : L.DerivedPart} {s : M.Val d.stateTy}
    {at_ : Occurrence} {law : V.LawKey} {τ : V.Ty}
    {draw : Draw V L.admitted.program.headers.fns d.unitTy τ} {why : Stop}
    (planned : d.plan L at_.slot law τ = some draw)
    (labelled : d.labelUnits M L (Lines.refusesAt at_) (drawLabel at_.slot.site)
      (drawLabel_bytes at_.slot.site) = .error why) :
    (d.telling M L).begin s at_ law τ = .error why := by
  unfold Telling.begin
  rw [show (d.telling M L).plan at_.slot law τ = d.plan L at_.slot law τ from rfl, planned]
  show (d.labelUnits M L (Lines.refusesAt at_) (drawLabel at_.slot.site)
    (drawLabel_bytes at_.slot.site) >>= fun label =>
      d.takeUnits M L s label >>= fun next => Except.ok (draw, next)) = _
  rw [labelled]
  rfl

/-- And the asked world's. -/
theorem Derived.asking_begin_unlabelled {d : L.DerivedPart} {service : Key}
    {transcript : List (List (M.Val d.unitTy) × (List Nat × Unit))} {at_ : Occurrence}
    {law : V.LawKey} {τ : V.Ty} {draw : Draw V L.admitted.program.headers.fns d.unitTy τ}
    {why : Stop} (planned : d.plan L at_.slot law τ = some draw)
    (labelled : d.labelUnits M L (Lines.refusesAt at_) (drawLabel at_.slot.site)
      (drawLabel_bytes at_.slot.site) = .error why) :
    (d.asking M L service).begin transcript at_ law τ = .error why := by
  unfold Telling.begin
  rw [show (d.asking M L service).plan at_.slot law τ = d.plan L at_.slot law τ from rfl,
    planned]
  show (d.labelUnits M L (Lines.refusesAt at_) (drawLabel at_.slot.site)
    (drawLabel_bytes at_.slot.site) >>= fun label =>
      Except.ok (draw, transcript ++ [(label, (([] : List Nat), ()))])) = _
  rw [labelled]
  rfl

/-- How the derived world's line begins a coin with a plan and a label: the suite's state
takes the label's units. -/
theorem Derived.telling_begin {d : L.DerivedPart} {s : M.Val d.stateTy} {at_ : Occurrence}
    {law : V.LawKey} {τ : V.Ty} {draw : Draw V L.admitted.program.headers.fns d.unitTy τ}
    {label : List (M.Val d.unitTy)} (planned : d.plan L at_.slot law τ = some draw)
    (labelled : d.labelUnits M L (Lines.refusesAt at_) (drawLabel at_.slot.site)
      (drawLabel_bytes at_.slot.site) = .ok label) :
    (d.telling M L).begin s at_ law τ =
      (d.takeUnits M L s label >>= fun next => Except.ok (draw, next)) := by
  unfold Telling.begin
  rw [show (d.telling M L).plan at_.slot law τ = d.plan L at_.slot law τ from rfl, planned]
  show (d.labelUnits M L (Lines.refusesAt at_) (drawLabel at_.slot.site)
    (drawLabel_bytes at_.slot.site) >>= fun label =>
      d.takeUnits M L s label >>= fun next => Except.ok (draw, next)) = _
  rw [labelled]
  rfl

/-- And the asked world's: the label's units are an entry of the transcript. -/
theorem Derived.asking_begin {d : L.DerivedPart} {service : Key}
    {transcript : List (List (M.Val d.unitTy) × (List Nat × Unit))} {at_ : Occurrence}
    {law : V.LawKey} {τ : V.Ty} {draw : Draw V L.admitted.program.headers.fns d.unitTy τ}
    {label : List (M.Val d.unitTy)} (planned : d.plan L at_.slot law τ = some draw)
    (labelled : d.labelUnits M L (Lines.refusesAt at_) (drawLabel at_.slot.site)
      (drawLabel_bytes at_.slot.site) = .ok label) :
    (d.asking M L service).begin transcript at_ law τ =
      .ok (draw, transcript ++ [(label, ([], ()))]) := by
  unfold Telling.begin
  rw [show (d.asking M L service).plan at_.slot law τ = d.plan L at_.slot law τ from rfl,
    planned]
  show (d.labelUnits M L (Lines.refusesAt at_) (drawLabel at_.slot.site)
    (drawLabel_bytes at_.slot.site) >>= fun label =>
      Except.ok (draw, transcript ++ [(label, (([] : List Nat), ()))])) = _
  rw [labelled]
  rfl

/-- The derived world's source of a draw's units, where the suite's `squeeze` gives them. -/
theorem Derived.telling_source_ok {d : L.DerivedPart} (own : Key) (hearers : List Role)
    (at_ : Occurrence) {sL : M.Val d.stateTy × Nat} {count : Nat}
    {out : List (M.Val d.unitTy) × M.Val d.stateTy}
    (squeezed : d.squeezeAt M L sL.1 count = .ok out) :
    (d.telling M L).source.onVerifier own hearers at_ sL count =
      .done (out.1, (out.2, sL.2 + 1)) := by
  show Telling.Source.onVerifier (.squeezed (d.squeezeAt M L)) own hearers at_ sL count = _
  unfold Telling.Source.onVerifier
  dsimp only
  rw [squeezed]
  rfl

/-- And where it stops. -/
theorem Derived.telling_source_error {d : L.DerivedPart} (own : Key) (hearers : List Role)
    (at_ : Occurrence) {sL : M.Val d.stateTy × Nat} {count : Nat} {why : Stop}
    (squeezed : d.squeezeAt M L sL.1 count = .error why) :
    (d.telling M L).source.onVerifier own hearers at_ sL count = .halt why := by
  show Telling.Source.onVerifier (.squeezed (d.squeezeAt M L)) own hearers at_ sL count = _
  unfold Telling.Source.onVerifier
  dsimp only
  rw [squeezed]
  rfl

/-- **One clause of the verifier's line**: the derived world's is within the asked world's
under the service that replays, with the same reply and states of which the one is the replay
of the other. At an effect at an occurrence of a program. -/
theorem Derived.served_clause (d : L.DerivedPart) (service tell own : Key) (op : ROp M)
    (program : (ROp.occurrence M op).OfProgram) (s : M.Val d.stateTy)
    (transcript : List (List (M.Val d.unitTy) × (List Nat × Unit)))
    (replays : d.Replays M L s transcript) :
    Process.Within (fun _ _ => True) (d.StopsFirst M L)
      (fun out out' => out.1 = out'.1.1 ∧ d.Replays M L out.2 out'.1.2)
      (((d.telling M L).onVerifier L.prover tell own).clause op s)
      ((d.served M L service own).run
        (((d.asking M L service).onVerifier L.prover tell own).clause op transcript) ()) := by
  obtain ⟨last, at_r⟩ := replays
  cases op with
  | get kind giver at_ τ =>
      refine .call _ fun x _ => ?_
      show Process.Within _ _ _
        (if giver = L.prover ∧ d.flags at_.slot kind τ = true then
          (d.telling M L).absorbed id s at_ τ x x
        else .done (x, s))
        ((d.served M L service own).run
          (if giver = L.prover ∧ d.flags at_.slot kind τ = true then
            (d.asking M L service).absorbed id transcript at_ τ x x
          else .done (x, transcript)) ())
      by_cases flagged : giver = L.prover ∧ d.flags at_.slot kind τ = true
      · rw [ite_eq_left flagged, ite_eq_left flagged]
        unfold Telling.absorbed
        cases wrote : d.unitsUnder M L (Lines.refusesAt at_) (msgLabel at_.slot.site)
            (msgLabel_bytes at_.slot.site) x with
        | error why =>
            have left : (d.telling M L).absorb s at_ τ x = .error why := by
              show (d.unitsUnder M L (Lines.refusesAt at_) (msgLabel at_.slot.site)
                (msgLabel_bytes at_.slot.site) x >>= fun units => d.takeUnits M L s units) = _
              rw [wrote]
              rfl
            have right : (d.asking M L service).absorb transcript at_ τ x = .error why := by
              show (d.unitsUnder M L (Lines.refusesAt at_) (msgLabel at_.slot.site)
                (msgLabel_bytes at_.slot.site) x >>= fun units =>
                  Except.ok (transcript ++ [(units, ([], ()))])) = _
              rw [wrote]
              rfl
            rw [left, right]
            exact .halt why
        | ok units =>
            have right : (d.asking M L service).absorb transcript at_ τ x =
                .ok (transcript ++ [(units, ([], ()))]) := by
              show (d.unitsUnder M L (Lines.refusesAt at_) (msgLabel at_.slot.site)
                (msgLabel_bytes at_.slot.site) x >>= fun units =>
                  Except.ok (transcript ++ [(units, ([], ()))])) = _
              rw [wrote]
              rfl
            have left : (d.telling M L).absorb s at_ τ x = d.takeUnits M L s units := by
              show (d.unitsUnder M L (Lines.refusesAt at_) (msgLabel at_.slot.site)
                (msgLabel_bytes at_.slot.site) x >>= fun units => d.takeUnits M L s units) = _
              rw [wrote]
              rfl
            rw [left, right]
            cases took : d.takeUnits M L s units with
            | error why => exact .stops (.inl ⟨s, units, took⟩) _
            | ok next => exact .done ⟨rfl, [], Derived.replayed_take at_r took⟩
      · rw [ite_eq_right flagged, ite_eq_right flagged]
        exact .done ⟨rfl, last, at_r⟩
  | own kind hearers at_ ins payload τ =>
      cases kind with
      | request asked =>
          have unadded : drawOf own at_ = none :=
            drawOf_unadded own (Occurrence.addedByLine_ofProgram program)
          have under : (d.served M L service own).run
              (((d.asking M L service).onVerifier L.prover tell own).clause
                (.own (.request asked) hearers at_ ins payload τ) transcript) () =
              ((d.served M L service own).clause
                (ROp.own (.request asked) hearers at_ ins payload τ) ()).bind fun out =>
                .done ((out.1, transcript), out.2) := rfl
          rw [under, Derived.served_unadded d service own unadded]
          exact .call _ fun v _ => .done ⟨rfl, last, at_r⟩
      | coin law =>
          by_cases hears : L.prover ∈ hearers
          · show Process.Within _ _ _
              (if L.prover ∈ hearers then
                (d.telling M L).coinOnVerifier tell own s law hearers at_ τ
              else .call (.own (.coin law) hearers at_ ins payload τ) fun v => .done (v, s))
              ((d.served M L service own).run
                (if L.prover ∈ hearers then
                  (d.asking M L service).coinOnVerifier tell own transcript law hearers at_ τ
                else .call (.own (.coin law) hearers at_ ins payload τ) fun v =>
                  .done (v, transcript)) ())
            rw [ite_eq_left hears, ite_eq_left hears]
            unfold Telling.coinOnVerifier
            cases planned : d.plan L at_.slot law τ with
            | none =>
                rw [Derived.telling_begin_none planned, Derived.asking_begin_none planned]
                exact .halt _
            | some draw =>
                cases labelled : d.labelUnits M L (Lines.refusesAt at_) (drawLabel at_.slot.site)
                    (drawLabel_bytes at_.slot.site) with
                | error why =>
                    rw [Derived.telling_begin_unlabelled planned labelled,
                      Derived.asking_begin_unlabelled planned labelled]
                    exact .halt why
                | ok label =>
                    rw [Derived.telling_begin planned labelled,
                      Derived.asking_begin planned labelled]
                    cases took : d.takeUnits M L s label with
                    | error why => exact .stops (.inl ⟨s, label, took⟩) _
                    | ok next =>
                        show Process.Within _ _ _
                          ((draw.run M (L.fnTable M)
                            ((d.telling M L).source.onVerifier own hearers at_) id
                            (Telling.exhaustedAt own at_) (next, 0)).bind _)
                          ((d.served M L service own).run
                            ((draw.run M (L.fnTable M)
                              ((d.asking M L service).source.onVerifier own hearers at_) id
                              (Telling.exhaustedAt own at_)
                              (transcript ++ [(label, ([], ()))], 0)).bind _) ())
                        rw [Channel.run_bind]
                        refine Process.Within.bind
                          (Draw.run_within
                            (R := fun (sL : M.Val d.stateTy × Nat)
                                (sR : List (List (M.Val d.unitTy) × (List Nat × Unit)) × Nat)
                                (_ : Unit) =>
                              sL.2 = sR.2 ∧ d.Replays M L sL.1 sR.1 ∧ sR.1 ≠ [])
                            (fun sL sR z count kept => ?_) draw (next, 0)
                            (transcript ++ [(label, ([], ()))], 0) ()
                            ⟨rfl, ⟨[], Derived.replayed_take at_r took⟩, by simp⟩)
                          fun out out' kept => ?_
                        · obtain ⟨numbered, ⟨last', at'⟩, some_⟩ := kept
                          cases z
                          have drawn := Derived.replayed_drawn some_ at' count
                          show Process.Within _ _ _ _
                            (((d.served M L service own).clause
                              (ROp.own (.request service) hearers (Telling.drawAt own at_ sR.2)
                                [bytesTy, transcriptTy d.unitTy]
                                (.cons (labelValue M d.session d.sessionBytes)
                                  (.cons (Transcript.drawn sR.1 count) .nil))
                                (.seq d.unitTy (some count))) ()).bind fun out =>
                              .done ((out.1, (Transcript.drawn sR.1 count, sR.2 + 1)), out.2))
                          rw [Derived.served_draw d service own hearers
                            (drawOf_drawAt own at_ sR.2)]
                          cases squeezed : d.squeezeAt M L sL.1 count with
                          | error why =>
                              rw [squeezed] at drawn
                              rw [Derived.telling_source_error own hearers at_ squeezed, drawn]
                              exact .halt why
                          | ok out =>
                              rw [squeezed] at drawn
                              rw [Derived.telling_source_ok own hearers at_ squeezed, drawn]
                              exact .done ⟨rfl, by rw [numbered], ⟨out.1, drawn⟩,
                                Transcript.drawn_ne_nil _ _⟩
                        · obtain ⟨⟨value', after'⟩, z'⟩ := out'
                          obtain ⟨value, after⟩ := out
                          obtain ⟨same, kept⟩ := kept
                          cases same
                          exact .call _ fun u _ => .done ⟨rfl, kept.2.1⟩
          · show Process.Within _ _ _
              (if L.prover ∈ hearers then
                (d.telling M L).coinOnVerifier tell own s law hearers at_ τ
              else .call (.own (.coin law) hearers at_ ins payload τ) fun v => .done (v, s))
              ((d.served M L service own).run
                (if L.prover ∈ hearers then
                  (d.asking M L service).coinOnVerifier tell own transcript law hearers at_ τ
                else .call (.own (.coin law) hearers at_ ins payload τ) fun v =>
                  .done (v, transcript)) ())
            rw [ite_eq_right hears, ite_eq_right hears]
            exact .call _ fun v _ => .done ⟨rfl, last, at_r⟩
  | give kind getters at_ τ x => exact .call _ fun u _ => .done ⟨rfl, last, at_r⟩
  | hear kind owner at_ τ => exact .call _ fun v _ => .done ⟨rfl, last, at_r⟩
  | «begin» at_ => exact .call _ fun n _ => .done ⟨rfl, last, at_r⟩
  | settle at_ => exact .call _ fun u _ => .done ⟨rfl, last, at_r⟩

/-- **A process under the verifier's line**: the derived world's is within the asked world's
under the service that replays, from states of which the one is the replay of the other. For
a process that asks at occurrences of a program. -/
theorem Derived.served_run (d : L.DerivedPart) (service tell own : Key) {A : Type} :
    ∀ (p : Program M A), p.AtProgram → ∀ (s : M.Val d.stateTy)
      (transcript : List (List (M.Val d.unitTy) × (List Nat × Unit))),
      d.Replays M L s transcript →
      Process.Within (fun _ _ => True) (d.StopsFirst M L)
        (fun out out' => out.1 = out'.1.1 ∧ d.Replays M L out.2 out'.1.2)
        (((d.telling M L).onVerifier L.prover tell own).run p s)
        ((d.served M L service own).run
          (((d.asking M L service).onVerifier L.prover tell own).run p transcript) ())
  | .done _, _, _, _, replays => .done ⟨rfl, replays⟩
  | .halt why, _, _, _, _ => .halt why
  | .call op k, program, s, transcript, replays => by
      show Process.Within _ _ _
        ((((d.telling M L).onVerifier L.prover tell own).clause op s).bind _)
        ((d.served M L service own).run
          ((((d.asking M L service).onVerifier L.prover tell own).clause op transcript).bind _)
          ())
      rw [Channel.run_bind]
      refine Process.Within.bind
        (Derived.served_clause d service tell own op program.1 s transcript replays)
        fun out out' kept => ?_
      obtain ⟨⟨reply', after'⟩, z'⟩ := out'
      obtain ⟨reply, after⟩ := out
      obtain ⟨same, kept⟩ := kept
      cases same
      cases z'
      exact Derived.served_run d service tell own (k reply') (program.2 reply' trivial) after
        after' kept

/-- The verifier's line of a derived scheme, in the world that derives its coins: its telling
line, from the suite's state after the statement. -/
theorem verifierLines_derived {d : L.DerivedPart} (some_ : L.derived = some d)
    (ins : HList (RV M L.verifier) L.entry.ins) :
    L.verifierLines M .derived ins =
      [(d.telling M L).verifierLine L.prover Lines.tellsVerifier Lines.tells
        (d.first M L (statementValues M L.verifier L.prover L.verifier ins))] := by
  unfold verifierLines
  rw [some_]

/-- **The verifier of a derived scheme, where its coins are derived, is within the verifier
where they are asked, under the service that replays the suite.** On every path of replies,
until it stops, the deployed verifier asks the effects that the asked verifier under the
service asks, in the same order, and where it returns the other returns the same. Where it
stops with a stop that the suite's `start` or an `absorb` gives (`Lines.Derived.StopsFirst`,
a condition on the stop and not on the place), nothing is said of the asked verifier, which
may go on, return, or stop with another stop; where it stops with any other stop, the other
stops there with that stop. No hypothesis beyond that the scheme is derived, and none on the
suite. -/
theorem Derived.verifier_derived_within {d : L.DerivedPart} (some_ : L.derived = some d)
    (service : Key) (ins : HList (RV M L.verifier) L.entry.ins) :
    Process.Within (fun _ _ => True) (d.StopsFirst M L) (fun a b => a = b)
      (underRoles (L.verifierLines M .derived ins)
        (roleMeaning M L.admitted.program L.callee L.verifier [] ins))
      (((d.served M L service Lines.tells).run
        (underRoles (L.verifierLines M (.asked service) ins)
          (roleMeaning M L.admitted.program L.callee L.verifier [] ins)) ()).map (·.1)) := by
  rw [L.verifierLines_derived some_, L.verifierLines_asked some_]
  show Process.Within _ _ _ (RoleLine.under _ _)
    (((d.served M L service Lines.tells).run (RoleLine.under _ _) ()).map _)
  unfold RoleLine.under Telling.verifierLine
  dsimp only
  have program := roleMeaning_atProgram (M := M) L.admitted.program L.callee L.verifier []
    (fun _ inside => nomatch inside) ins
  cases written : d.statementUnits M L
      (statementValues M L.verifier L.prover L.verifier ins) with
  | error why =>
      have firstD : d.first M L (statementValues M L.verifier L.prover L.verifier ins) =
          .error why := by
        unfold Derived.first
        rw [written]
      have firstA : d.firstAsked M L (statementValues M L.verifier L.prover L.verifier ins) =
          .error why := by
        unfold Derived.firstAsked
        rw [written]
      rw [firstD, firstA]
      exact .halt why
  | ok inputs =>
      have firstA : d.firstAsked M L (statementValues M L.verifier L.prover L.verifier ins) =
          .ok (inputs.map fun units => (units, ([], ()))) := by
        unfold Derived.firstAsked
        rw [written]
      rw [firstA]
      cases started : Local.result (d.start.eval M (L.fnTable M)
          (.cons (labelValue M d.session d.sessionBytes) .nil)) with
      | error why =>
          have firstD : d.first M L (statementValues M L.verifier L.prover L.verifier ins) =
              .error why := by
            unfold Derived.first
            rw [written]
            dsimp only
            rw [started]
          rw [firstD]
          exact .stops (.inr started) _
      | ok out =>
          cases out with
          | cons s₀ rest =>
              cases rest
              have firstD : d.first M L (statementValues M L.verifier L.prover L.verifier ins) =
                  takeEach (d.takeUnits M L) s₀ inputs := by
                unfold Derived.first
                rw [written]
                dsimp only
                rw [started]
                rfl
              rw [firstD]
              cases each : takeEach (d.takeUnits M L) s₀ inputs with
              | error why => exact .stops (.inl (takeEach_error inputs s₀ each)) _
              | ok s₁ =>
                  obtain ⟨last', replayed_⟩ :=
                    Derived.replayedFrom_statement d inputs s₀ s₁ [] each
                  have replays : d.Replays M L s₁ (inputs.map fun units => (units, ([], ()))) :=
                    ⟨last', by unfold Derived.replayed; rw [started]; exact replayed_⟩
                  dsimp only
                  rw [Channel.run_map, Process.map_map]
                  exact Process.Within.map
                    (Derived.served_run d service Lines.tellsVerifier Lines.tells _ program s₁ _
                      replays)
                    _ _ fun out out' kept => kept.1

/-! ## On a run -/

/-- **What the service answered at a draw's request of the line**, on a returning path of its
clause: the last units of the replay of the bytes and the transcript that the request carries,
with nothing asked below. -/
theorem Derived.served_answers (d : L.DerivedPart) (service own : Key) {hearers : List Role}
    {at' at_ : Occurrence} {n : Nat} (draw : drawOf own at' = some (at_, n)) {count : Nat}
    {session : M.Val bytesTy} {transcript : List (List (M.Val d.unitTy) × (List Nat × Unit))}
    {lower : List (Process.Step (RSig M))} {reply : M.Val (.seq d.unitTy (some count))}
    {z : Unit}
    (path : Process.Path
      ((d.served M L service own).clause
        (.own (.request service) hearers at' [bytesTy, transcriptTy d.unitTy]
          (.cons session (.cons transcript .nil)) (.seq d.unitTy (some count))) ())
      lower (.returned (reply, z))) :
    lower = [] ∧ ∃ s, d.replayed M L session transcript = .ok (s, reply) := by
  rw [Derived.served_draw d service own hearers draw] at path
  cases replayed_ : d.replayed M L session transcript with
  | error why =>
      rw [replayed_] at path
      cases path
  | ok out =>
      rw [replayed_] at path
      cases path
      exact ⟨rfl, out.1, rfl⟩

/-- **What the service carries along a path of the verifier's asked line**: the steps below
are the steps above without the requests at a draw's occurrence, each of which the service
answered and none of which is asked below. For a process that follows the automaton of
`Lines.Derived.asksOf`, which the verifier under its asked line does
(`Lines.Derived.verifier_asks`). -/
theorem Derived.served_carried {d : L.DerivedPart} (service : Key)
    (statement : List ((τ : V.Ty) × M.Val τ)) {A : Type} :
    ∀ {upper : List (Process.Step (RSig M))} {p : Program M A} {q : List (Seen M) × Bool}
      {e : PathEnd (RSig M) Stop A} {lower : List (Process.Step (RSig M))},
      Process.Follows (fun _ _ => True) (d.asksOf M L statement service Lines.tells)
        (seenAfter M L.prover Lines.tellsVerifier Lines.tells) (fun _ _ => True)
        (fun _ _ => True) q p →
      Process.Path p upper e →
      Channel.Carried (d.served M L service Lines.tells) () upper lower () →
      lower = upper.filter fun step => !drawRequest M Lines.tells step
  | [], _, _, _, _, _, _, carried => by
      cases carried
      rfl
  | _ :: rest, _, _, _, _, follows, path, carried => by
      cases path with
      | @step op k reply _ _ later =>
          cases carried with
          | @cons _ _ _ s₁ lower₁ _ below _ here more =>
              cases s₁
              have tail := Derived.served_carried service statement (follows.2 reply trivial)
                later more
              rw [tail]
              have head : lower₁ =
                  if drawRequest M Lines.tells ⟨op, reply⟩ = true then [] else [⟨op, reply⟩] := by
                cases op with
                | own kind hearers at' ins payload τ' =>
                    cases kind with
                    | coin law => exact Process.Path.of_passed here
                    | request asked =>
                        cases found : drawOf Lines.tells at' with
                        | none =>
                            rw [Derived.served_unadded d service Lines.tells found] at here
                            rw [Process.Path.of_passed here]
                            simp [drawRequest, found]
                        | some draw =>
                            obtain ⟨at_, n⟩ := draw
                            obtain ⟨sameService, replyTy, _, _, transcript, _, same⟩ :=
                              follows.1 at_ n found
                            cases same
                            subst sameService
                            obtain ⟨count, sized⟩ : ∃ count, τ' = .seq d.unitTy (some count) :=
                              ⟨_, replyTy⟩
                            subst sized
                            rw [(Derived.served_answers d asked Lines.tells found here).1]
                            simp [drawRequest, found]
                | get kind giver at_ τ => exact Process.Path.of_passed here
                | give kind getters at_ τ x => exact Process.Path.of_passed here
                | hear kind owner at_ τ => exact Process.Path.of_passed here
                | «begin» at_ => exact Process.Path.of_passed here
                | settle at_ => exact Process.Path.of_passed here
              rw [head, List.filter_cons]
              cases drawRequest M Lines.tells ⟨op, reply⟩ <;> rfl

/-- **A returning run of the deployed verifier is a returning run of the asked verifier,
answered by the service that replays**: for a path of the verifier under its own lines where
the coins are derived that returns, there is a path of the verifier under its lines where
they are asked that returns the same, along which the service carried the steps of the first
(`Channel.Carried`): each step is asked below as it is, or is a draw's request that the
service answered. -/
theorem Derived.deployed_returns {d : L.DerivedPart} (some_ : L.derived = some d)
    (service : Key) {ins : HList (RV M L.verifier) L.entry.ins}
    {steps : List (Process.Step (RSig M))} {out : HList (RV M L.verifier) L.entry.outs}
    (path : Process.Path
      (underRoles (L.verifierLines M .derived ins)
        (roleMeaning M L.admitted.program L.callee L.verifier [] ins))
      steps (.returned out)) :
    ∃ upper, Process.Path
        (underRoles (L.verifierLines M (.asked service) ins)
          (roleMeaning M L.admitted.program L.callee L.verifier [] ins))
        upper (.returned out) ∧
      Channel.Carried (d.served M L service Lines.tells) () upper steps () := by
  obtain ⟨b, path', same⟩ :=
    (Derived.verifier_derived_within some_ service ins).returned path (fun _ _ => trivial)
  cases same
  obtain ⟨⟨a, z⟩, path'', same⟩ := Process.Path.returned_of_map path'
  cases same
  cases z
  exact (Channel.run_returned _ _).mp path''

/-- **A returning run of the deployed verifier is a run of the asked verifier in which each
draw is answered by the suite's replay of the session's bytes and of the transcript of the
statement and of everything that the verifier has got.** On a returning path of the verifier
of a derived scheme under its own lines where the coins are derived, there is a returning
path of its lines where they are asked, with the same result, such that: the deployed path's
steps are that path's steps without its requests at a draw's occurrence (`Lines.drawRequest`);
no two of those requests carry the same operands (`Lines.Derived.verifier_questions_nodup`);
and at each such request the reply is the units of the last draw of `Lines.Derived.replayed`
at the session's bytes and a transcript, which is `Lines.Derived.transcriptOf` of the
verifier's statement and of what it has seen along the steps before, with the draw. What it
has seen is read along the asked path's steps; the messages among them are the deployed
path's, since only requests are left out.
`Lines.Derived.deployed_returns`, with `Lines.Derived.verifier_asks` at the steps before the
request. No hypothesis beyond that the scheme is derived. -/
theorem Derived.deployed_draws {d : L.DerivedPart} (some_ : L.derived = some d) (service : Key)
    {ins : HList (RV M L.verifier) L.entry.ins} {steps : List (Process.Step (RSig M))}
    {out : HList (RV M L.verifier) L.entry.outs}
    (path : Process.Path
      (underRoles (L.verifierLines M .derived ins)
        (roleMeaning M L.admitted.program L.callee L.verifier [] ins))
      steps (.returned out)) :
    ∃ upper, Process.Path
        (underRoles (L.verifierLines M (.asked service) ins)
          (roleMeaning M L.admitted.program L.callee L.verifier [] ins))
        upper (.returned out) ∧
      steps = upper.filter (fun step => !drawRequest M Lines.tells step) ∧
      ((upper.filter (drawRequest M Lines.tells)).map (requestOperands M)).Nodup ∧
      ∀ (pre post : List (Process.Step (RSig M))) (asked : Key) (hearers : List Role)
        (at' : Occurrence) (operands : List V.Ty) (payload : HList M.Val operands) (τ' : V.Ty)
        (reply : M.Val τ') (at_ : Occurrence) (n : Nat),
        upper = pre ++ ⟨.own (.request asked) hearers at' operands payload τ', reply⟩ :: post →
        drawOf Lines.tells at' = some (at_, n) →
        ∃ (transcript : M.Val (transcriptTy d.unitTy)) (s : M.Val d.stateTy)
          (units : List (M.Val d.unitTy)),
          d.transcriptOf M L (statementValues M L.verifier L.prover L.verifier ins)
            (Seen.afterDraw M (seenAlong M L pre) at_ n (countOf τ')).1 = some transcript ∧
          d.replayed M L (labelValue M d.session d.sessionBytes) transcript = .ok (s, units) ∧
          (⟨τ', reply⟩ : (τ : V.Ty) × M.Val τ) =
            ⟨.seq d.unitTy (some (countOf τ')), units⟩ := by
  obtain ⟨upper, path', carried⟩ := Derived.deployed_returns some_ service path
  refine ⟨upper, path',
    Derived.served_carried service _ (Derived.verifier_asks some_ service ins) path' carried,
    Derived.verifier_questions_nodup some_ service path', ?_⟩
  intro pre post asked hearers at' operands payload τ' reply at_ n split draw
  subst split
  have asks := Process.Follows.at_path _ (Derived.verifier_asks some_ service ins)
    (Process.Path.arrives path') (fun _ _ => trivial)
  obtain ⟨sameService, replyTy, _, _, transcript, made, same⟩ := asks at_ n draw
  obtain ⟨s₁, s₂, lower₁, answered⟩ := Channel.Carried.at carried
  cases same
  subst sameService
  obtain ⟨count, sized⟩ : ∃ count, τ' = .seq d.unitTy (some count) := ⟨_, replyTy⟩
  subst sized
  cases s₁
  obtain ⟨_, s, replayed_⟩ := Derived.served_answers d asked Lines.tells draw answered
  exact ⟨transcript, s, reply, made, replayed_, rfl⟩

end

end Lines

end Zkc.Core
