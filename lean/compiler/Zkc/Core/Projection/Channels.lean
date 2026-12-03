module

public import Zkc.Core.Process.Channel
public import Zkc.Core.Projection.Marked

@[expose] public section

/-!
A pair of channels, on the protocol and on a role, and its law at one effect.

A line of a deployment answers the effects of the protocol by one channel and the effects of
each role by another. `Projects me view G R` is the law of such a pair for the role `me`, at one
effect: wherever the relation with marks relates an effect of the protocol to an effect of the
role, or to none, the two clauses are related by it, with the same reply and with the role's
state the role's view of the protocol's. The cases are the constructors of `MProj`; the owner's
clause at the beginning of an attempt is related to the protocol's at every number, so the
owner's channel does with a mark what the protocol's does: where the protocol's sends it
below, as a channel of events alone does, so does the owner's; where the protocol's answers
it, as a numbering does, so does the owner's.

`MProj.under` lifts the law to every process, by one induction: a role under its channel is a
projection, with marks, of the protocol under the protocol's. Pairs compose (`Projects.over`),
so a deployment's lines are checked one at a time. A channel of the protocol's events alone
(`Channel.marked`) meets the law by its six cases on events (`Projects.ofEvents`); resolved as
the protocol as written does, a process under it is the resolved process under the channel
(`Marked.plain_run`), which gives the statement on `Proj` (`MProj.underEvents`). What is given
at each event of a process with marks is given at each event of it resolved as written
(`Marked.plain_each`). An automaton over the protocol's events reads a process with marks by
its events alone (`MarkedOp.allowedBy`, `MarkedOp.nextBy`): a process that follows it so
follows it resolved as written (`Marked.plain_follows`), follows another automaton that agrees
with it at one event (`Marked.follows_of_events`), and follows one under a channel of events
where the channel's clause keeps it at one event (`Channel.marked_follows`).

The law is a law for one role, and asks nothing of a role that a stop does not name. So a line
of the protocol that stops naming no role meets it for every role. `Channel.Blames roles G`:
every stop of the line's clauses names a role of `roles`, a list that its user gives. It is
kept under a run and under composition. A statement about a deployment is to ask it of each
line of the protocol, with the protocol's roles; none asks it yet.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

/-- **The law of a pair of channels at one effect**, for the role `me` that holds the view
`view` of the protocol's state. -/
structure Projects {σ ρ : Type} (me : Role) (view : σ → ρ)
    (G : Channel (MarkedSig M) (MarkedSig M) (List Role × Stop) σ)
    (R : Channel (RSig M) (RSig M) Stop ρ) : Prop where
  gave : ∀ {kind getters at_ τ} (x : M.Val τ) (s : σ), me ∉ getters →
    MProj M me (fun a b => view a.2 = b.2)
      (G.clause (.event (.flow kind me getters at_ τ x)) s)
      (R.clause (.give kind getters at_ τ x) (view s))
  got : ∀ {kind giver getters at_ τ} (x : M.Val τ) (s : σ), giver ≠ me → me ∈ getters →
    MProj M me (fun a b => b.1 = x ∧ view a.2 = b.2)
      (G.clause (.event (.flow kind giver getters at_ τ x)) s)
      (R.clause (.get kind giver at_ τ) (view s))
  passed : ∀ {kind giver getters at_ τ} (x : M.Val τ) (s : σ), giver ≠ me → me ∉ getters →
    MProj M me (fun a b => view a.2 = b)
      (G.clause (.event (.flow kind giver getters at_ τ x)) s) (.done (view s))
  owned : ∀ {kind hearers at_ ins payload τ} (s : σ),
    MProj M me (fun a b => (show M.Val τ from a.1) = b.1 ∧ view a.2 = b.2)
      (G.clause (.event (.given kind me hearers at_ ins payload τ)) s)
      (R.clause (.own kind hearers at_ ins payload τ) (view s))
  heard : ∀ {kind owner hearers at_ ins payload τ} (s : σ), owner ≠ me → me ∈ hearers →
    MProj M me (fun a b => (show M.Val τ from a.1) = b.1 ∧ view a.2 = b.2)
      (G.clause (.event (.given kind owner hearers at_ ins payload τ)) s)
      (R.clause (.hear kind owner at_ τ) (view s))
  unheard : ∀ {kind owner hearers at_ ins payload τ} (s : σ), owner ≠ me → me ∉ hearers →
    MProj M me (fun a b => view a.2 = b)
      (G.clause (.event (.given kind owner hearers at_ ins payload τ)) s) (.done (view s))
  begun : ∀ at_ (s : σ),
    MProj M me (fun a b => (show Nat from a.1) = b.1 ∧ view a.2 = b.2)
      (G.clause (.begin me at_) s) (R.clause (.begin at_) (view s))
  begunElsewhere : ∀ {owner} at_ (s : σ), owner ≠ me →
    MProj M me (fun a b => view a.2 = b) (G.clause (.begin owner at_) s) (.done (view s))
  settled : ∀ at_ (s : σ),
    MProj M me (fun a b => view a.2 = b.2)
      (G.clause (.settle me at_) s) (R.clause (.settle at_) (view s))
  settledElsewhere : ∀ {owner} at_ (s : σ), owner ≠ me →
    MProj M me (fun a b => view a.2 = b) (G.clause (.settle owner at_) s) (.done (view s))

variable {M}

/-- **From one effect to every process, once**: where a pair of channels meets the law, a role
under its channel is a projection, with marks, of the protocol under the protocol's, from a
state and the role's view of it. -/
theorem MProj.under {σ ρ : Type} {me : Role} {view : σ → ρ}
    {G : Channel (MarkedSig M) (MarkedSig M) (List Role × Stop) σ}
    {R : Channel (RSig M) (RSig M) Stop ρ} (law : Projects M me view G R)
    {A B : Type} {post : A → B → Prop} {p : Marked M A} {q : Program M B}
    (h : MProj M me post p q) (s : σ) :
    MProj M me (fun a b => post a.1 b.1 ∧ view a.2 = b.2) (G.run p s) (R.run q (view s)) := by
  induction h generalizing s with
  | done hp => exact .done ⟨hp, rfl⟩
  | stopsHere mem => exact .stopsHere mem
  | stopsElsewhere out => exact .stopsElsewhere out
  | gave notGetter _ ih =>
      exact MProj.bind M (law.gave _ s notGetter) fun a b same => same ▸ ih _
  | got giverNe mem _ ih =>
      exact MProj.bind M (law.got _ s giverNe mem) fun a b same => by
        obtain ⟨rfl, state⟩ := same; exact state ▸ ih _
  | passed giverNe notMem _ ih =>
      exact MProj.bind M (g := fun s' => R.run _ s') (law.passed _ s giverNe notMem)
        fun a b same => same ▸ ih _
  | owned _ ih =>
      exact MProj.bind M (law.owned s) fun a b same => by
        obtain ⟨value, state⟩ := same; exact value ▸ state ▸ ih _ _
  | heard ownerNe mem _ ih =>
      exact MProj.bind M (law.heard s ownerNe mem) fun a b same => by
        obtain ⟨value, state⟩ := same; exact value ▸ state ▸ ih _ _
  | unheard ownerNe notMem _ ih =>
      exact MProj.bind M (g := fun s' => R.run _ s') (law.unheard s ownerNe notMem)
        fun a b same => same ▸ ih _ _
  | begun _ ih =>
      exact MProj.bind M (law.begun _ s) fun a b same => by
        obtain ⟨number, state⟩ := same; exact number ▸ state ▸ ih _ _
  | begunElsewhere ne _ ih =>
      exact MProj.bind M (g := fun s' => R.run _ s') (law.begunElsewhere _ s ne)
        fun a b same => same ▸ ih _ _
  | settled _ ih =>
      exact MProj.bind M (law.settled _ s) fun a b same => same ▸ ih _
  | settledElsewhere ne _ ih =>
      exact MProj.bind M (g := fun s' => R.run _ s') (law.settledElsewhere _ s ne)
        fun a b same => same ▸ ih _

/-- **The law of two pairs composed**, from the law of each: the upper pair's clauses are
related by the relation with marks, so by the lifting they are related under the lower pair. -/
theorem Projects.over {σ ρ σ' ρ' : Type} {me : Role} {view : σ → ρ} {view' : σ' → ρ'}
    {G : Channel (MarkedSig M) (MarkedSig M) (List Role × Stop) σ}
    {R : Channel (RSig M) (RSig M) Stop ρ}
    {G' : Channel (MarkedSig M) (MarkedSig M) (List Role × Stop) σ'}
    {R' : Channel (RSig M) (RSig M) Stop ρ'}
    (upper : Projects M me view G R) (lower : Projects M me view' G' R') :
    Projects M me (fun s : σ × σ' => (view s.1, view' s.2)) (G.over G') (R.over R') where
  gave := fun x s notGetter =>
    MProj.map M (MProj.under lower (upper.gave x s.1 notGetter) s.2) fun _ _ same =>
      Prod.ext same.1 same.2
  got := fun x s giverNe mem =>
    MProj.map M (MProj.under lower (upper.got x s.1 giverNe mem) s.2) fun _ _ same =>
      ⟨same.1.1, Prod.ext same.1.2 same.2⟩
  passed := fun x s giverNe notMem =>
    MProj.map_left M (MProj.under lower (upper.passed x s.1 giverNe notMem) s.2) fun _ _ same =>
      Prod.ext same.1 same.2
  owned := fun s =>
    MProj.map M (MProj.under lower (upper.owned s.1) s.2) fun _ _ same =>
      ⟨same.1.1, Prod.ext same.1.2 same.2⟩
  heard := fun s ownerNe mem =>
    MProj.map M (MProj.under lower (upper.heard s.1 ownerNe mem) s.2) fun _ _ same =>
      ⟨same.1.1, Prod.ext same.1.2 same.2⟩
  unheard := fun s ownerNe notMem =>
    MProj.map_left M (MProj.under lower (upper.unheard s.1 ownerNe notMem) s.2) fun _ _ same =>
      Prod.ext same.1 same.2
  begun := fun at_ s =>
    MProj.map M (MProj.under lower (upper.begun at_ s.1) s.2) fun _ _ same =>
      ⟨same.1.1, Prod.ext same.1.2 same.2⟩
  begunElsewhere := fun at_ s ne =>
    MProj.map_left M (MProj.under lower (upper.begunElsewhere at_ s.1 ne) s.2) fun _ _ same =>
      Prod.ext same.1 same.2
  settled := fun at_ s =>
    MProj.map M (MProj.under lower (upper.settled at_ s.1) s.2) fun _ _ same =>
      Prod.ext same.1 same.2
  settledElsewhere := fun at_ s ne =>
    MProj.map_left M (MProj.under lower (upper.settledElsewhere at_ s.1 ne) s.2) fun _ _ same =>
      Prod.ext same.1 same.2

/-! ## A channel of the protocol's events alone -/

/-- A channel of the protocol's events as a channel of the process with marks: an event is
answered by the channel's clause, and a mark goes below as it is. -/
def Channel.marked {σ : Type} (G : Channel (GSig M) (GSig M) (List Role × Stop) σ) :
    Channel (MarkedSig M) (MarkedSig M) (List Role × Stop) σ where
  clause
    | .event op, s => Marked.ofProtocol M (G.clause op s)
    | .begin o at_, s => .call (.begin o at_) fun n => .done (n, s)
    | .settle o at_, s => .call (.settle o at_) fun u => .done (u, s)

/-- **Resolved as written, a process with marks under a channel of events is the resolved
process under the channel.** -/
theorem Marked.plain_run {σ A : Type} (G : Channel (GSig M) (GSig M) (List Role × Stop) σ) :
    ∀ (p : Marked M A) (s : σ),
      Marked.plain M (G.marked.run p s) = G.run (Marked.plain M p) s
  | .done _, _ => rfl
  | .halt _, _ => rfl
  | .call (.event op) k, s => by
      simp only [Channel.run, Channel.marked, Marked.plain, Marked.plain_bind,
        Marked.plain_ofProtocol]
      exact congrArg _ (funext fun out => Marked.plain_run G (k out.1) out.2)
  | .call (.begin _ _) k, s => by
      simp only [Channel.run, Channel.marked, Marked.plain, Process.bind]
      exact Marked.plain_run G (k 0) s
  | .call (.settle _ _) k, s => by
      simp only [Channel.run, Channel.marked, Marked.plain, Process.bind]
      exact Marked.plain_run G (k ()) s

/-- A role's channel asks the two marks of an attempt below as they are. -/
structure Channel.PassesMarks {ρ : Type} (R : Channel (RSig M) (RSig M) Stop ρ) : Prop where
  begins : ∀ at_ s, R.clause (.begin at_) s = .call (.begin at_) fun n => .done (n, s)
  settles : ∀ at_ s, R.clause (.settle at_) s = .call (.settle at_) fun u => .done (u, s)

/-- **The law of a channel of events alone**, from its six cases on the events, with a role's
channel that asks the marks below. The four cases of the marks are filled here, once. -/
theorem Projects.ofEvents {σ ρ : Type} {me : Role} {view : σ → ρ}
    {G : Channel (GSig M) (GSig M) (List Role × Stop) σ}
    {R : Channel (RSig M) (RSig M) Stop ρ} (marks : R.PassesMarks)
    (gave : ∀ {kind getters at_ τ} (x : M.Val τ) (s : σ), me ∉ getters →
      MProj M me (fun a b => view a.2 = b.2)
        (Marked.ofProtocol M (G.clause (.flow kind me getters at_ τ x) s))
        (R.clause (.give kind getters at_ τ x) (view s)))
    (got : ∀ {kind giver getters at_ τ} (x : M.Val τ) (s : σ), giver ≠ me → me ∈ getters →
      MProj M me (fun a b => b.1 = x ∧ view a.2 = b.2)
        (Marked.ofProtocol M (G.clause (.flow kind giver getters at_ τ x) s))
        (R.clause (.get kind giver at_ τ) (view s)))
    (passed : ∀ {kind giver getters at_ τ} (x : M.Val τ) (s : σ), giver ≠ me → me ∉ getters →
      MProj M me (fun a b => view a.2 = b)
        (Marked.ofProtocol M (G.clause (.flow kind giver getters at_ τ x) s)) (.done (view s)))
    (owned : ∀ {kind hearers at_ ins payload τ} (s : σ),
      MProj M me (fun a b => (show M.Val τ from a.1) = b.1 ∧ view a.2 = b.2)
        (Marked.ofProtocol M (G.clause (.given kind me hearers at_ ins payload τ) s))
        (R.clause (.own kind hearers at_ ins payload τ) (view s)))
    (heard : ∀ {kind owner hearers at_ ins payload τ} (s : σ), owner ≠ me → me ∈ hearers →
      MProj M me (fun a b => (show M.Val τ from a.1) = b.1 ∧ view a.2 = b.2)
        (Marked.ofProtocol M (G.clause (.given kind owner hearers at_ ins payload τ) s))
        (R.clause (.hear kind owner at_ τ) (view s)))
    (unheard : ∀ {kind owner hearers at_ ins payload τ} (s : σ), owner ≠ me → me ∉ hearers →
      MProj M me (fun a b => view a.2 = b)
        (Marked.ofProtocol M (G.clause (.given kind owner hearers at_ ins payload τ) s))
        (.done (view s))) :
    Projects M me view G.marked R where
  gave := gave
  got := got
  passed := passed
  owned := owned
  heard := heard
  unheard := unheard
  begun := fun at_ s => by
    rw [marks.begins]; exact .begun fun _ => .done ⟨rfl, rfl⟩
  begunElsewhere := fun _ _ ne => .begunElsewhere ne fun _ => .done rfl
  settled := fun at_ s => by
    rw [marks.settles]; exact .settled (.done rfl)
  settledElsewhere := fun _ _ ne => .settledElsewhere ne (.done rfl)

/-- **For a protocol as written**: where a channel of events and a role's channel meet the law,
the role under its channel is a projection of the protocol, resolved as written, under the
protocol's channel. -/
theorem MProj.underEvents {σ ρ : Type} {me : Role} {view : σ → ρ}
    {G : Channel (GSig M) (GSig M) (List Role × Stop) σ}
    {R : Channel (RSig M) (RSig M) Stop ρ} (law : Projects M me view G.marked R)
    {A B : Type} {post : A → B → Prop} {p : Marked M A} {q : Program M B}
    (h : MProj M me post p q) (s : σ) :
    Proj M me (fun a b => post a.1 b.1 ∧ view a.2 = b.2)
      (G.run (Marked.plain M p) s) (R.run q (view s)) :=
  Marked.plain_run G p s ▸ MProj.plain M (MProj.under law h s)

/-! ## An automaton over events, on a process with marks -/

/-- What an automaton over the protocol's events allows of a process with marks: an event as
the automaton says, and each mark of an attempt. -/
def MarkedOp.allowedBy {Q : Type} (allowed : Q → GOp M → Prop) : Q → MarkedOp M → Prop
  | q, .event op => allowed q op
  | _, .begin _ _ => True
  | _, .settle _ _ => True

/-- How an automaton over the protocol's events moves on a process with marks: by an event as
the automaton says, and by no mark. -/
def MarkedOp.nextBy {Q : Type} (next : Q → (op : GOp M) → (GSig M).Reply op → Q) :
    Q → (op : MarkedOp M) → (MarkedSig M).Reply op → Q
  | q, .event op, reply => next q op reply
  | q, .begin _ _, _ => q
  | q, .settle _ _, _ => q

section
variable {Q A H : Type} {allowed : Q → GOp M → Prop}
  {next : Q → (op : GOp M) → (GSig M).Reply op → Q}

/-- A protocol's process that follows an automaton over events follows it as a process with
marks. -/
theorem Marked.ofProtocol_follows {onDone : Q → A → Prop} {onHalt : Q → H → Prop} :
    ∀ (p : Process (GSig M) H A) (q : Q),
      Process.Follows (fun _ _ => True) allowed next onDone onHalt q p →
      Process.Follows (fun _ _ => True) (MarkedOp.allowedBy allowed) (MarkedOp.nextBy next)
        onDone onHalt q (Marked.ofProtocol M p)
  | .done _, _, result => result
  | .halt _, _, stopped => stopped
  | .call _ k, _, follows =>
      ⟨follows.1, fun reply _ => Marked.ofProtocol_follows (k reply) _ (follows.2 reply trivial)⟩

/-- **A process with marks that follows an automaton over events follows it resolved as the
protocol as written does**: a mark moves nothing. -/
theorem Marked.plain_follows {onDone : Q → A → Prop} {onHalt : Q → List Role × Stop → Prop} :
    ∀ (p : Marked M A) (q : Q),
      Process.Follows (fun _ _ => True) (MarkedOp.allowedBy allowed) (MarkedOp.nextBy next)
        onDone onHalt q p →
      Process.Follows (fun _ _ => True) allowed next onDone onHalt q (Marked.plain M p)
  | .done _, _, result => result
  | .halt _, _, stopped => stopped
  | .call (.event _) k, _, follows =>
      ⟨follows.1, fun reply _ => Marked.plain_follows (k reply) _ (follows.2 reply trivial)⟩
  | .call (.begin _ _) k, _, follows => Marked.plain_follows (k 0) _ (follows.2 0 trivial)
  | .call (.settle _ _) k, _, follows => Marked.plain_follows (k ()) _ (follows.2 () trivial)

/-- **One automaton over events from another, at one event**, on a process with marks: the
marks are filled here, once (`Process.Follows.simulates`). -/
theorem Marked.follows_of_events {Q' : Type} {allowed' : Q' → GOp M → Prop}
    {next' : Q' → (op : GOp M) → (GSig M).Reply op → Q'} (related : Q → Q' → Prop)
    {onDone : Q → A → Prop} {onDone' : Q' → A → Prop} {onHalt : Q → List Role × Stop → Prop}
    {onHalt' : Q' → List Role × Stop → Prop}
    (atEvent : ∀ q q' op, related q q' → allowed q op →
      allowed' q' op ∧ ∀ reply, related (next q op reply) (next' q' op reply))
    (done : ∀ q q' a, related q q' → onDone q a → onDone' q' a)
    (halt : ∀ q q' why, related q q' → onHalt q why → onHalt' q' why)
    (p : Marked M A) (q : Q) (q' : Q') (holds : related q q')
    (follows : Process.Follows (fun _ _ => True) (MarkedOp.allowedBy allowed)
      (MarkedOp.nextBy next) onDone onHalt q p) :
    Process.Follows (fun _ _ => True) (MarkedOp.allowedBy allowed') (MarkedOp.nextBy next')
      onDone' onHalt' q' p :=
  Process.Follows.simulates related
    (fun q q' op kept ok =>
      match op, ok with
      | .event op, ok =>
          ⟨(atEvent q q' op kept ok).1, fun reply _ =>
            ⟨trivial, (atEvent q q' op kept ok).2 reply⟩⟩
      | .begin _ _, _ => ⟨trivial, fun _ _ => ⟨trivial, kept⟩⟩
      | .settle _ _, _ => ⟨trivial, fun _ _ => ⟨trivial, kept⟩⟩)
    done halt p q q' holds follows

/-- **A channel of events keeps an automaton over events that its clause keeps at one event**,
on a process with marks: `Process.Follows.under` for `Channel.marked`, with the two marks
filled here, once. -/
theorem Channel.marked_follows {σ Q' : Type} {allowed' : Q' → GOp M → Prop}
    {next' : Q' → (op : GOp M) → (GSig M).Reply op → Q'}
    (G : Channel (GSig M) (GSig M) (List Role × Stop) σ) (related : Q → Q' → σ → Prop)
    {onDone : Q → A → Prop} {onHalt : Q → List Role × Stop → Prop}
    {onHalt' : Q' → List Role × Stop → Prop}
    (atEvent : ∀ op s q q', allowed q op → related q q' s →
      Process.Follows (fun _ _ => True) allowed' next'
        (fun q'' out => related (next q op out.1) q'' out.2) onHalt' q' (G.clause op s))
    (halt : ∀ q q' s why, related q q' s → onHalt q why → onHalt' q' why)
    (p : Marked M A) (s : σ) (q : Q) (q' : Q') (holds : related q q' s)
    (follows : Process.Follows (fun _ _ => True) (MarkedOp.allowedBy allowed)
      (MarkedOp.nextBy next) onDone onHalt q p) :
    Process.Follows (fun _ _ => True) (MarkedOp.allowedBy allowed') (MarkedOp.nextBy next')
      (fun q'' out => ∃ q₁, related q₁ q'' out.2 ∧ onDone q₁ out.1) onHalt' q'
      (G.marked.run p s) :=
  Process.Follows.under G.marked related
    (fun op s q q' ok kept =>
      match op, ok with
      | .event op, ok =>
          Process.Follows.mono (fun _ _ ok => ok) (fun _ _ ok => ok)
            (fun _ _ again => ⟨trivial, again⟩) (fun _ _ stop => stop) _ _
            (Marked.ofProtocol_follows _ _ (atEvent op s q q' ok kept))
      | .begin _ _, _ => ⟨trivial, fun _ _ => ⟨trivial, kept⟩⟩
      | .settle _ _, _ => ⟨trivial, fun _ _ => ⟨trivial, kept⟩⟩)
    halt p s q q' holds follows

end

/-- **What is given at each event of a process with marks is given at each event of it
resolved as the protocol as written does**, where the number `0` is a permitted reply of a
beginning and a permitted reply of an event is one of the event among the marks. -/
theorem Marked.plain_each {A : Type} {permittedM : ∀ op, (MarkedSig M).Reply op → Prop}
    {permitted : ∀ op, (GSig M).Reply op → Prop} {hereM : MarkedOp M → Prop}
    {here : GOp M → Prop} {onDone : A → Prop} {onHalt : List Role × Stop → Prop}
    (event : ∀ op, hereM (.event op) → here op)
    (replies : ∀ op reply, permitted op reply → permittedM (.event op) reply)
    (begins : ∀ o at_, permittedM (.begin o at_) (0 : Nat))
    (ends : ∀ o at_, permittedM (.settle o at_) ()) :
    ∀ p : Marked M A, p.Each permittedM hereM onDone onHalt →
      (Marked.plain M p).Each permitted here onDone onHalt
  | .done _, result => result
  | .halt _, stopped => stopped
  | .call (.event op) k, each =>
      ⟨event op each.1, fun reply allowed =>
        Marked.plain_each event replies begins ends (k reply)
          (each.2 reply (replies op reply allowed))⟩
  | .call (.begin o at_) k, each =>
      Marked.plain_each event replies begins ends (k 0) (each.2 0 (begins o at_))
  | .call (.settle o at_) k, each =>
      Marked.plain_each event replies begins ends (k ()) (each.2 () (ends o at_))

/-! ## Whom a protocol's line blames -/

/-- A stop names a role of the protocol: at least one role, and only roles of `roles`. -/
def Blame (roles : List Role) (stop : List Role × Stop) : Prop :=
  stop.1 ≠ [] ∧ ∀ r ∈ stop.1, r ∈ roles

/-- **A protocol's line blames a role of the protocol**: every stop of its clauses names one.
The law of a pair of channels is a law for one role and does not ask this. A line that stops
naming no role, or a role that is not one of the protocol's, meets the law for every role,
whatever the roles' lines do: the relation asks nothing of a role that a stop does not name
(`MProj.stopsElsewhere`). So a statement about a deployment is to ask this of each line of its
protocol beside the laws, with `roles` the protocol's roles: a longer list admits a line that
names a role outside the protocol. Then a protocol whose own stops name a role of `roles` stops
only so under its lines (`Channel.Blames.run`), and a role that a stop names, related to it by
the relation with marks, stops with it (`MProj.stops_named`). -/
def Channel.Blames {σ : Type} (roles : List Role)
    (G : Channel (MarkedSig M) (MarkedSig M) (List Role × Stop) σ) : Prop :=
  ∀ op s, (G.clause op s).Each (fun _ _ => True) (fun _ => True) (fun _ => True) (Blame roles)

/-- **Under a line that blames a role, a protocol whose stops name a role stops naming one.** -/
theorem Channel.Blames.run {σ A : Type} {roles : List Role}
    {G : Channel (MarkedSig M) (MarkedSig M) (List Role × Stop) σ} (blames : G.Blames roles)
    (p : Marked M A) (s : σ)
    (own : p.Each (fun _ _ => True) (fun _ => True) (fun _ => True) (Blame roles)) :
    (G.run p s).Each (fun _ _ => True) (fun _ => True) (fun _ => True) (Blame roles) :=
  Process.Each.under G (fun op s _ => blames op s) p s own

/-- A stop that names a role of a list names one of every list that holds the list's roles. -/
theorem Blame.mono {small large : List Role} (within : ∀ r ∈ small, r ∈ large)
    {stop : List Role × Stop} (named : Blame small stop) : Blame large stop :=
  ⟨named.1, fun r mem => within r (named.2 r mem)⟩

/-- A line that blames a role of a list blames one of every list that holds the list's
roles. -/
theorem Channel.Blames.mono {σ : Type} {small large : List Role}
    {G : Channel (MarkedSig M) (MarkedSig M) (List Role × Stop) σ}
    (within : ∀ r ∈ small, r ∈ large) (blames : G.Blames small) : G.Blames large :=
  fun op s =>
    Process.Each.mono (fun _ _ allowed => allowed) (fun _ at_ => at_) (fun _ result => result)
      (fun _ named => Blame.mono within named) (blames op s)

/-- Two lines that blame a role, one above the other, blame a role. -/
theorem Channel.Blames.over {σ τ : Type} {roles : List Role}
    {upper : Channel (MarkedSig M) (MarkedSig M) (List Role × Stop) σ}
    {lower : Channel (MarkedSig M) (MarkedSig M) (List Role × Stop) τ}
    (first : upper.Blames roles) (second : lower.Blames roles) :
    (upper.over lower).Blames roles :=
  fun op s => Process.Each.map _ (second.run (upper.clause op s.1) s.2 (first op s.1))

end

end Zkc.Core
