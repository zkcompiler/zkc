module

public import Zkc.Core.Process.Channel
public import Zkc.Core.Projection.Theorem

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
(`Marked.plain_each`).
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

/-- The pair of channels that ask everything below meets the law, for every role, with one
state for both. -/
theorem Projects.pass {σ : Type} (me : Role) :
    Projects M me (fun s : σ => s) (Channel.pass (MarkedSig M) (List Role × Stop) σ)
      (Channel.pass (RSig M) Stop σ) where
  gave := fun _ _ notGetter => .gave notGetter (.done rfl)
  got := fun _ _ giverNe mem => .got giverNe mem (.done ⟨rfl, rfl⟩)
  passed := fun _ _ giverNe notMem => .passed giverNe notMem (.done rfl)
  owned := fun _ => .owned fun _ => .done ⟨rfl, rfl⟩
  heard := fun _ ownerNe mem => .heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩
  unheard := fun _ ownerNe notMem => .unheard ownerNe notMem fun _ => .done rfl
  begun := fun _ _ => .begun fun _ => .done ⟨rfl, rfl⟩
  begunElsewhere := fun _ _ ne => .begunElsewhere ne fun _ => .done rfl
  settled := fun _ _ => .settled (.done rfl)
  settledElsewhere := fun _ _ ne => .settledElsewhere ne (.done rfl)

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

end

end Zkc.Core
