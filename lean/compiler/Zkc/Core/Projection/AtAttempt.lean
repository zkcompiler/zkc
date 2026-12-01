module

public import Zkc.Core.Projection.Channels
public import Zkc.Core.Meaning.Program
import Zkc.Core.Projection.Theorem

@[expose] public section

/-!
The protocol and a role at numbered attempts.

A retry runs the body of an attempt again, each time at the next number, with the owner's
private coins of the body under the frame of the attempt, so that a coin asked again is asked
at another occurrence (`retryOf` in `World/Stack.lean`). The attempt at one site may begin more
than once in a run, at different occurrences: once in each iteration of a loop around it. A
numbering `ν` gives the number of the attempt that begins at each occurrence.

A numbering of the attempts of an owner at a site is a pair of channels
(`Numbering.onProtocol`, `Numbering.onRole`), from the process with marks to the process with
marks and from a role's process to a role's process. The beginning of a numbered attempt is
answered by its number, and its end by nothing; up to the end the owner's private coins are
under the frame of that number; every other effect goes below as it is, the marks of every
other attempt among them. Each clause is chosen by the effect alone, and where an owned effect
is asked is one function (`Numbering.occurrence`), by the rule that the retry inside a
handler's run places it by too (`GivenKind.occurrenceUnder`). The pair meets the law of
`Projection/Channels.lean` for the owner, and with the channel that asks everything below for
every other role, which holds nothing of the numbers (`Numbering.projects`,
`Numbering.projects_other`). So numberings of two sites
compose as any two pairs do, and a numbering composes with a deployment's lines.

`Marked.atAttempts site owner ν` and `Program.atAttempts site ν` are the protocol and a role's
process at one numbering, every other mark of the protocol resolved as the protocol as written
does. For
a typed program the owner's process is a projection of the protocol at the numbering, and every
other role's program is a projection of it as it is (`projectionAt`, `projectionAtOther`). How
the protocol at a numbering steps is one lemma for each kind of effect
(`Marked.atAttemptsFrom_begin` and the lemmas beside it). A numbering never stops, so it is a
line that blames a role (`Numbering.blames`).

Only the owner's private coins take the frame of the number, as the retry that exists marks them: a
message, a coin that another role hears and a request keep their occurrences at every number, and
every other role takes part in one attempt. Asked of a source that answers by occurrence, those
effects get the same answer in every attempt; an answer that should differ between attempts has to
come from what the attempt has done, as a transcript's derived coin does. Where a deployment's
samples go relative to the retry is not decided here. Two numberings compose in the order of their
retries: the inner attempt's above the outer's, which puts the outer attempt's frame in front. The
site and the owner are parameters: where the program has no attempt of that owner at that site, the
two statements are those for the protocol as written.

What a retry's run has to do with these processes is in `World/Retry.lean`, for an attempt that
begins once; a numbering under a role's other channels is in `World/AttemptsThrough.lean`. That the occurrences of the protocol at a numbering are distinct, and that its
events are those of the shape, is in `Projection/AtAttemptFacts.lean`.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

/-! ## A numbering as a pair of channels -/

/-- Where an effect that a role owns is asked under a numbering: a coin that nobody hears,
inside the body of the attempt `i`, under the frame of that attempt; every other one where it
was. -/
def Numbering.occurrence (site : Site) (inside : Option Nat) (kind : GivenKind V)
    (hearers : List Role) (at_ : Occurrence) : Occurrence :=
  match inside with
  | none => at_
  | some i => kind.occurrenceUnder (.attempt site.key i) hearers at_

/-- Outside a body nothing moves. -/
theorem Numbering.occurrence_none (site : Site) (kind : GivenKind V) (hearers : List Role)
    (at_ : Occurrence) : Numbering.occurrence site none kind hearers at_ = at_ := rfl

/-- What a role hears stays where it was. -/
theorem Numbering.occurrence_heard (site : Site) (inside : Option Nat) (kind : GivenKind V)
    {hearers : List Role} {r : Role} (hears : r ∈ hearers) (at_ : Occurrence) :
    Numbering.occurrence site inside kind hearers at_ = at_ := by
  cases hearers with
  | nil => cases hears
  | cons => cases inside <;> cases kind <;> rfl

/-- **A numbering on the protocol**: the attempts of `owner` at `site` at their numbers. The
state is the number of the attempt whose body is being run, and `none` outside one. Each
clause is chosen by the effect alone, so that it reduces at every state. -/
def Numbering.onProtocol (site : Site) (owner : Role) (ν : Occurrence → Nat) :
    Channel (MarkedSig M) (MarkedSig M) (List Role × Stop) (Option Nat) where
  clause
    | .begin o at_, s =>
        if s.isNone ∧ o = owner ∧ at_.site = site then .done (ν at_, some (ν at_))
        else .call (.begin o at_) fun n => .done (n, s)
    | .settle o at_, s =>
        if s.isSome ∧ o = owner ∧ at_.site = site then .done ((), none)
        else .call (.settle o at_) fun u => .done (u, s)
    | .event (.flow kind giver getters at_ τ x), s =>
        .call (.event (.flow kind giver getters at_ τ x)) fun u => .done (u, s)
    | .event (.given kind o hearers at_ ins payload τ), s =>
        .call (.event (.given kind o hearers
            (if o = owner then Numbering.occurrence site s kind hearers at_ else at_)
            ins payload τ))
          fun v => .done (v, s)

/-- **A numbering on a role**: its attempts at `site` at their numbers. -/
def Numbering.onRole (site : Site) (ν : Occurrence → Nat) :
    Channel (RSig M) (RSig M) Stop (Option Nat) where
  clause
    | .begin at_, s =>
        if s.isNone ∧ at_.site = site then .done (ν at_, some (ν at_))
        else .call (.begin at_) fun n => .done (n, s)
    | .settle at_, s =>
        if s.isSome ∧ at_.site = site then .done ((), none)
        else .call (.settle at_) fun u => .done (u, s)
    | .own kind hearers at_ ins payload τ, s =>
        .call (.own kind hearers (Numbering.occurrence site s kind hearers at_) ins payload τ)
          fun v => .done (v, s)
    | .give kind getters at_ τ x, s => .call (.give kind getters at_ τ x) fun u => .done (u, s)
    | .get kind giver at_ τ, s => .call (.get kind giver at_ τ) fun x => .done (x, s)
    | .hear kind o at_ τ, s => .call (.hear kind o at_ τ) fun x => .done (x, s)

variable {M}

/-- **A numbering meets the law for the owner**: a case check at each effect. -/
theorem Numbering.projects (site : Site) (me : Role) (ν : Occurrence → Nat) :
    Projects M me (fun inside : Option Nat => inside) (Numbering.onProtocol M site me ν)
      (Numbering.onRole M site ν) where
  gave := fun _ _ notGetter => .gave notGetter (.done rfl)
  got := fun _ _ giverNe mem => .got giverNe mem (.done ⟨rfl, rfl⟩)
  passed := fun _ _ giverNe notMem => .passed giverNe notMem (.done rfl)
  owned := fun _ => by
    show MProj M me _ (.call (.event (.given _ _ _ (if me = me then _ else _) _ _ _)) _) _
    rw [ite_eq_left rfl]; exact .owned fun _ => .done ⟨rfl, rfl⟩
  heard := fun _ ownerNe mem => by
    show MProj M me _ (.call (.event (.given _ _ _ (if _ = me then _ else _) _ _ _)) _) _
    rw [ite_eq_right ownerNe]; exact .heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩
  unheard := fun _ ownerNe notMem => .unheard ownerNe notMem fun _ => .done rfl
  begun := fun at_ s => by
    simp only [Numbering.onProtocol, Numbering.onRole, true_and]
    split
    · exact .done ⟨rfl, rfl⟩
    · exact .begun fun _ => .done ⟨rfl, rfl⟩
  begunElsewhere := fun _ _ ne => by
    simp only [Numbering.onProtocol, ne, false_and, and_false, ite_false]
    exact .begunElsewhere ne fun _ => .done rfl
  settled := fun at_ s => by
    simp only [Numbering.onProtocol, Numbering.onRole, true_and]
    split
    · exact .done rfl
    · exact .settled (.done rfl)
  settledElsewhere := fun _ _ ne => by
    simp only [Numbering.onProtocol, ne, false_and, and_false, ite_false]
    exact .settledElsewhere ne (.done rfl)

/-- **And for every other role**, with the channel that asks everything below: the role holds
nothing of the numbers. -/
theorem Numbering.projects_other (site : Site) {owner me : Role} (other : me ≠ owner)
    (ν : Occurrence → Nat) :
    Projects M me (fun _ : Option Nat => ()) (Numbering.onProtocol M site owner ν)
      (Channel.pass (RSig M) Stop Unit) where
  gave := fun _ _ notGetter => .gave notGetter (.done rfl)
  got := fun _ _ giverNe mem => .got giverNe mem (.done ⟨rfl, rfl⟩)
  passed := fun _ _ giverNe notMem => .passed giverNe notMem (.done rfl)
  owned := fun _ => by
    show MProj M me _ (.call (.event (.given _ _ _ (if me = owner then _ else _) _ _ _)) _) _
    rw [ite_eq_right other]; exact .owned fun _ => .done ⟨rfl, rfl⟩
  heard := fun _ ownerNe mem => by
    show MProj M me _ (.call (.event (.given _ _ _ (if _ = owner then _ else _) _ _ _)) _) _
    rw [Numbering.occurrence_heard site _ _ mem, ite_self]
    exact .heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩
  unheard := fun _ ownerNe notMem => .unheard ownerNe notMem fun _ => .done rfl
  begun := fun _ s => by
    show MProj M me _ (if s.isNone ∧ me = owner ∧ _ then _ else _) _
    rw [ite_eq_right fun h => other h.2.1]; exact .begun fun _ => .done ⟨rfl, rfl⟩
  begunElsewhere := fun _ _ ne => by
    show MProj M me _ (if _ then _ else _) _
    split
    · exact .done rfl
    · exact .begunElsewhere ne fun _ => .done rfl
  settled := fun _ s => by
    show MProj M me _ (if s.isSome ∧ me = owner ∧ _ then _ else _) _
    rw [ite_eq_right fun h => other h.2.1]; exact .settled (.done rfl)
  settledElsewhere := fun _ _ ne => by
    show MProj M me _ (if _ then _ else _) _
    split
    · exact .done rfl
    · exact .settledElsewhere ne (.done rfl)

/-- A numbering never stops, so it blames a role in the sense of `Channel.Blames`. -/
theorem Numbering.blames (site : Site) (owner : Role) (ν : Occurrence → Nat) (roles : List Role) :
    (Numbering.onProtocol M site owner ν).Blames roles := by
  intro op s
  cases op with
  | event op => cases op <;> exact ⟨trivial, fun _ _ => trivial⟩
  | «begin» o at_ =>
      show Process.Each _ _ _ _ (if _ then _ else _)
      split
      · trivial
      · exact ⟨trivial, fun _ _ => trivial⟩
  | settle o at_ =>
      show Process.Each _ _ _ _ (if _ then _ else _)
      split
      · trivial
      · exact ⟨trivial, fun _ _ => trivial⟩

variable (M)

/-! ## The protocol and a role at one numbering -/

/-- The protocol under the numbering's channel from the state `inside` (the number of the
attempt whose body is being run, `none` outside one), with every other mark resolved as the
protocol as written does. The lemmas below say how it steps. -/
def Marked.atAttemptsFrom (site : Site) (owner : Role) (ν : Occurrence → Nat)
    (inside : Option Nat) {A : Type} (p : Marked M A) : Protocol M A :=
  Marked.plain M (((Numbering.onProtocol M site owner ν).run p inside).map Prod.fst)

/-- **The protocol at a numbering of the attempts of `owner` at `site`**: from outside an
attempt. -/
abbrev Marked.atAttempts (site : Site) (owner : Role) (ν : Occurrence → Nat) {A : Type}
    (p : Marked M A) : Protocol M A :=
  Marked.atAttemptsFrom M site owner ν none p

/-- **A role's process at a numbering of its attempts at `site`.** -/
def Program.atAttempts (site : Site) (ν : Occurrence → Nat) {A : Type} (q : Program M A) :
    Program M A :=
  ((Numbering.onRole M site ν).run q none).map Prod.fst

variable {M}

/-! ### How the protocol at a numbering steps -/

section
variable {site : Site} {owner : Role} {ν : Occurrence → Nat} {A : Type}

theorem Marked.atAttempts_eq_from (p : Marked M A) :
    Marked.atAttempts M site owner ν p = Marked.atAttemptsFrom M site owner ν none p := rfl

/-- Outside a body, a beginning of the owner at the site is answered by its number. -/
theorem Marked.atAttemptsFrom_begin {o : Role} {at_ : Occurrence} (k : Nat → Marked M A)
    (numbered : o = owner ∧ at_.site = site) :
    Marked.atAttemptsFrom M site owner ν none (.call (.begin o at_) k) =
      Marked.atAttemptsFrom M site owner ν (some (ν at_)) (k (ν at_)) := by
  simp only [Marked.atAttemptsFrom, Channel.run, Numbering.onProtocol, numbered, and_self,
    Option.isNone_none, ite_true, Process.bind]

/-- Every other beginning is resolved as the protocol as written does: one inside a body, of
another role, or at another site. -/
theorem Marked.atAttemptsFrom_begin_passes {inside : Option Nat} {o : Role} {at_ : Occurrence}
    (k : Nat → Marked M A) (passes : ¬(inside.isNone ∧ o = owner ∧ at_.site = site)) :
    Marked.atAttemptsFrom M site owner ν inside (.call (.begin o at_) k) =
      Marked.atAttemptsFrom M site owner ν inside (k 0) := by
  simp only [Marked.atAttemptsFrom, Channel.run, Numbering.onProtocol, passes, ite_false,
    Process.bind, Process.map, Marked.plain]

/-- Inside a body, the owner's end at the site closes it. -/
theorem Marked.atAttemptsFrom_settle {i : Nat} {o : Role} {at_ : Occurrence}
    (k : Unit → Marked M A) (closes : o = owner ∧ at_.site = site) :
    Marked.atAttemptsFrom M site owner ν (some i) (.call (.settle o at_) k) =
      Marked.atAttemptsFrom M site owner ν none (k ()) := by
  simp only [Marked.atAttemptsFrom, Channel.run, Numbering.onProtocol, closes, and_self,
    Option.isSome_some, ite_true, Process.bind]

/-- Every other end is resolved as the protocol as written does. -/
theorem Marked.atAttemptsFrom_settle_passes {inside : Option Nat} {o : Role} {at_ : Occurrence}
    (k : Unit → Marked M A) (passes : ¬(inside.isSome ∧ o = owner ∧ at_.site = site)) :
    Marked.atAttemptsFrom M site owner ν inside (.call (.settle o at_) k) =
      Marked.atAttemptsFrom M site owner ν inside (k ()) := by
  simp only [Marked.atAttemptsFrom, Channel.run, Numbering.onProtocol, passes, ite_false,
    Process.bind, Process.map, Marked.plain]

/-- A flow stays as it is, inside a body and outside. The continuation of each lemma of an
event is typed by the reply of the effect, which is how a meaning gives it, so that the lemma
rewrites the process of a program as it stands. -/
theorem Marked.atAttemptsFrom_flow {inside : Option Nat} {kind : FlowKind} {giver : Role}
    {getters : List Role} {at_ : Occurrence} {τ : V.Ty} {x : M.Val τ}
    (k : (MarkedSig M).Reply (.event (.flow kind giver getters at_ τ x)) → Marked M A) :
    Marked.atAttemptsFrom M site owner ν inside
        (.call (.event (.flow kind giver getters at_ τ x)) k) =
      .call (.flow kind giver getters at_ τ x)
        fun u => Marked.atAttemptsFrom M site owner ν inside (k u) := by
  simp only [Marked.atAttemptsFrom, Channel.run, Numbering.onProtocol, Process.bind, Process.map,
    Marked.plain]

/-- What a role owns is asked where the numbering puts it (`Numbering.occurrence`) when the
owner of the attempts owns it, and where it was otherwise: the owner's coin that nobody hears,
inside the body of the attempt `i`, under the frame of that attempt. -/
theorem Marked.atAttemptsFrom_given {inside : Option Nat} {kind : GivenKind V} {o : Role}
    {hearers : List Role} {at_ : Occurrence} {ins : List V.Ty} {payload : HList M.Val ins}
    {τ : V.Ty}
    (k : (MarkedSig M).Reply (.event (.given kind o hearers at_ ins payload τ)) → Marked M A) :
    Marked.atAttemptsFrom M site owner ν inside
        (.call (.event (.given kind o hearers at_ ins payload τ)) k) =
      .call (.given kind o hearers
          (if o = owner then Numbering.occurrence site inside kind hearers at_ else at_)
          ins payload τ)
        fun v => Marked.atAttemptsFrom M site owner ν inside (k v) := by
  simp only [Marked.atAttemptsFrom, Channel.run, Numbering.onProtocol, Process.bind, Process.map,
    Marked.plain]

end

/-- **The owner's process at a numbering of its attempts is a projection of the protocol at
that numbering**, with no condition on either process. -/
theorem MProj.atAttempts (site : Site) (ν : Occurrence → Nat) {r : Role} {A B : Type}
    {post : A → B → Prop} {p : Marked M A} {q : Program M B} (h : MProj M r post p q) :
    Proj M r post (Marked.atAttempts M site r ν p) (Program.atAttempts M site ν q) :=
  MProj.plain M
    (MProj.map M (MProj.under (Numbering.projects site r ν) h none) fun _ _ both => both.1)

/-- **Every other role's process is a projection of the protocol at a numbering of the owner's
attempts, as it is**: the numbers and the frames are the owner's. -/
theorem MProj.atAttemptsOther (site : Site) {owner r : Role} (ν : Occurrence → Nat)
    (other : r ≠ owner) {A B : Type} {post : A → B → Prop} {p : Marked M A} {q : Program M B}
    (h : MProj M r post p q) : Proj M r post (Marked.atAttempts M site owner ν p) q := by
  have under := MProj.plain M
    (MProj.map M (MProj.under (Numbering.projects_other site other ν) h none)
      fun _ _ both => both.1)
  rwa [Channel.run_pass, Process.map_map, Process.map_id'] at under

variable (M)

/-! ## For a typed program -/

/-- **The owner's process of a typed protocol, at a numbering of its attempts at `site`, is a
projection of the protocol at that numbering**: the projection theorem with marks, under the
numbering's pair of channels, then every other mark resolved. -/
theorem projectionAt (p : Typed V) {hdr : ProtocolHeader V} (x : Member p.headers.protocols hdr)
    (site : Site) (owner : Role) (ν : Occurrence → Nat) (path : List Frame)
    (ins : HList (LVal M) hdr.ins) :
    Proj M owner (fun out mine => mine = hideAll M owner out)
      (Marked.atAttempts M site owner ν (protocolMarked M p x path ins))
      (Program.atAttempts M site ν (roleMeaning M p x owner path (hideAll M owner ins))) :=
  MProj.atAttempts site ν (projectionMarked M p x owner path ins)

/-- **Every other role of a typed protocol is a projection of the protocol at a numbering of
the owner's attempts.** -/
theorem projectionAtOther (p : Typed V) {hdr : ProtocolHeader V}
    (x : Member p.headers.protocols hdr) (site : Site) {owner r : Role} (other : r ≠ owner)
    (ν : Occurrence → Nat) (path : List Frame) (ins : HList (LVal M) hdr.ins) :
    Proj M r (fun out mine => mine = hideAll M r out)
      (Marked.atAttempts M site owner ν (protocolMarked M p x path ins))
      (roleMeaning M p x r path (hideAll M r ins)) :=
  MProj.atAttemptsOther site ν other (projectionMarked M p x r path ins)

end

end Zkc.Core
