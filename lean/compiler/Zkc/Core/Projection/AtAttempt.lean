module

public import Zkc.Core.Projection.Channels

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
other attempt among them. The pair meets the law of `Projection/Channels.lean` for the owner,
and with the channel that asks everything below for every other role, which holds nothing of
the numbers (`Numbering.projects`, `Numbering.projects_other`). So numberings of two sites
compose as any two pairs do, and a numbering composes with a deployment's lines.

`Marked.atAttempts site owner ν` and `Program.atAttempts site ν` are the protocol and a role's process
at one numbering, every other mark of the protocol resolved as the protocol as written does. For
a typed program the owner's process is a projection of the protocol at the numbering, and every
other role's program is a projection of it as it is (`projectionAt`, `projectionAtOther`).

Only the owner's private coins take the frame of the number, as the retry that exists marks
them: a message, a coin that another role hears and a request keep their occurrences at every
number, and every other role takes part in one attempt. The site and the owner are parameters:
where the program has no attempt of that owner at that site, the two statements are those for
the protocol as written.

Nothing here is about a retry's run: that a retry returns what the role's process returns at
the numbering of the attempts that returned is not proved. Nor is it proved that the
occurrences of the protocol at a numbering are distinct.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

/-! ## A numbering as a pair of channels -/

/-- **A numbering on the protocol**: the attempts of `owner` at `site` at their numbers. The
state is the number of the attempt whose body is being run, and `none` outside one. -/
def Numbering.onProtocol (site : Site) (owner : Role) (ν : Occurrence → Nat) :
    Channel (MarkedSig M) (MarkedSig M) (List Role × Stop) (Option Nat) where
  clause
    | .begin o at_, none =>
        if o = owner ∧ at_.site = site then .done (ν at_, some (ν at_))
        else .call (.begin o at_) fun n => .done (n, none)
    | .settle o at_, some i =>
        if o = owner ∧ at_.site = site then .done ((), none)
        else .call (.settle o at_) fun u => .done (u, some i)
    | .event (.given (.coin law) o [] at_ ins payload τ), some i =>
        .call (.event (.given (.coin law) o []
            (if o = owner then at_.under (.attempt site.key i) else at_) ins payload τ))
          fun v => .done (v, some i)
    | op, s => .call op fun reply => .done (reply, s)

/-- **A numbering on a role**: its attempts at `site` at their numbers. -/
def Numbering.onRole (site : Site) (ν : Occurrence → Nat) :
    Channel (RSig M) (RSig M) Stop (Option Nat) where
  clause
    | .begin at_, none =>
        if at_.site = site then .done (ν at_, some (ν at_))
        else .call (.begin at_) fun n => .done (n, none)
    | .settle at_, some i =>
        if at_.site = site then .done ((), none)
        else .call (.settle at_) fun u => .done (u, some i)
    | .own (.coin law) [] at_ ins payload τ, some i =>
        .call (.own (.coin law) [] (at_.under (.attempt site.key i)) ins payload τ) fun v =>
          .done (v, some i)
    | op, s => .call op fun reply => .done (reply, s)

variable {M}

/-- **A numbering meets the law for the owner**: a case check at each effect. -/
theorem Numbering.projects (site : Site) (me : Role) (ν : Occurrence → Nat) :
    Projects M me (fun inside : Option Nat => inside) (Numbering.onProtocol M site me ν)
      (Numbering.onRole M site ν) where
  gave := fun _ s notGetter => by cases s <;> exact .gave notGetter (.done rfl)
  got := fun _ s giverNe mem => by cases s <;> exact .got giverNe mem (.done ⟨rfl, rfl⟩)
  passed := fun _ s giverNe notMem => by cases s <;> exact .passed giverNe notMem (.done rfl)
  owned := by
    intro kind hearers at_ ins payload τ s
    cases kind with
    | request service => cases s <;> exact .owned fun _ => .done ⟨rfl, rfl⟩
    | coin law =>
        cases hearers with
        | cons first rest => cases s <;> exact .owned fun _ => .done ⟨rfl, rfl⟩
        | nil =>
            cases s with
            | none => exact .owned fun _ => .done ⟨rfl, rfl⟩
            | some i =>
                simp only [Numbering.onProtocol, Numbering.onRole]
                rw [ite_eq_left_of_eq_true _ _ (eq_self me)]
                exact .owned fun _ => .done ⟨rfl, rfl⟩
  heard := by
    intro kind o hearers at_ ins payload τ s ownerNe mem
    cases hearers with
    | nil => cases mem
    | cons first rest =>
        cases kind with
        | request service => cases s <;> exact .heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩
        | coin law => cases s <;> exact .heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩
  unheard := by
    intro kind o hearers at_ ins payload τ s ownerNe notMem
    cases kind with
    | request service => cases s <;> exact .unheard ownerNe notMem fun _ => .done rfl
    | coin law =>
        cases hearers with
        | cons first rest => cases s <;> exact .unheard ownerNe notMem fun _ => .done rfl
        | nil =>
            cases s with
            | none => exact .unheard ownerNe notMem fun _ => .done rfl
            | some i =>
                simp only [Numbering.onProtocol]
                exact .unheard ownerNe notMem fun _ => .done rfl
  begun := by
    intro at_ s
    cases s with
    | none =>
        simp only [Numbering.onProtocol, Numbering.onRole]
        by_cases here : at_.site = site
        · simp only [here, and_self, ite_true]; exact .done ⟨rfl, rfl⟩
        · simp only [here, and_false, ite_false]; exact .begun fun _ => .done ⟨rfl, rfl⟩
    | some i => exact .begun fun _ => .done ⟨rfl, rfl⟩
  begunElsewhere := by
    intro o at_ s ne
    cases s with
    | none =>
        simp only [Numbering.onProtocol, ne, false_and, ite_false]
        exact .begunElsewhere ne fun _ => .done rfl
    | some i => exact .begunElsewhere ne fun _ => .done rfl
  settled := by
    intro at_ s
    cases s with
    | none => exact .settled (.done rfl)
    | some i =>
        simp only [Numbering.onProtocol, Numbering.onRole]
        by_cases here : at_.site = site
        · simp only [here, and_self, ite_true]; exact .done rfl
        · simp only [here, and_false, ite_false]; exact .settled (.done rfl)
  settledElsewhere := by
    intro o at_ s ne
    cases s with
    | none => exact .settledElsewhere ne (.done rfl)
    | some i =>
        simp only [Numbering.onProtocol, ne, false_and, ite_false]
        exact .settledElsewhere ne (.done rfl)

/-- **And for every other role**, with the channel that asks everything below: the role holds
nothing of the numbers. -/
theorem Numbering.projects_other (site : Site) {owner me : Role} (other : me ≠ owner)
    (ν : Occurrence → Nat) :
    Projects M me (fun _ : Option Nat => ()) (Numbering.onProtocol M site owner ν)
      (Channel.pass (RSig M) Stop Unit) where
  gave := fun _ s notGetter => by cases s <;> exact .gave notGetter (.done rfl)
  got := fun _ s giverNe mem => by cases s <;> exact .got giverNe mem (.done ⟨rfl, rfl⟩)
  passed := fun _ s giverNe notMem => by cases s <;> exact .passed giverNe notMem (.done rfl)
  owned := by
    intro kind hearers at_ ins payload τ s
    cases kind with
    | request service => cases s <;> exact .owned fun _ => .done ⟨rfl, rfl⟩
    | coin law =>
        cases hearers with
        | cons first rest => cases s <;> exact .owned fun _ => .done ⟨rfl, rfl⟩
        | nil =>
            cases s with
            | none => exact .owned fun _ => .done ⟨rfl, rfl⟩
            | some i =>
                simp only [Numbering.onProtocol]
                rw [ite_eq_right_of_eq_false _ _ (eq_false other)]
                exact .owned fun _ => .done ⟨rfl, trivial⟩
  heard := by
    intro kind o hearers at_ ins payload τ s ownerNe mem
    cases hearers with
    | nil => cases mem
    | cons first rest =>
        cases kind with
        | request service => cases s <;> exact .heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩
        | coin law => cases s <;> exact .heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩
  unheard := by
    intro kind o hearers at_ ins payload τ s ownerNe notMem
    cases kind with
    | request service => cases s <;> exact .unheard ownerNe notMem fun _ => .done rfl
    | coin law =>
        cases hearers with
        | cons first rest => cases s <;> exact .unheard ownerNe notMem fun _ => .done rfl
        | nil =>
            cases s with
            | none => exact .unheard ownerNe notMem fun _ => .done rfl
            | some i =>
                simp only [Numbering.onProtocol]
                exact .unheard ownerNe notMem fun _ => .done trivial
  begun := by
    intro at_ s
    cases s with
    | none =>
        simp only [Numbering.onProtocol, other, false_and, ite_false]
        exact .begun fun _ => .done ⟨rfl, trivial⟩
    | some i => exact .begun fun _ => .done ⟨rfl, rfl⟩
  begunElsewhere := by
    intro o at_ s ne
    cases s with
    | none =>
        simp only [Numbering.onProtocol]
        split
        · exact .done trivial
        · exact .begunElsewhere ne fun _ => .done trivial
    | some i => exact .begunElsewhere ne fun _ => .done rfl
  settled := by
    intro at_ s
    cases s with
    | none => exact .settled (.done rfl)
    | some i =>
        simp only [Numbering.onProtocol, other, false_and, ite_false]
        exact .settled (.done trivial)
  settledElsewhere := by
    intro o at_ s ne
    cases s with
    | none => exact .settledElsewhere ne (.done rfl)
    | some i =>
        simp only [Numbering.onProtocol]
        split
        · exact .done trivial
        · exact .settledElsewhere ne (.done trivial)

variable (M)

/-! ## The protocol and a role at one numbering -/

/-- **The protocol at a numbering of the attempts of `owner` at `site`**: under the numbering's
channel from outside an attempt, with every other mark resolved as the protocol as written
does. -/
def Marked.atAttempts (site : Site) (owner : Role) (ν : Occurrence → Nat) {A : Type}
    (p : Marked M A) : Protocol M A :=
  Marked.plain M (((Numbering.onProtocol M site owner ν).run p none).map Prod.fst)

/-- **A role's process at a numbering of its attempts at `site`.** -/
def Program.atAttempts (site : Site) (ν : Occurrence → Nat) {A : Type} (q : Program M A) :
    Program M A :=
  ((Numbering.onRole M site ν).run q none).map Prod.fst

variable {M}

/-- The process under the channel that asks everything below is the process, with the state. -/
theorem Channel.run_pass {S : Sig} {H σ A : Type} (s : σ) :
    ∀ p : Process S H A, (Channel.pass S H σ).run p s = p.map fun a => (a, s)
  | .done _ => rfl
  | .halt _ => rfl
  | .call op k => by
      simp only [Channel.run, Channel.pass, Process.bind, Process.map]
      exact congrArg _ (funext fun reply => Channel.run_pass s (k reply))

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
