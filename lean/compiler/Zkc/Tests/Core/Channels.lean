import Zkc.Core.Projection.AtAttempt
import Zkc.Tests.Core.AttemptMarks

/-!
Channels and the law of a pair of channels at one effect, on lines written for the test.

A line that reads the attempt's number (`samplesOnProtocol`, `samplesOnOwner`): it keeps the
reply of the owner's beginning and answers the owner's private natural by a function of that
number and the coin's occurrence, with no effect below. It meets the law for the owner, who
holds the number, and for another role, who holds nothing (`samples_projects`,
`samples_projects_other`). Above a numbering, the message that shows the coin is the sample of
the attempt's number, on the protocol and on the owner (`shown_protocol_at`, `shown_owner_at`),
and the theorems apply, also to the typed loop of `AttemptMarks.lean` with its two beginnings
(`shown_projects`, `loop_under_samples`).

A line of the protocol's events alone, which counts the messages from one role to another: its law
from six cases on events (`count_projects`), and the statement for the protocol as written on both
roles (`count_owner`, `count_other`). Two attempts of one owner, one inside the other, each at its
own numbering, by the composition of two numberings (`nested_at`, `nested_projects`); how the
protocol at a numbering steps, by one lemma for each kind of effect (`nested_outer_steps`,
`shown_steps`). A property at each effect kept under a channel (`flows_under_count`), and at each
event of the protocol at a numbering (`flows_at_numbering`). A line of the protocol that stops
naming no role meets the law for every role and is refused by `Channel.Blames` (`nobody_projects`,
`nobody_refused`).
-/

namespace Zkc.Core.ChannelsTests
open Zkc.Core Zkc.Core.Shapes Zkc.Core.AttemptMarksTests

unseal Zkc.Core.roleMeaning Zkc.Core.protocolMarked

/-! ## A line that reads the attempt's number -/

/-- The value of a sample, from the attempt's number and the coin's occurrence. -/
abbrev Sample : Type := Nat → Occurrence → Nat

/-- On the protocol: the state is the number of the owner's attempt. -/
def samplesOnProtocol (f : Sample) (owner : Role) :
    Channel (MarkedSig plainModel) (MarkedSig plainModel) (List Role × Stop) Nat where
  clause
    | .begin o at_, n =>
        .call (.begin o at_) fun m => .done (m, if o = owner then m else n)
    | .event (.given (.coin law) o [] at_ ins payload .nat), n =>
        if o = owner then .done (f n at_, n)
        else .call (.event (.given (.coin law) o [] at_ ins payload .nat)) fun v => .done (v, n)
    | op, n => .call op fun reply => .done (reply, n)

/-- On the owner. -/
def samplesOnOwner (f : Sample) : Channel (RSig plainModel) (RSig plainModel) Stop Nat where
  clause
    | .begin at_, _ => .call (.begin at_) fun m => .done (m, m)
    | .own (.coin _) [] at_ _ _ .nat, n => .done (f n at_, n)
    | op, n => .call op fun reply => .done (reply, n)

/-- **The samples' pair meets the law for the owner**, by a case check at each effect. -/
theorem samples_projects (f : Sample) (owner : Role) :
    Projects plainModel owner (fun n : Nat => n) (samplesOnProtocol f owner)
      (samplesOnOwner f) where
  gave := fun _ _ notGetter => .gave notGetter (.done rfl)
  got := fun _ _ giverNe mem => .got giverNe mem (.done ⟨rfl, rfl⟩)
  passed := fun _ _ giverNe notMem => .passed giverNe notMem (.done rfl)
  owned := by
    intro kind hearers at_ ins payload τ n
    cases kind with
    | request service => exact .owned fun _ => .done ⟨rfl, rfl⟩
    | coin law =>
        cases hearers with
        | cons first rest => exact .owned fun _ => .done ⟨rfl, rfl⟩
        | nil =>
            cases τ <;> first
              | exact .owned fun _ => .done ⟨rfl, rfl⟩
              | (simp only [samplesOnProtocol, samplesOnOwner, ite_true]; exact .done ⟨rfl, rfl⟩)
  heard := by
    intro kind o hearers at_ ins payload τ n ownerNe mem
    cases hearers with
    | nil => cases mem
    | cons first rest =>
        cases kind with
        | request service => exact .heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩
        | coin law => exact .heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩
  unheard := by
    intro kind o hearers at_ ins payload τ n ownerNe notMem
    cases kind with
    | request service => exact .unheard ownerNe notMem fun _ => .done rfl
    | coin law =>
        cases hearers with
        | cons first rest => exact .unheard ownerNe notMem fun _ => .done rfl
        | nil =>
            cases τ <;> first
              | exact .unheard ownerNe notMem fun _ => .done rfl
              | (simp only [samplesOnProtocol, ownerNe, ite_false]
                 exact .unheard ownerNe notMem fun _ => .done rfl)
  begun := by
    intro at_ n
    simp only [samplesOnProtocol, samplesOnOwner, ite_true]
    exact .begun fun _ => .done ⟨rfl, rfl⟩
  begunElsewhere := by
    intro o at_ n ne
    simp only [samplesOnProtocol, ne, ite_false]
    exact .begunElsewhere ne fun _ => .done rfl
  settled := fun _ _ => .settled (.done rfl)
  settledElsewhere := fun _ _ ne => .settledElsewhere ne (.done rfl)

/-- **And for another role**, which asks everything below and holds nothing of the number. -/
theorem samples_projects_other (f : Sample) {owner me : Role} (other : me ≠ owner) :
    Projects plainModel me (fun _ : Nat => ()) (samplesOnProtocol f owner)
      (Channel.pass (RSig plainModel) Stop Unit) where
  gave := fun _ _ notGetter => .gave notGetter (.done rfl)
  got := fun _ _ giverNe mem => .got giverNe mem (.done ⟨rfl, rfl⟩)
  passed := fun _ _ giverNe notMem => .passed giverNe notMem (.done rfl)
  owned := by
    intro kind hearers at_ ins payload τ n
    cases kind with
    | request service => exact .owned fun _ => .done ⟨rfl, rfl⟩
    | coin law =>
        cases hearers with
        | cons first rest => exact .owned fun _ => .done ⟨rfl, rfl⟩
        | nil =>
            cases τ <;> first
              | exact .owned fun _ => .done ⟨rfl, rfl⟩
              | (simp only [samplesOnProtocol, other, ite_false]
                 exact .owned fun _ => .done ⟨rfl, trivial⟩)
  heard := by
    intro kind o hearers at_ ins payload τ n ownerNe mem
    cases hearers with
    | nil => cases mem
    | cons first rest =>
        cases kind with
        | request service => exact .heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩
        | coin law => exact .heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩
  unheard := by
    intro kind o hearers at_ ins payload τ n ownerNe notMem
    cases kind with
    | request service => exact .unheard ownerNe notMem fun _ => .done rfl
    | coin law =>
        cases hearers with
        | cons first rest => exact .unheard ownerNe notMem fun _ => .done rfl
        | nil =>
            cases τ <;> first
              | exact .unheard ownerNe notMem fun _ => .done rfl
              | (simp only [samplesOnProtocol]
                 split
                 · exact .done trivial
                 · exact .unheard ownerNe notMem fun _ => .done trivial)
  begun := by
    intro at_ n
    simp only [samplesOnProtocol]
    exact .begun fun _ => .done ⟨rfl, trivial⟩
  begunElsewhere := by
    intro o at_ n ne
    simp only [samplesOnProtocol]
    exact .begunElsewhere ne fun _ => .done trivial
  settled := fun _ _ => .settled (.done rfl)
  settledElsewhere := fun _ _ ne => .settledElsewhere ne (.done rfl)

/-! ### A process whose message shows the sample -/

/-- The first role begins an attempt, draws a private natural and gives it to the second. -/
def shown : Marked plainModel Unit :=
  .call (.begin 0 ⟨[], ⟨1⟩⟩) fun _ =>
  .call (.event (.given (.coin ()) 0 [] ⟨[], ⟨2⟩⟩ [] .nil .nat)) fun (v : Nat) =>
  .call (.event (.flow .message 0 [1] ⟨[], ⟨3⟩⟩ .nat v)) fun _ =>
  .call (.settle 0 ⟨[], ⟨1⟩⟩) fun _ => .done ()

def shownOwner : Program plainModel Unit :=
  .call (.begin ⟨[], ⟨1⟩⟩) fun _ =>
  .call (.own (.coin ()) [] ⟨[], ⟨2⟩⟩ [] .nil .nat) fun (v : Nat) =>
  .call (.give .message [1] ⟨[], ⟨3⟩⟩ .nat v) fun _ =>
  .call (.settle ⟨[], ⟨1⟩⟩) fun _ => .done ()

def shownOther : Program plainModel Unit :=
  .call (.get .message 0 ⟨[], ⟨3⟩⟩ .nat) fun _ => .done ()

theorem shown_owner : MProj plainModel 0 (fun (_ _ : Unit) => True) shown shownOwner :=
  .begun fun _ => .owned fun _ => .gave (by decide) (.settled (.done trivial))

theorem shown_other : MProj plainModel 1 (fun (_ _ : Unit) => True) shown shownOther :=
  .begunElsewhere (by decide) fun _ => .unheard (by decide) (by decide) fun _ =>
    .got (by decide) (by decide) (.settledElsewhere (by decide) (.done trivial))

/-- The value of a sample in the test: a hundred times the attempt's number, plus seven. -/
def sample : Sample := fun n _ => 100 * n + 7

/-- The site of the attempt of `shown`. -/
def shownSite : Site := ⟨[], ⟨1⟩⟩

/-- **Under the samples above a numbering, at the attempt `j`, the message is the sample of
`j`**: on the protocol, where no coin is asked. -/
theorem shown_protocol_at (j : Nat) :
    Marked.plain plainModel
        (((samplesOnProtocol sample 0).over
            (Numbering.onProtocol plainModel shownSite 0 fun _ => j)).run shown (0, none)) =
      .call (.flow .message 0 [1] ⟨[], ⟨3⟩⟩ .nat (100 * j + 7)) fun _ => .done ((), j, none) :=
  rfl

/-- And on the owner. -/
theorem shown_owner_at (j : Nat) :
    ((samplesOnOwner sample).over (Numbering.onRole plainModel shownSite fun _ => j)).run
        shownOwner (0, none) =
      .call (.give .message [1] ⟨[], ⟨3⟩⟩ .nat (100 * j + 7)) fun _ => .done ((), j, none) :=
  rfl

/-- **The two laws composed, and the lifting**: at every numbering the owner under both
channels is a projection of the protocol under both, every other mark resolved. -/
theorem shown_projects (ν : Occurrence → Nat) :
    Proj plainModel 0 (fun a b => True ∧ (a.2.1, a.2.2) = b.2)
      (Marked.plain plainModel
        (((samplesOnProtocol sample 0).over
            (Numbering.onProtocol plainModel shownSite 0 ν)).run shown (0, none)))
      (((samplesOnOwner sample).over (Numbering.onRole plainModel shownSite ν)).run
        shownOwner (0, none)) :=
  MProj.plain plainModel
    (MProj.under ((samples_projects sample 0).over (Numbering.projects shownSite 0 ν))
      shown_owner (0, none))

/-- The other role, under the channels that ask everything below. -/
theorem shown_projects_other (ν : Occurrence → Nat) :
    Proj plainModel 1 (fun _ b => True ∧ ((), ()) = b.2)
      (Marked.plain plainModel
        (((samplesOnProtocol sample 0).over
            (Numbering.onProtocol plainModel shownSite 0 ν)).run shown (0, none)))
      (((Channel.pass (RSig plainModel) Stop Unit).over
          (Channel.pass (RSig plainModel) Stop Unit)).run shownOther ((), ())) :=
  MProj.plain plainModel
    (MProj.under
      ((samples_projects_other sample (by decide)).over
        (Numbering.projects_other shownSite (by decide) ν))
      shown_other (0, none))

/-- **On a typed program**: the owner of the loop of `AttemptMarks.lean`, under the samples
above the numbering of its two beginnings, is a projection of the protocol under both. -/
theorem loop_under_samples :
    Proj plainModel 0
      (fun a b => b.1 = hideAll plainModel 0 a.1 ∧ (a.2.1, a.2.2) = b.2)
      (Marked.plain plainModel
        (((samplesOnProtocol sample 0).over
            (Numbering.onProtocol plainModel loopSite 0 numbers)).run
          (protocolMarked plainModel loopProgram Member.head [] .nil) (0, none)))
      (((samplesOnOwner sample).over (Numbering.onRole plainModel loopSite numbers)).run
        (roleMeaning plainModel loopProgram Member.head 0 [] .nil) (0, none)) :=
  MProj.plain plainModel
    (MProj.under ((samples_projects sample 0).over (Numbering.projects loopSite 0 numbers))
      (projectionMarked plainModel loopProgram Member.head 0 [] .nil) (0, none))

/-- Under the samples the owner of the loop asks no coin, and ends in the state of the second
attempt's number. -/
theorem loop_owner_samples : ∃ out,
    ((samplesOnOwner sample).over (Numbering.onRole plainModel loopSite numbers)).run
        (roleMeaning plainModel loopProgram Member.head 0 [] .nil) (0, none) =
      .done (out, 1, none) :=
  ⟨_, rfl⟩

/-! ## A line of the protocol's events alone -/

/-- On the protocol: a flow from `prover` that `verifier` gets is counted. -/
def countOnProtocol (prover verifier : Role) :
    Channel (GSig plainModel) (GSig plainModel) (List Role × Stop) Nat where
  clause
    | .flow kind giver getters at_ τ x, n =>
        .call (.flow kind giver getters at_ τ x) fun u =>
          .done (u, if giver = prover ∧ verifier ∈ getters then n + 1 else n)
    | op, n => .call op fun reply => .done (reply, n)

/-- On a role: the prover counts what it gives the verifier, the verifier what it gets from the
prover. -/
def countOnRole (prover verifier me : Role) :
    Channel (RSig plainModel) (RSig plainModel) Stop Nat where
  clause
    | .give kind getters at_ τ x, n =>
        .call (.give kind getters at_ τ x) fun u =>
          .done (u, if me = prover ∧ verifier ∈ getters then n + 1 else n)
    | .get kind giver at_ τ, n =>
        .call (.get kind giver at_ τ) fun x =>
          .done (x, if me = verifier ∧ giver = prover then n + 1 else n)
    | op, n => .call op fun reply => .done (reply, n)

/-- **The counting pair meets the law for the prover and for the verifier**, from its six
cases on events. -/
theorem count_projects {prover verifier me : Role} (side : me = prover ∨ me = verifier) :
    Projects plainModel me (fun n : Nat => n) (countOnProtocol prover verifier).marked
      (countOnRole prover verifier me) :=
  Projects.ofEvents ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    (gave := fun _ _ notGetter => .gave notGetter (.done rfl))
    (got := by
      intro kind giver getters at_ τ x n giverNe mem
      refine .got giverNe mem (.done ⟨rfl, ?_⟩)
      show (if giver = prover ∧ verifier ∈ getters then n + 1 else n) =
        (if me = verifier ∧ giver = prover then n + 1 else n)
      rcases side with rfl | rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun both => giverNe both.1),
          ite_eq_right_of_eq_false _ _ (eq_false fun both => giverNe both.2)]
      · by_cases from_ : giver = prover
        · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨from_, mem⟩),
            ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, from_⟩)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false fun both => from_ both.1),
            ite_eq_right_of_eq_false _ _ (eq_false fun both => from_ both.2)])
    (passed := by
      intro kind giver getters at_ τ x n giverNe notMem
      refine .passed giverNe notMem (.done ?_)
      show (if giver = prover ∧ verifier ∈ getters then n + 1 else n) = n
      rcases side with rfl | rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun both => giverNe both.1)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun both => notMem both.2)])
    (owned := fun _ => .owned fun _ => .done ⟨rfl, rfl⟩)
    (heard := fun _ ownerNe mem => .heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩)
    (unheard := fun _ ownerNe notMem => .unheard ownerNe notMem fun _ => .done rfl)

/-- **The statement for the protocol as written**: the owner of `shown` under the counting
channel is a projection of `shown`, resolved as written, under the protocol's. -/
theorem count_owner :
    Proj plainModel 0 (fun a b => True ∧ a.2 = b.2)
      ((countOnProtocol 0 1).run (Marked.plain plainModel shown) 0)
      ((countOnRole 0 1 0).run shownOwner 0) :=
  MProj.underEvents (count_projects (.inl rfl)) shown_owner 0

/-- And the other role. -/
theorem count_other :
    Proj plainModel 1 (fun a b => True ∧ a.2 = b.2)
      ((countOnProtocol 0 1).run (Marked.plain plainModel shown) 0)
      ((countOnRole 0 1 1).run shownOther 0) :=
  MProj.underEvents (count_projects (.inr rfl)) shown_other 0

/-- The protocol's run counts the one message. -/
theorem count_counts : ∃ k,
    (countOnProtocol 0 1).run (Marked.plain plainModel shown) 0 =
      .call (.given (.coin ()) 0 [] ⟨[], ⟨2⟩⟩ [] .nil .nat) k ∧
    ∀ v, k v = .call (.flow .message 0 [1] ⟨[], ⟨3⟩⟩ .nat v) fun _ => .done ((), 1) :=
  ⟨_, rfl, fun _ => rfl⟩

/-! ## Two attempts of one owner, each at its own numbering -/

/-- The first role's attempt `1`, and in its body the attempt `2`; a private coin in each. -/
def nested : Marked plainModel Unit :=
  .call (.begin 0 ⟨[], ⟨1⟩⟩) fun _ =>
  .call (.event (.given (.coin ()) 0 [] ⟨[], ⟨3⟩⟩ [] .nil .nat)) fun _ =>
  .call (.begin 0 ⟨[], ⟨2⟩⟩) fun _ =>
  .call (.event (.given (.coin ()) 0 [] ⟨[], ⟨4⟩⟩ [] .nil .nat)) fun _ =>
  .call (.settle 0 ⟨[], ⟨2⟩⟩) fun _ =>
  .call (.settle 0 ⟨[], ⟨1⟩⟩) fun _ => .done ()

def nestedOwner : Program plainModel Unit :=
  .call (.begin ⟨[], ⟨1⟩⟩) fun _ =>
  .call (.own (.coin ()) [] ⟨[], ⟨3⟩⟩ [] .nil .nat) fun _ =>
  .call (.begin ⟨[], ⟨2⟩⟩) fun _ =>
  .call (.own (.coin ()) [] ⟨[], ⟨4⟩⟩ [] .nil .nat) fun _ =>
  .call (.settle ⟨[], ⟨2⟩⟩) fun _ =>
  .call (.settle ⟨[], ⟨1⟩⟩) fun _ => .done ()

theorem nested_owner : MProj plainModel 0 (fun (_ _ : Unit) => True) nested nestedOwner :=
  .begun fun _ => .owned fun _ => .begun fun _ => .owned fun _ =>
    .settled (.settled (.done trivial))

/-- **Both attempts numbered, by the composition of two numberings**, the inner attempt's
numbering above the outer's, as retries are applied from the innermost site out: the outer coin
is under the outer attempt's frame, the inner coin under both, the outer attempt's in front. -/
theorem nested_at (j k : Nat) : ∃ c,
    Marked.plain plainModel
        (((Numbering.onProtocol plainModel ⟨[], ⟨2⟩⟩ 0 fun _ => k).over
            (Numbering.onProtocol plainModel ⟨[], ⟨1⟩⟩ 0 fun _ => j)).run nested (none, none)) =
      .call (.given (.coin ()) 0 [] ⟨[.attempt ⟨1⟩ j], ⟨3⟩⟩ [] .nil .nat) c ∧
    ∀ v, c v =
      .call (.given (.coin ()) 0 [] ⟨[.attempt ⟨1⟩ j, .attempt ⟨2⟩ k], ⟨4⟩⟩ [] .nil .nat)
        fun _ => .done ((), none, none) :=
  ⟨_, rfl, fun _ => rfl⟩

/-- The owner under both numberings is a projection of the protocol under both. -/
theorem nested_projects (j k : Nat) :
    Proj plainModel 0 (fun a b => True ∧ (a.2.1, a.2.2) = b.2)
      (Marked.plain plainModel
        (((Numbering.onProtocol plainModel ⟨[], ⟨2⟩⟩ 0 fun _ => k).over
            (Numbering.onProtocol plainModel ⟨[], ⟨1⟩⟩ 0 fun _ => j)).run nested (none, none)))
      (((Numbering.onRole plainModel ⟨[], ⟨2⟩⟩ fun _ => k).over
          (Numbering.onRole plainModel ⟨[], ⟨1⟩⟩ fun _ => j)).run nestedOwner (none, none)) :=
  MProj.plain plainModel
    (MProj.under ((Numbering.projects ⟨[], ⟨2⟩⟩ 0 _).over (Numbering.projects ⟨[], ⟨1⟩⟩ 0 _))
      nested_owner (none, none))

/-- **How the protocol at a numbering steps, one lemma for each kind of effect.** The outer
attempt of `nested` alone, at the number 5: its beginning is answered, the inner attempt's
beginning and end are resolved as the protocol as written does, and both coins are under the
outer attempt's frame. -/
theorem nested_outer_steps :
    Marked.atAttempts plainModel ⟨[], ⟨1⟩⟩ 0 (fun _ => 5) nested =
      .call (.given (.coin ()) 0 [] ⟨[.attempt ⟨1⟩ 5], ⟨3⟩⟩ [] .nil .nat) fun _ =>
      .call (.given (.coin ()) 0 [] ⟨[.attempt ⟨1⟩ 5], ⟨4⟩⟩ [] .nil .nat) fun _ => .done () := by
  unfold nested
  rw [Marked.atAttempts_eq_from, Marked.atAttemptsFrom_begin _ (by decide),
    Marked.atAttemptsFrom_given]
  refine congrArg _ (funext fun _ => ?_)
  rw [Marked.atAttemptsFrom_begin_passes _ (by decide), Marked.atAttemptsFrom_given]
  refine congrArg _ (funext fun _ => ?_)
  rw [Marked.atAttemptsFrom_settle_passes _ (by decide),
    Marked.atAttemptsFrom_settle _ (by decide)]
  rfl

/-- The same on `shown`, whose body gives a message: a flow stays as it is. -/
theorem shown_steps :
    Marked.atAttempts plainModel shownSite 0 (fun _ => 5) shown =
      .call (.given (.coin ()) 0 [] ⟨[.attempt ⟨1⟩ 5], ⟨2⟩⟩ [] .nil .nat) fun (v : Nat) =>
      .call (.flow .message 0 [1] ⟨[], ⟨3⟩⟩ .nat v) fun _ => .done () := by
  unfold shown
  rw [Marked.atAttempts_eq_from, Marked.atAttemptsFrom_begin _ (by decide),
    Marked.atAttemptsFrom_given]
  refine congrArg _ (funext fun v => ?_)
  rw [Marked.atAttemptsFrom_flow]
  refine congrArg _ (funext fun _ => ?_)
  rw [Marked.atAttemptsFrom_settle _ (by decide)]
  rfl

/-! ## What is given at each effect, under a channel -/

/-- Every flow is given by the first role. -/
def fromFirst : GOp plainModel → Prop
  | .flow _ giver _ _ _ _ => giver = 0
  | .given .. => True

theorem shown_fromFirst :
    (Marked.plain plainModel shown).Each (fun _ _ => True) fromFirst (fun _ => True)
      (fun _ => True) :=
  ⟨trivial, fun _ _ => ⟨rfl, fun _ _ => trivial⟩⟩

/-- **A channel keeps what its clause keeps at one effect**: under the counting channel every
flow is still given by the first role. -/
theorem flows_under_count :
    ((countOnProtocol 0 1).run (Marked.plain plainModel shown) 0).Each (fun _ _ => True)
      fromFirst (fun _ => True) (fun _ => True) :=
  Process.Each.under (countOnProtocol 0 1)
    (fun op _ here => by
      cases op with
      | flow kind giver getters at_ τ x => exact ⟨here, fun _ _ => trivial⟩
      | given kind owner hearers at_ ins payload τ => exact ⟨trivial, fun _ _ => trivial⟩)
    _ _ shown_fromFirst

/-! ## An automaton over effects -/

/-- **What holds at each effect is the automaton of one state**, by definition. -/
example {A : Type} (p : Protocol plainModel A) :
    p.Each (fun _ _ => True) fromFirst (fun _ => True) (fun _ => True) ↔
      Process.Follows (fun _ _ => True) (fun (_ : Unit) => fromFirst) (fun _ _ _ => ())
        (fun _ _ => True) (fun _ _ => True) () p :=
  Iff.rfl

/-- The coin that was given last, with its type: a state that holds a reply. -/
def lastGiven : Option ((τ : plain.Ty) × plainModel.Val τ) → (op : GOp plainModel) →
    (GSig plainModel).Reply op → Option ((τ : plain.Ty) × plainModel.Val τ)
  | _, .given _ _ _ _ _ _ τ, v => some ⟨τ, v⟩
  | given, .flow .., _ => given

/-- A flow gives the coin that was given last. -/
def givesTheCoin : Option ((τ : plain.Ty) × plainModel.Val τ) → GOp plainModel → Prop
  | given, .flow _ _ _ _ τ x => given = some ⟨τ, x⟩
  | _, .given .. => True

/-- **A state of the automaton holds what the process was given**: the message of `shown` is
the coin that it was given, for every value of the coin. -/
theorem shown_gives_its_coin :
    Process.Follows (fun _ _ => True) givesTheCoin lastGiven (fun _ _ => True) (fun _ _ => True)
      Option.none (Marked.plain plainModel shown) :=
  ⟨trivial, fun _ _ => ⟨rfl, fun _ _ => trivial⟩⟩

/-- Control: a process that gives another value than the coin does not follow it. -/
theorem another_value_is_refused :
    ¬ Process.Follows (fun _ _ => True) givesTheCoin lastGiven (fun _ _ => True)
      (fun _ _ => True) Option.none
      ((.call (.given (.coin ()) 0 [] ⟨[], ⟨2⟩⟩ [] .nil .nat) fun (v : Nat) =>
        .call (.flow .message 0 [1] ⟨[], ⟨3⟩⟩ .nat (v + 1)) fun _ => .done ()) :
        Protocol plainModel Unit) := by
  intro follows
  have at_ : some (⟨.nat, (0 : Nat)⟩ : (τ : plain.Ty) × plainModel.Val τ) = some ⟨.nat, (1 : Nat)⟩ :=
    (follows.2 (0 : Nat) trivial).1
  cases at_

/-- The flows from the first role that the second gets, counted: the automaton whose state the
counting channel's state is to equal. -/
def countsFlows : Nat → (op : GOp plainModel) → (GSig plainModel).Reply op → Nat
  | n, .flow _ giver getters _ _ _, _ => if giver = 0 ∧ 1 ∈ getters then n + 1 else n
  | n, .given .., _ => n

theorem shown_has_one_flow :
    Process.Follows (fun _ _ => True) (fun (_ : Nat) _ => True) countsFlows (fun n _ => n = 1)
      (fun _ _ => True) 0 (Marked.plain plainModel shown) :=
  ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => rfl⟩⟩

/-- **A channel keeps an automaton, with a relation to the channel's state**
(`Process.Follows.under`): the counting channel's state is the automaton's count at every
effect, so `shown` under it returns with the count `1`. -/
theorem count_under_the_channel :
    Process.Follows (fun _ _ => True) (fun (_ : Unit) _ => True) (fun _ _ _ => ())
      (fun _ out => out.2 = 1) (fun _ _ => True) ()
      ((countOnProtocol 0 1).run (Marked.plain plainModel shown) 0) :=
  Process.Follows.mono (fun _ _ ok => ok) (fun _ _ ok => ok)
    (fun _ _ kept => by obtain ⟨_, same, one⟩ := kept; exact same ▸ one) (fun _ _ stop => stop)
    _ ()
    (Process.Follows.under (countOnProtocol 0 1) (fun counted _ state => counted = state)
      (fun op state counted _ _ same => by
        subst same
        cases op with
        | flow kind giver getters at_ τ x => exact ⟨trivial, fun _ _ => ⟨trivial, rfl⟩⟩
        | given kind owner hearers at_ ins payload τ => exact ⟨trivial, fun _ _ => ⟨trivial, rfl⟩⟩)
      (fun _ _ _ _ _ stop => stop) _ 0 0 () rfl shown_has_one_flow)

/-- A channel that asks each effect below as it is while its state is `true`, and stops
otherwise. -/
def whileTrue : Channel (GSig plainModel) (GSig plainModel) (List Role × Stop) Bool where
  clause
    | op, true => .call op fun reply => .done (reply, true)
    | _, false => .halt ([], .undefined)

/-- **A channel keeps what its clause keeps at one effect, with an invariant of its state**
(`Process.Each.underInv`): from the state `true`, which the clause keeps, `shown` under the
channel never stops. The clause's part holds only in a state of the invariant. -/
theorem never_stops_while_true :
    (whileTrue.run (Marked.plain plainModel shown) true).Each (fun _ _ => True)
      (fun _ => True) (fun _ => True) (fun _ => False) :=
  Process.Each.mono (fun _ _ ok => ok) (fun _ ok => ok) (fun _ _ => trivial) (fun _ stop => stop)
    (Process.Each.underInv whileTrue (· = true)
      (fun op s _ kept => by subst kept; exact ⟨trivial, fun _ _ => ⟨trivial, rfl⟩⟩)
      (Marked.plain plainModel shown) true rfl
      (Process.Each.mono (fun _ _ ok => ok) (fun _ _ => trivial) (fun _ ok => ok)
        (fun _ stop => (stop : False).elim)
        (show (Marked.plain plainModel shown).Each (fun _ _ => True) fromFirst (fun _ => True)
          (fun _ => False) from ⟨trivial, fun _ _ => ⟨rfl, fun _ _ => trivial⟩⟩)))

/-- Control: from a state outside the invariant the channel stops at the first effect. -/
theorem stops_from_false :
    ¬ (whileTrue.run (Marked.plain plainModel shown) false).Each (fun _ _ => True)
      (fun _ => True) (fun _ => True) (fun _ => False) :=
  fun each => each

/-- Among the events of a process with marks, every flow is given by the first role. -/
def fromFirstMarked : MarkedOp plainModel → Prop
  | .event op => fromFirst op
  | _ => True

theorem shown_fromFirstMarked :
    shown.Each (fun _ _ => True) fromFirstMarked (fun _ => True) (fun _ => True) :=
  ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨rfl, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩

/-- A numbering's clause keeps it at one effect: it asks below the effect that it was asked, a
private coin at most under a frame, or nothing. -/
theorem numbering_keeps (site : Site) (owner : Role) (ν : Occurrence → Nat) :
    ∀ op s, fromFirstMarked op →
      ((Numbering.onProtocol plainModel site owner ν).clause op s).Each (fun _ _ => True)
        fromFirstMarked (fun _ => True) (fun _ => True) := by
  intro op s here
  cases op with
  | event op =>
      cases op with
      | flow kind giver getters at_ τ x => cases s <;> exact ⟨here, fun _ _ => trivial⟩
      | given kind o hearers at_ ins payload τ =>
          cases kind <;> cases hearers <;> cases s <;> exact ⟨trivial, fun _ _ => trivial⟩
  | «begin» o at_ =>
      cases s with
      | none =>
          simp only [Numbering.onProtocol]
          split
          · trivial
          · exact ⟨trivial, fun _ _ => trivial⟩
      | some i => exact ⟨trivial, fun _ _ => trivial⟩
  | settle o at_ =>
      cases s with
      | none => exact ⟨trivial, fun _ _ => trivial⟩
      | some i =>
          simp only [Numbering.onProtocol]
          split
          · trivial
          · exact ⟨trivial, fun _ _ => trivial⟩

/-- **At each event of the protocol at a numbering**: what holds at each event of the process
with marks is kept by the numbering's channel and by the resolution as written. -/
theorem flows_at_numbering (ν : Occurrence → Nat) :
    (Marked.atAttempts plainModel shownSite 0 ν shown).Each (fun _ _ => True) fromFirst
      (fun _ => True) (fun _ => True) :=
  Marked.plain_each (permittedM := fun _ _ => True) (hereM := fromFirstMarked)
    (fun _ here => here) (fun _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) _
    (Process.Each.map Prod.fst
      (Process.Each.under _ (numbering_keeps shownSite 0 ν) shown Option.none
        shown_fromFirstMarked))

/-! ## Whom a protocol's line blames -/

/-- A line of the protocol that stops at every effect and names no role. -/
def stopsNamingNobody :
    Channel (MarkedSig plainModel) (MarkedSig plainModel) (List Role × Stop) Unit where
  clause _ _ := .halt ([], .undefined)

/-- **The law of a pair of channels does not refuse it**, for any role and any line of the
role: the relation asks nothing of a role that a stop does not name. -/
theorem nobody_projects (me : Role) (R : Channel (RSig plainModel) (RSig plainModel) Stop Unit) :
    Projects plainModel me (fun _ : Unit => ()) stopsNamingNobody R where
  gave := fun _ _ _ => .stopsElsewhere List.not_mem_nil
  got := fun _ _ _ _ => .stopsElsewhere List.not_mem_nil
  passed := fun _ _ _ _ => .stopsElsewhere List.not_mem_nil
  owned := fun _ => .stopsElsewhere List.not_mem_nil
  heard := fun _ _ _ => .stopsElsewhere List.not_mem_nil
  unheard := fun _ _ _ => .stopsElsewhere List.not_mem_nil
  begun := fun _ _ => .stopsElsewhere List.not_mem_nil
  begunElsewhere := fun _ _ _ => .stopsElsewhere List.not_mem_nil
  settled := fun _ _ => .stopsElsewhere List.not_mem_nil
  settledElsewhere := fun _ _ _ => .stopsElsewhere List.not_mem_nil

/-- **Asking that a protocol's line blame a role refuses it** (`Channel.Blames`). -/
theorem nobody_refused (roles : List Role) : ¬ stopsNamingNobody.Blames roles :=
  fun blames => (blames (.settle 0 ⟨[], ⟨1⟩⟩) ()).1 rfl

end Zkc.Core.ChannelsTests
