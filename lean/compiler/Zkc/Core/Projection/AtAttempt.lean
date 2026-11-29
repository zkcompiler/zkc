module

public import Zkc.Core.Projection.Theorem

@[expose] public section

/-!
The protocol and a role at numbered attempts.

A retry runs the body of an attempt again, each time at the next number, with the owner's
private coins of the body under the frame of the attempt, so that a coin asked again is asked
at another occurrence (`retryOf` in `World/Stack.lean`). The attempt at one site may begin more
than once in a run, at different occurrences: once in each iteration of a loop around it. A
numbering `ν` gives the number of the attempt that begins at each occurrence.

`atAttempts site ν` is a role's process with every attempt at `site` run once: the attempt that
begins at the occurrence `a` has the number `ν a` in place of the beginning's reply, and up to
the end of its body the role's private coins are under the frame of that number; what follows
the end is treated alike. `Marked.atAttempts site owner ν` is the protocol at the same
numbering of the attempts of `owner` at `site`; every other mark is resolved as the protocol as
written does. With no condition on the processes, the owner's process at the numbering is a
projection of the protocol at the numbering (`MProj.atAttempts`), and every other role's process
is a projection of it as it is (`MProj.atAttemptsOther`). For a typed program both follow from
the projection theorem with marks (`projectionAt`, `projectionAtOther`).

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

/-- **A role's process at a numbering of its attempts at `site`.** `inside` is the number of
the attempt whose body is being run, and `none` outside one. Outside, a beginning at the site
is answered by its number and its body follows; a beginning elsewhere stays. Inside the body
of the number `i`, a private coin of the role is under the frame of the attempt `i`; the end at
the site closes the body, and any other effect stays, a beginning included. -/
def atAttempts (site : Site) (ν : Occurrence → Nat) {A : Type} :
    Option Nat → Program M A → Program M A
  | _, .done a => .done a
  | _, .halt why => .halt why
  | none, .call (.begin at_) c =>
      if at_.site = site then atAttempts site ν (some (ν at_)) (c (ν at_))
      else .call (.begin at_) fun n => atAttempts site ν none (c n)
  | none, .call op c => .call op fun x => atAttempts site ν none (c x)
  | some i, .call (.settle at_) c =>
      if at_.site = site then atAttempts site ν none (c ())
      else .call (.settle at_) fun u => atAttempts site ν (some i) (c u)
  | some i, .call (.own (.coin law) [] at_ ins payload τ) c =>
      .call (.own (.coin law) [] (at_.under (.attempt site.key i)) ins payload τ) fun v =>
        atAttempts site ν (some i) (c v)
  | some i, .call op c => .call op fun x => atAttempts site ν (some i) (c x)

/-- **The protocol at a numbering of the attempts of `owner` at `site`.** Outside an attempt, a
beginning of the owner at the site is resolved at its number; inside the body of the number
`i`, a private coin of the owner is under the frame of the attempt `i`, and the owner's end at
the site closes the body. Every other mark is resolved as the protocol as written does: a
beginning at the number `0`, an end by nothing. -/
def Marked.atAttempts (site : Site) (owner : Role) (ν : Occurrence → Nat) {A : Type} :
    Option Nat → Marked M A → Protocol M A
  | _, .done a => .done a
  | _, .halt why => .halt why
  | none, .call (.event op) k => .call op fun x => Marked.atAttempts site owner ν none (k x)
  | none, .call (.begin o at_) k =>
      if o = owner ∧ at_.site = site then
        Marked.atAttempts site owner ν (some (ν at_)) (k (ν at_))
      else Marked.atAttempts site owner ν none (k 0)
  | none, .call (.settle _ _) k => Marked.atAttempts site owner ν none (k ())
  | some i, .call (.event (.given (.coin law) o [] at_ ins payload τ)) k =>
      .call (.given (.coin law) o []
          (if o = owner then at_.under (.attempt site.key i) else at_) ins payload τ)
        fun v => Marked.atAttempts site owner ν (some i) (k v)
  | some i, .call (.event op) k =>
      .call op fun x => Marked.atAttempts site owner ν (some i) (k x)
  | some i, .call (.begin _ _) k => Marked.atAttempts site owner ν (some i) (k 0)
  | some i, .call (.settle o at_) k =>
      if o = owner ∧ at_.site = site then Marked.atAttempts site owner ν none (k ())
      else Marked.atAttempts site owner ν (some i) (k ())

/-! ## The projections -/

section
variable {r : Role} {A B : Type} {post : A → B → Prop}

/-- Inside a body, a given event that the owner does not own is as it is. -/
theorem Marked.atAttempts_given_other (site : Site) (owner : Role) (ν : Occurrence → Nat)
    (i : Nat) {kind : GivenKind V} {o : Role} {hearers : List Role} {at_ : Occurrence}
    {ins : List V.Ty} {payload : HList M.Val ins} {τ : V.Ty} (k : M.Val τ → Marked M A)
    (other : o ≠ owner) :
    Marked.atAttempts M site owner ν (some i)
        (.call (.event (.given kind o hearers at_ ins payload τ)) k) =
      .call (.given kind o hearers at_ ins payload τ) fun v =>
        Marked.atAttempts M site owner ν (some i) (k v) := by
  cases kind with
  | request service => rfl
  | coin law =>
      cases hearers with
      | cons first rest => rfl
      | nil =>
          simp only [Marked.atAttempts]
          rw [ite_eq_right_of_eq_false _ _ (eq_false other)]

/-- **The owner's process at a numbering of its attempts is a projection of the protocol at
that numbering**, with no condition on either process; inside a body and outside one. -/
theorem MProj.atAttempts (site : Site) (ν : Occurrence → Nat) {p : Marked M A}
    {q : Program M B} (h : MProj M r post p q) (inside : Option Nat) :
    Proj M r post (Marked.atAttempts M site r ν inside p) (atAttempts M site ν inside q) := by
  induction h generalizing inside with
  | done hp => cases inside <;> exact .done hp
  | stopsHere mem => cases inside <;> exact .stopsHere mem
  | stopsElsewhere out => cases inside <;> exact .stopsElsewhere out
  | gave hr _ ih => cases inside <;> exact .gave hr (ih _)
  | got hg hm _ ih => cases inside <;> exact .got hg hm (ih _)
  | passed hg hm _ ih => cases inside <;> exact .passed hg hm (ih _)
  | @owned kind hearers at_ ins payload τ k k' _ ih =>
      cases inside with
      | none => exact .owned fun v => ih v _
      | some i =>
          cases kind with
          | request service => exact .owned fun v => ih v _
          | coin law =>
              cases hearers with
              | cons first rest => exact .owned fun v => ih v _
              | nil =>
                  simp only [Marked.atAttempts, Zkc.Core.atAttempts]
                  rw [ite_eq_left_of_eq_true _ _ (eq_self r)]
                  exact .owned fun v => ih v _
  | @heard kind owner hearers at_ ins payload τ k k' ho hm _ ih =>
      cases inside with
      | none => exact .heard ho hm fun v => ih v _
      | some i =>
          rw [Marked.atAttempts_given_other M site r ν i k ho]
          exact .heard ho hm fun v => ih v _
  | @unheard kind owner hearers at_ ins payload τ k q ho hm _ ih =>
      cases inside with
      | none => exact .unheard ho hm fun v => ih v _
      | some i =>
          rw [Marked.atAttempts_given_other M site r ν i k ho]
          exact .unheard ho hm fun v => ih v _
  | @begun at_ k k' _ ih =>
      cases inside with
      | none =>
          by_cases here : at_.site = site
          · simp only [Marked.atAttempts, here, and_self, ite_true, Zkc.Core.atAttempts]
            exact ih _ _
          · simp only [Marked.atAttempts, here, and_false, ite_false, Zkc.Core.atAttempts]
            exact .begins (ih 0 _)
      | some i => exact .begins (ih 0 _)
  | @begunElsewhere owner at_ k q ne _ ih =>
      cases inside with
      | none =>
          simp only [Marked.atAttempts, ne, false_and, ite_false]
          exact ih 0 _
      | some i => exact ih 0 _
  | @settled at_ k k' _ ih =>
      cases inside with
      | none => exact .settles (ih _)
      | some i =>
          by_cases here : at_.site = site
          · simp only [Marked.atAttempts, here, and_self, ite_true, Zkc.Core.atAttempts]
            exact ih _
          · simp only [Marked.atAttempts, here, and_false, ite_false, Zkc.Core.atAttempts]
            exact .settles (ih _)
  | @settledElsewhere owner at_ k q ne _ ih =>
      cases inside with
      | none => exact ih _
      | some i =>
          simp only [Marked.atAttempts, ne, false_and, ite_false]
          exact ih _

/-- **Every other role's process is a projection of the protocol at a numbering of the owner's
attempts, as it is**: the numbers and the frames are the owner's. -/
theorem MProj.atAttemptsOther (site : Site) {owner : Role} (ν : Occurrence → Nat)
    (other : r ≠ owner) {p : Marked M A} {q : Program M B} (h : MProj M r post p q)
    (inside : Option Nat) :
    Proj M r post (Marked.atAttempts M site owner ν inside p) q := by
  induction h generalizing inside with
  | done hp => cases inside <;> exact .done hp
  | stopsHere mem => cases inside <;> exact .stopsHere mem
  | stopsElsewhere out => cases inside <;> exact .stopsElsewhere out
  | gave hr _ ih => cases inside <;> exact .gave hr (ih _)
  | got hg hm _ ih => cases inside <;> exact .got hg hm (ih _)
  | passed hg hm _ ih => cases inside <;> exact .passed hg hm (ih _)
  | @owned kind hearers at_ ins payload τ k k' _ ih =>
      cases inside with
      | none => exact .owned fun v => ih v _
      | some i =>
          rw [Marked.atAttempts_given_other M site owner ν i k other]
          exact .owned fun v => ih v _
  | @heard kind o hearers at_ ins payload τ k k' ho hm _ ih =>
      cases inside with
      | none => exact .heard ho hm fun v => ih v _
      | some i =>
          cases hearers with
          | nil => cases hm
          | cons first rest =>
              cases kind with
              | request service => exact .heard ho hm fun v => ih v _
              | coin law => exact .heard ho hm fun v => ih v _
  | @unheard kind o hearers at_ ins payload τ k q ho hm _ ih =>
      cases inside with
      | none => exact .unheard ho hm fun v => ih v _
      | some i =>
          cases kind with
          | request service => exact .unheard ho hm fun v => ih v _
          | coin law =>
              cases hearers with
              | cons first rest => exact .unheard ho hm fun v => ih v _
              | nil =>
                  simp only [Marked.atAttempts]
                  exact .unheard ho hm fun v => ih v _
  | @begun at_ k k' _ ih =>
      cases inside with
      | none =>
          simp only [Marked.atAttempts, other, false_and, ite_false]
          exact .begins (ih 0 _)
      | some i => exact .begins (ih 0 _)
  | @begunElsewhere o at_ k q ne _ ih =>
      cases inside with
      | none =>
          by_cases starts : o = owner ∧ at_.site = site
          · simp only [Marked.atAttempts, starts, and_self, ite_true]
            exact ih _ _
          · simp only [Marked.atAttempts, starts, ite_false]
            exact ih 0 _
      | some i => exact ih 0 _
  | @settled at_ k k' _ ih =>
      cases inside with
      | none => exact .settles (ih _)
      | some i =>
          simp only [Marked.atAttempts, other, false_and, ite_false]
          exact .settles (ih _)
  | @settledElsewhere o at_ k q ne _ ih =>
      cases inside with
      | none => exact ih _
      | some i =>
          by_cases ends : o = owner ∧ at_.site = site
          · simp only [Marked.atAttempts, ends, and_self, ite_true]
            exact ih _
          · simp only [Marked.atAttempts, ends, ite_false]
            exact ih _

end

/-! ## For a typed program -/

/-- **The owner's process of a typed protocol, at a numbering of its attempts at `site`, is a
projection of the protocol at that numbering**: the projection theorem with marks, then the
marks of those attempts resolved. -/
theorem projectionAt (p : Typed V) {hdr : ProtocolHeader V} (x : Member p.headers.protocols hdr)
    (site : Site) (owner : Role) (ν : Occurrence → Nat) (path : List Frame)
    (ins : HList (LVal M) hdr.ins) :
    Proj M owner (fun out mine => mine = hideAll M owner out)
      (Marked.atAttempts M site owner ν none (protocolMarked M p x path ins))
      (atAttempts M site ν none (roleMeaning M p x owner path (hideAll M owner ins))) :=
  MProj.atAttempts M site ν (projectionMarked M p x owner path ins) none

/-- **Every other role of a typed protocol is a projection of the protocol at a numbering of
the owner's attempts.** -/
theorem projectionAtOther (p : Typed V) {hdr : ProtocolHeader V}
    (x : Member p.headers.protocols hdr) (site : Site) {owner r : Role} (other : r ≠ owner)
    (ν : Occurrence → Nat) (path : List Frame) (ins : HList (LVal M) hdr.ins) :
    Proj M r (fun out mine => mine = hideAll M r out)
      (Marked.atAttempts M site owner ν none (protocolMarked M p x path ins))
      (roleMeaning M p x r path (hideAll M r ins)) :=
  MProj.atAttemptsOther M site ν other (projectionMarked M p x r path ins) none

end

end Zkc.Core
