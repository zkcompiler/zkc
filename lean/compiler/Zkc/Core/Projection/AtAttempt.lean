module

public import Zkc.Core.Projection.TheoremMarked

@[expose] public section

/-!
The protocol and a role at one attempt.

A deployment that retries the attempt of `owner` at `site` runs the owner's process once for
each attempt: `once site j` is attempt `j`, with the number `j` in place of the beginning's
reply and the owner's private coins of the body under the attempt's frame, so that a coin asked
again in a later attempt is asked at another occurrence.

`Marked.atAttempt site owner j` is the protocol at that attempt: the marks of that attempt are
resolved at the number `j`, with the owner's private coins of its body under the same frame;
every other mark is resolved as the protocol as written does. With no condition on the
processes, the owner's attempt `j` is a projection of it (`MProj.atAttempt`) and every other
role's process is a projection of it as it is (`MProj.atAttemptOther`). For a typed program
both follow from the projection theorem with marks (`projectionAt`, `projectionAtOther`).
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

/-! ## A role's attempt -/

/-- The body of attempt `j` of a role's process: its private coins under the attempt's frame,
its stops marked `true`; at the end of the body of the attempt at `site`, the rest as it is,
its stops marked `false`. -/
def onceBody (site : Site) (key : Key) (j : Nat) {A : Type} :
    Program M A → Process (RSig M) (Bool × Stop) A
  | .done a => .done a
  | .halt why => .halt (true, why)
  | .call (.settle at_) c =>
      if at_.site = site then (c ()).mapHalt fun why => (false, why)
      else .call (.settle at_) fun u => onceBody site key j (c u)
  | .call (.own (.coin law) [] at_ ins payload τ) c =>
      .call (.own (.coin law) [] (at_.under (.attempt key j)) ins payload τ) fun v =>
        onceBody site key j (c v)
  | .call op c => .call op fun x => onceBody site key j (c x)

/-- Attempt `j` of a role's process: the attempt at `site` is run once, with the number `j`. A
stop inside its body is marked `true`, any other `false`. -/
def onceAttempt (site : Site) (j : Nat) {A : Type} :
    Program M A → Process (RSig M) (Bool × Stop) A
  | .done a => .done a
  | .halt why => .halt (false, why)
  | .call (.begin at_) c =>
      if at_.site = site then onceBody M site at_.key j (c j)
      else .call (.begin at_) fun n => onceAttempt site j (c n)
  | .call op c => .call op fun x => onceAttempt site j (c x)

/-- Attempt `j` of a role's process, as a role's process. -/
def once (site : Site) (j : Nat) {A : Type} (p : Program M A) : Program M A :=
  (onceAttempt M site j p).mapHalt Prod.snd

/-! ## The protocol at an attempt -/

/-- Inside the body of the owner's attempt `j` at `site`: the owner's private coins under the
attempt's frame, up to the owner's end of that attempt; after it, every mark as the protocol as
written does. -/
def Marked.inBody (site : Site) (owner : Role) (key : Key) (j : Nat) {A : Type} :
    Marked M A → Protocol M A
  | .done a => .done a
  | .halt why => .halt why
  | .call (.event (.given (.coin law) o [] at_ ins payload τ)) k =>
      .call (.given (.coin law) o []
          (if o = owner then at_.under (.attempt key j) else at_) ins payload τ)
        fun v => Marked.inBody site owner key j (k v)
  | .call (.event op) k => .call op fun x => Marked.inBody site owner key j (k x)
  | .call (.begin _ _) k => Marked.inBody site owner key j (k 0)
  | .call (.settle o at_) k =>
      if o = owner ∧ at_.site = site then Marked.plain M (k ())
      else Marked.inBody site owner key j (k ())

/-- **The protocol at the attempt `j` of `owner` at `site`**: that attempt begins at the number
`j`; every other mark is resolved as the protocol as written does. -/
def Marked.atAttempt (site : Site) (owner : Role) (j : Nat) {A : Type} :
    Marked M A → Protocol M A
  | .done a => .done a
  | .halt why => .halt why
  | .call (.event op) k => .call op fun x => Marked.atAttempt site owner j (k x)
  | .call (.begin o at_) k =>
      if o = owner ∧ at_.site = site then Marked.inBody M site owner at_.key j (k j)
      else Marked.atAttempt site owner j (k 0)
  | .call (.settle _ _) k => Marked.atAttempt site owner j (k ())

/-! ## The projections -/

section
variable {r : Role} {A B : Type} {post : A → B → Prop}

theorem mapHalt_snd_false {H : Type} :
    ∀ p : Process (RSig M) H B,
      (p.mapHalt fun why => ((false, why) : Bool × H)).mapHalt Prod.snd = p
  | .done _ => rfl
  | .halt _ => rfl
  | .call op k => by
      simp only [Process.mapHalt]
      exact congrArg _ (funext fun x => mapHalt_snd_false (k x))

/-- Inside the body, a given event that the owner does not own is as it is. -/
theorem Marked.inBody_given_other (site : Site) (owner : Role) (key : Key) (j : Nat)
    {kind : GivenKind V} {o : Role} {hearers : List Role} {at_ : Occurrence} {ins : List V.Ty}
    {payload : HList M.Val ins} {τ : V.Ty} (k : M.Val τ → Marked M A) (other : o ≠ owner) :
    Marked.inBody M site owner key j (.call (.event (.given kind o hearers at_ ins payload τ)) k) =
      .call (.given kind o hearers at_ ins payload τ) fun v =>
        Marked.inBody M site owner key j (k v) := by
  cases kind with
  | request service => rfl
  | coin law =>
      cases hearers with
      | cons first rest => rfl
      | nil =>
          simp only [Marked.inBody]
          rw [ite_eq_right_of_eq_false _ _ (eq_false other)]

/-- The owner's body of the attempt `j` is a projection of the protocol inside that body. -/
theorem MProj.inBody (site : Site) (key : Key) (j : Nat) {p : Marked M A} {q : Program M B}
    (h : MProj M r post p q) :
    Proj M r post (Marked.inBody M site r key j p) ((onceBody M site key j q).mapHalt Prod.snd) := by
  induction h with
  | done hp => exact .done hp
  | stopsHere mem => exact .stopsHere mem
  | stopsElsewhere out => exact .stopsElsewhere out
  | gave hr _ ih => exact .gave hr ih
  | got hg hm _ ih => exact .got hg hm ih
  | passed hg hm _ ih => exact .passed hg hm ih
  | @owned kind hearers at_ ins payload τ k k' _ ih =>
      cases kind with
      | request service => exact .owned ih
      | coin law =>
          cases hearers with
          | cons first rest => exact .owned ih
          | nil =>
              simp only [Marked.inBody, onceBody, Process.mapHalt]
              rw [ite_eq_left_of_eq_true _ _ (eq_self r)]
              exact .owned ih
  | @heard kind owner hearers at_ ins payload τ k k' ho hm _ ih =>
      rw [Marked.inBody_given_other M site r key j k ho]
      exact .heard ho hm ih
  | @unheard kind owner hearers at_ ins payload τ k q ho hm _ ih =>
      rw [Marked.inBody_given_other M site r key j k ho]
      exact .unheard ho hm ih
  | begun _ ih => exact .begins (ih 0)
  | begunElsewhere _ _ ih => exact ih 0
  | @settled at_ k k' rest ih =>
      by_cases here : at_.site = site
      · simp only [Marked.inBody, here, and_self, ite_true, onceBody, mapHalt_snd_false]
        exact MProj.plain M rest
      · simp only [Marked.inBody, here, and_false, ite_false, onceBody, Process.mapHalt]
        exact .settles ih
  | @settledElsewhere owner at_ k q ne _ ih =>
      simp only [Marked.inBody, ne, false_and, ite_false]
      exact ih

/-- **The owner's attempt `j` is a projection of the protocol at the attempt `j`**, with no
condition on either process. -/
theorem MProj.atAttempt (site : Site) (j : Nat) {p : Marked M A} {q : Program M B}
    (h : MProj M r post p q) :
    Proj M r post (Marked.atAttempt M site r j p) (once M site j q) := by
  induction h with
  | done hp => exact .done hp
  | stopsHere mem => exact .stopsHere mem
  | stopsElsewhere out => exact .stopsElsewhere out
  | gave hr _ ih => exact .gave hr ih
  | got hg hm _ ih => exact .got hg hm ih
  | passed hg hm _ ih => exact .passed hg hm ih
  | owned _ ih => exact .owned ih
  | heard ho hm _ ih => exact .heard ho hm ih
  | unheard ho hm _ ih => exact .unheard ho hm ih
  | @begun at_ k k' body_ ih =>
      by_cases here : at_.site = site
      · simp only [Marked.atAttempt, here, and_self, ite_true, once, onceAttempt]
        exact MProj.inBody M site at_.key j (body_ j)
      · simp only [Marked.atAttempt, here, and_false, ite_false, once, onceAttempt,
          Process.mapHalt]
        exact .begins (ih 0)
  | @begunElsewhere owner at_ k q ne _ ih =>
      simp only [Marked.atAttempt, ne, false_and, ite_false]
      exact ih 0
  | settled _ ih => exact .settles ih
  | settledElsewhere _ _ ih => exact ih

/-- Another role's process is a projection of the protocol inside the owner's body, as it is. -/
theorem MProj.inBodyOther (site : Site) {owner : Role} (key : Key) (j : Nat) (other : r ≠ owner)
    {p : Marked M A} {q : Program M B} (h : MProj M r post p q) :
    Proj M r post (Marked.inBody M site owner key j p) q := by
  induction h with
  | done hp => exact .done hp
  | stopsHere mem => exact .stopsHere mem
  | stopsElsewhere out => exact .stopsElsewhere out
  | gave hr _ ih => exact .gave hr ih
  | got hg hm _ ih => exact .got hg hm ih
  | passed hg hm _ ih => exact .passed hg hm ih
  | @owned kind hearers at_ ins payload τ k k' _ ih =>
      rw [Marked.inBody_given_other M site owner key j k other]
      exact .owned ih
  | @heard kind o hearers at_ ins payload τ k k' ho hm _ ih =>
      cases hearers with
      | nil => cases hm
      | cons first rest =>
          cases kind with
          | request service => exact .heard ho hm ih
          | coin law => exact .heard ho hm ih
  | @unheard kind o hearers at_ ins payload τ k q ho hm _ ih =>
      cases kind with
      | request service => exact .unheard ho hm ih
      | coin law =>
          cases hearers with
          | cons first rest => exact .unheard ho hm ih
          | nil =>
              simp only [Marked.inBody]
              exact .unheard ho hm ih
  | begun _ ih => exact .begins (ih 0)
  | begunElsewhere _ _ ih => exact ih 0
  | @settled at_ k k' _ ih =>
      simp only [Marked.inBody, other, false_and, ite_false]
      exact .settles ih
  | @settledElsewhere o at_ k q ne rest ih =>
      by_cases ends : o = owner ∧ at_.site = site
      · simp only [Marked.inBody, ends, and_self, ite_true]
        exact MProj.plain M rest
      · simp only [Marked.inBody, ends, ite_false]
        exact ih

/-- **Every other role's process is a projection of the protocol at the attempt `j`, as it
is**: the number and the frame are the owner's. -/
theorem MProj.atAttemptOther (site : Site) {owner : Role} (j : Nat) (other : r ≠ owner)
    {p : Marked M A} {q : Program M B} (h : MProj M r post p q) :
    Proj M r post (Marked.atAttempt M site owner j p) q := by
  induction h with
  | done hp => exact .done hp
  | stopsHere mem => exact .stopsHere mem
  | stopsElsewhere out => exact .stopsElsewhere out
  | gave hr _ ih => exact .gave hr ih
  | got hg hm _ ih => exact .got hg hm ih
  | passed hg hm _ ih => exact .passed hg hm ih
  | owned _ ih => exact .owned ih
  | heard ho hm _ ih => exact .heard ho hm ih
  | unheard ho hm _ ih => exact .unheard ho hm ih
  | @begun at_ k k' _ ih =>
      simp only [Marked.atAttempt, other, false_and, ite_false]
      exact .begins (ih 0)
  | @begunElsewhere o at_ k q ne rest ih =>
      by_cases starts : o = owner ∧ at_.site = site
      · simp only [Marked.atAttempt, starts, and_self, ite_true]
        exact MProj.inBodyOther M site at_.key j other (rest j)
      · simp only [Marked.atAttempt, starts, ite_false]
        exact ih 0
  | settled _ ih => exact .settles ih
  | settledElsewhere _ _ ih => exact ih

end

/-! ## For a typed program -/

/-- **The owner's attempt `j` of a typed protocol is a projection of the protocol at the
attempt `j`**: the projection theorem with marks, then the marks of that attempt resolved. -/
theorem projectionAt (p : Typed V) {hdr : ProtocolHeader V} (x : Member p.headers.protocols hdr)
    (site : Site) (owner : Role) (j : Nat) (path : List Frame) (ins : HList (LVal M) hdr.ins) :
    Proj M owner (fun out mine => mine = hideAll M owner out)
      (Marked.atAttempt M site owner j (protocolMarked M p x path ins))
      (once M site j (roleMeaning M p x owner path (hideAll M owner ins))) :=
  MProj.atAttempt M site j (projectionMarked M p x owner path ins)

/-- **Every other role of a typed protocol is a projection of the protocol at the attempt
`j`.** -/
theorem projectionAtOther (p : Typed V) {hdr : ProtocolHeader V}
    (x : Member p.headers.protocols hdr) (site : Site) {owner r : Role} (other : r ≠ owner)
    (j : Nat) (path : List Frame) (ins : HList (LVal M) hdr.ins) :
    Proj M r (fun out mine => mine = hideAll M r out)
      (Marked.atAttempt M site owner j (protocolMarked M p x path ins))
      (roleMeaning M p x r path (hideAll M r ins)) :=
  MProj.atAttemptOther M site j other (projectionMarked M p x r path ins)

end

end Zkc.Core
