module

public import Zkc.Core.Meaning.Marked
public import Zkc.Core.Projection.Proj

@[expose] public section

/-!
`MProj`, the relation of a role's process to a protocol's marked process, and its lemmas.

It is `Proj` with the marks of an attempt related: the owner's beginning to the protocol's at
every number, the owner's end to the protocol's; a role that does not own the attempt takes no
part in either mark. Its lemmas: sequencing (`MProj.bind`, `MProj.map`), weakening
(`MProj.mono`), iteration (`MProj.iterate`), a role map (`MProj.mapRoles`), and a role that
takes no part: in a computation by others (`MProj.liftOut`), in a callee in which it plays no
role (`MProj.unmapped`), in a loop whose iterations it takes no part in
(`MProj.iterate_quiet`). `MProj.plain`: resolved as the protocol as written does, the relation
with marks is `Proj`.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

/-- The process of a role is a projection of the marked process of the protocol: as `Proj` at
each event; at the beginning of an attempt that the role owns both continue at every number,
and at the end of its body both continue; at a mark of an attempt that the role does not own
the role does nothing, whatever the number. -/
inductive MProj (r : Role) {A B : Type} (post : A → B → Prop) :
    Marked M A → Program M B → Prop where
  | done {a b} : post a b → MProj r post (.done a) (.done b)
  | stopsHere {who why} : r ∈ who → MProj r post (.halt (who, why)) (.halt why)
  | stopsElsewhere {who why q} : r ∉ who → MProj r post (.halt (who, why)) q
  | gave {kind getters at_ τ x} {k : Unit → Marked M A} {k' : Unit → Program M B} :
      r ∉ getters → MProj r post (k ()) (k' ()) →
      MProj r post (.call (.event (.flow kind r getters at_ τ x)) k)
        (.call (.give kind getters at_ τ x) k')
  | got {kind giver getters at_ τ x} {k : Unit → Marked M A} {k' : M.Val τ → Program M B} :
      giver ≠ r → r ∈ getters → MProj r post (k ()) (k' x) →
      MProj r post (.call (.event (.flow kind giver getters at_ τ x)) k)
        (.call (.get kind giver at_ τ) k')
  | passed {kind giver getters at_ τ x} {k : Unit → Marked M A} {q} :
      giver ≠ r → r ∉ getters → MProj r post (k ()) q →
      MProj r post (.call (.event (.flow kind giver getters at_ τ x)) k) q
  | owned {kind hearers at_ ins payload τ} {k : M.Val τ → Marked M A}
      {k' : M.Val τ → Program M B} :
      (∀ v, MProj r post (k v) (k' v)) →
      MProj r post (.call (.event (.given kind r hearers at_ ins payload τ)) k)
        (.call (.own kind hearers at_ ins payload τ) k')
  | heard {kind owner hearers at_ ins payload τ} {k : M.Val τ → Marked M A}
      {k' : M.Val τ → Program M B} :
      owner ≠ r → r ∈ hearers → (∀ v, MProj r post (k v) (k' v)) →
      MProj r post (.call (.event (.given kind owner hearers at_ ins payload τ)) k)
        (.call (.hear kind owner at_ τ) k')
  | unheard {kind owner hearers at_ ins payload τ} {k : M.Val τ → Marked M A} {q} :
      owner ≠ r → r ∉ hearers → (∀ v, MProj r post (k v) q) →
      MProj r post (.call (.event (.given kind owner hearers at_ ins payload τ)) k) q
  | begun {at_} {k : Nat → Marked M A} {k' : Nat → Program M B} :
      (∀ n, MProj r post (k n) (k' n)) →
      MProj r post (.call (.begin r at_) k) (.call (.begin at_) k')
  | begunElsewhere {owner at_} {k : Nat → Marked M A} {q} :
      owner ≠ r → (∀ n, MProj r post (k n) q) → MProj r post (.call (.begin owner at_) k) q
  | settled {at_} {k : Unit → Marked M A} {k' : Unit → Program M B} :
      MProj r post (k ()) (k' ()) →
      MProj r post (.call (.settle r at_) k) (.call (.settle at_) k')
  | settledElsewhere {owner at_} {k : Unit → Marked M A} {q} :
      owner ≠ r → MProj r post (k ()) q → MProj r post (.call (.settle owner at_) k) q

/-- **Resolved as the protocol as written does, the relation with marks is `Proj`.** -/
theorem MProj.plain {r : Role} {A B : Type} {post : A → B → Prop} {p : Marked M A}
    {q : Program M B} (h : MProj M r post p q) : Proj M r post (Marked.plain M p) q := by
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
  | begun _ ih => exact .begins (ih 0)
  | begunElsewhere _ _ ih => exact ih 0
  | settled _ ih => exact .settles ih
  | settledElsewhere _ _ ih => exact ih

theorem MProj.bind {r : Role} {A B A' B' : Type} {post : A → B → Prop} {post' : A' → B' → Prop}
    {p : Marked M A} {q : Program M B} {f : A → Marked M A'} {g : B → Program M B'}
    (h : MProj M r post p q) (hk : ∀ a b, post a b → MProj M r post' (f a) (g b)) :
    MProj M r post' (p.bind f) (q.bind g) := by
  induction h with
  | done hp => exact hk _ _ hp
  | stopsHere mem => exact .stopsHere mem
  | stopsElsewhere out => exact .stopsElsewhere out
  | gave hr _ ih => exact .gave hr ih
  | got hg hm _ ih => exact .got hg hm ih
  | passed hg hm _ ih => exact .passed hg hm ih
  | owned _ ih => exact .owned ih
  | heard ho hm _ ih => exact .heard ho hm ih
  | unheard ho hm _ ih => exact .unheard ho hm ih
  | begun _ ih => exact .begun ih
  | begunElsewhere out _ ih => exact .begunElsewhere out ih
  | settled _ ih => exact .settled ih
  | settledElsewhere out _ ih => exact .settledElsewhere out ih

theorem MProj.mono {r : Role} {A B : Type} {post post' : A → B → Prop} {p : Marked M A}
    {q : Program M B} (h : MProj M r post p q) (hw : ∀ a b, post a b → post' a b) :
    MProj M r post' p q := by
  induction h with
  | done hp => exact .done (hw _ _ hp)
  | stopsHere mem => exact .stopsHere mem
  | stopsElsewhere out => exact .stopsElsewhere out
  | gave hr _ ih => exact .gave hr ih
  | got hg hm _ ih => exact .got hg hm ih
  | passed hg hm _ ih => exact .passed hg hm ih
  | owned _ ih => exact .owned ih
  | heard ho hm _ ih => exact .heard ho hm ih
  | unheard ho hm _ ih => exact .unheard ho hm ih
  | begun _ ih => exact .begun ih
  | begunElsewhere out _ ih => exact .begunElsewhere out ih
  | settled _ ih => exact .settled ih
  | settledElsewhere out _ ih => exact .settledElsewhere out ih

theorem MProj.map {r : Role} {A B A' B' : Type} {post : A → B → Prop} {post' : A' → B' → Prop}
    {p : Marked M A} {q : Program M B} {f : A → A'} {g : B → B'} (h : MProj M r post p q)
    (hw : ∀ a b, post a b → post' (f a) (g b)) : MProj M r post' (p.map f) (q.map g) := by
  rw [Process.map_eq_bind, Process.map_eq_bind]
  exact MProj.bind M h fun a b hab => .done (hw a b hab)

/-- A map of the protocol's results alone. -/
theorem MProj.map_left {r : Role} {A B A' : Type} {post : A → B → Prop} {post' : A' → B → Prop}
    {p : Marked M A} {q : Program M B} {f : A → A'} (h : MProj M r post p q)
    (hw : ∀ a b, post a b → post' (f a) b) : MProj M r post' (p.map f) q := by
  have mapped := MProj.map M (g := fun b => b) h hw
  rwa [Process.map_id'] at mapped

/-- Where the role's process is a projection of a map of the protocol's process, it is a
projection of the protocol's process. -/
theorem MProj.of_map_left {r : Role} {A A' B : Type} {post : A' → B → Prop} {f : A → A'}
    (p : Marked M A) {q : Program M B} (h : MProj M r post (p.map f) q) :
    MProj M r (fun a b => post (f a) b) p q := by
  generalize e : p.map f = p' at h
  induction h generalizing p with
  | done hp =>
      cases p with
      | done a => cases e; exact .done hp
      | halt _ => cases e
      | call _ _ => cases e
  | stopsHere mem =>
      cases p with
      | done _ => cases e
      | halt payload => cases e; exact .stopsHere mem
      | call _ _ => cases e
  | stopsElsewhere out =>
      cases p with
      | done _ => cases e
      | halt payload => cases e; exact .stopsElsewhere out
      | call _ _ => cases e
  | gave hr _ ih =>
      cases p with
      | done _ => cases e
      | halt _ => cases e
      | call op k => cases e; exact .gave hr (ih (k ()) rfl)
  | got hg hm _ ih =>
      cases p with
      | done _ => cases e
      | halt _ => cases e
      | call op k => cases e; exact .got hg hm (ih (k ()) rfl)
  | passed hg hm _ ih =>
      cases p with
      | done _ => cases e
      | halt _ => cases e
      | call op k => cases e; exact .passed hg hm (ih (k ()) rfl)
  | owned _ ih =>
      cases p with
      | done _ => cases e
      | halt _ => cases e
      | call op k => cases e; exact .owned fun v => ih v (k v) rfl
  | heard ho hm _ ih =>
      cases p with
      | done _ => cases e
      | halt _ => cases e
      | call op k => cases e; exact .heard ho hm fun v => ih v (k v) rfl
  | unheard ho hm _ ih =>
      cases p with
      | done _ => cases e
      | halt _ => cases e
      | call op k => cases e; exact .unheard ho hm fun v => ih v (k v) rfl
  | begun _ ih =>
      cases p with
      | done _ => cases e
      | halt _ => cases e
      | call op k => cases e; exact .begun fun n => ih n (k n) rfl
  | begunElsewhere out _ ih =>
      cases p with
      | done _ => cases e
      | halt _ => cases e
      | call op k => cases e; exact .begunElsewhere out fun n => ih n (k n) rfl
  | settled _ ih =>
      cases p with
      | done _ => cases e
      | halt _ => cases e
      | call op k => cases e; exact .settled (ih (k ()) rfl)
  | settledElsewhere out _ ih =>
      cases p with
      | done _ => cases e
      | halt _ => cases e
      | call op k => cases e; exact .settledElsewhere out (ih (k ()) rfl)

/-- A loop: when one iteration of the role is a projection of one iteration of the protocol
at related states, so is the loop. -/
theorem MProj.iterate {r : Role} {A B : Type} {inv : A → B → Prop}
    {stepG : Nat → A → Marked M A} {stepR : Nat → B → Program M B}
    (hstep : ∀ i a b, inv a b → MProj M r inv (stepG i a) (stepR i b)) :
    ∀ (n i : Nat) (a : A) (b : B), inv a b →
      MProj M r inv (Process.iterate n stepG i a) (Process.iterate n stepR i b)
  | 0, _, _, _, h => .done h
  | n + 1, i, _, _, h =>
      MProj.bind M (hstep i _ _ h) fun a' b' h' => MProj.iterate hstep n (i + 1) a' b' h'

/-- A loop whose iterations a role takes no part in. -/
theorem MProj.iterate_quiet {r : Role} {A : Type} {step : Nat → A → Marked M A}
    (h : ∀ i a, MProj M r (fun _ (_ : Unit) => True) (step i a) (.done ())) :
    ∀ (n i : Nat) (a : A),
      MProj M r (fun _ (_ : Unit) => True) (Process.iterate n step i a) (.done ())
  | 0, _, _ => .done trivial
  | n + 1, i, a =>
      MProj.bind M (q := .done ()) (g := fun _ => .done ()) (h i a) fun _ _ _ =>
        MProj.iterate_quiet h n (i + 1) _

/-- A computation by roles that hold a value: the role is one of them. -/
theorem MProj.liftIn {r : Role} {R : Holders} (hr : r ∈ R) {A A' B : Type}
    {post : A' → B → Prop} {f : A → A'} {g : A → B} (hw : ∀ a, post (f a) (g a)) :
    ∀ p : Local A, MProj M r post ((liftLocal (fun why => (R, why)) p).map f) ((liftLocal id p).map g)
  | .done a => .done (hw a)
  | .halt _ => .stopsHere hr
  | .call op _ => nomatch op

/-- A computation by roles other than `r`: the role does nothing during it. -/
theorem MProj.liftOut {r : Role} {R : Holders} (hr : r ∉ R) {A A' B : Type}
    {post : A' → B → Prop} {f : A → A'} (b : B) (hb : ∀ a, post (f a) b) :
    ∀ p : Local A, MProj M r post ((liftLocal (fun why => (R, why)) p).map f) (.done b)
  | .done a => .done (hb a)
  | .halt _ => .stopsElsewhere hr
  | .call op _ => nomatch op

/-- Under an injective map of roles, a role is among the mapped roles when it was among them. -/
theorem mem_map_of_injective {ρ : Role → Role} (inj : ∀ a b, ρ a = ρ b → a = b) {r : Role}
    {roles : List Role} : ρ r ∈ roles.map ρ ↔ r ∈ roles := by
  constructor
  · intro m
    obtain ⟨i, hi, e⟩ := List.mem_map.mp m
    exact inj _ _ e ▸ hi
  · intro m
    exact List.mem_map.mpr ⟨_, m, rfl⟩

/-- The caller's role that plays the callee's role `j` runs the callee's program of `j`,
with its peers renamed. -/
theorem MProj.mapRoles {ρ : Role → Role} (inj : ∀ a b, ρ a = ρ b → a = b) {j : Role}
    {A B : Type} {post : A → B → Prop} {p : Marked M A} {q : Program M B}
    (h : MProj M j post p q) : MProj M (ρ j) post (mapMarked M ρ p) (mapR M ρ q) := by
  induction h with
  | done hp => exact .done hp
  | stopsHere mem => exact .stopsHere ((mem_map_of_injective inj).mpr mem)
  | stopsElsewhere out => exact .stopsElsewhere fun m => out ((mem_map_of_injective inj).mp m)
  | gave hr _ ih => exact .gave (fun m => hr ((mem_map_of_injective inj).mp m)) ih
  | got hg hm _ ih => exact .got (fun e => hg (inj _ _ e)) ((mem_map_of_injective inj).mpr hm) ih
  | passed hg hm _ ih =>
      exact .passed (fun e => hg (inj _ _ e)) (fun m => hm ((mem_map_of_injective inj).mp m)) ih
  | owned _ ih => exact .owned ih
  | heard ho hm _ ih =>
      exact .heard (fun e => ho (inj _ _ e)) ((mem_map_of_injective inj).mpr hm) ih
  | unheard ho hm _ ih =>
      exact .unheard (fun e => ho (inj _ _ e)) (fun m => hm ((mem_map_of_injective inj).mp m)) ih
  | begun _ ih => exact .begun ih
  | begunElsewhere out _ ih => exact .begunElsewhere (fun e => out (inj _ _ e)) ih
  | settled _ ih => exact .settled ih
  | settledElsewhere out _ ih => exact .settledElsewhere (fun e => out (inj _ _ e)) ih

/-- A role of the caller that plays no role of the callee does nothing during the
application, whatever it returns. -/
theorem MProj.unmapped {ρ : Role → Role} {r : Role} (hr : ∀ j, ρ j ≠ r) {A B : Type} (b : B) :
    ∀ (p : Marked M A), MProj M r (fun _ _ => True) (mapMarked M ρ p) (.done b)
  | .done _ => .done trivial
  | .halt (who, _) =>
      .stopsElsewhere fun m => by
        obtain ⟨j, _, e⟩ := List.mem_map.mp m
        exact hr j e
  | .call (.event (.flow _ giver getters _ _ _)) k =>
      .passed (hr giver) (fun m => by obtain ⟨j, _, e⟩ := List.mem_map.mp m; exact hr j e)
        (MProj.unmapped hr b (k ()))
  | .call (.event (.given _ owner hearers _ _ _ _)) k =>
      .unheard (hr owner) (fun m => by obtain ⟨j, _, e⟩ := List.mem_map.mp m; exact hr j e)
        fun v => MProj.unmapped hr b (k v)
  | .call (.begin owner _) k => .begunElsewhere (hr owner) fun n => MProj.unmapped hr b (k n)
  | .call (.settle owner _) k => .settledElsewhere (hr owner) (MProj.unmapped hr b (k ()))


end

end Zkc.Core
