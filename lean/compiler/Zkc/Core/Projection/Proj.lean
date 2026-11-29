module

public import Zkc.Core.Meaning.Role

@[expose] public section

/-!
`Proj`, the relation of a role's process to a protocol's, and its lemmas.

Sequencing (`Proj.bind`), weakening (`Proj.mono`), a protocol whose results are mapped
(`Proj.of_map_left`) and iteration (`Proj.iterate`). The lemmas that the proof for a typed term
takes (a role map, a role that takes no part) are those of the relation with marks
(`Projection/Marked.lean`), on which that proof is made.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

/-- The process of a role is a projection of the process of the protocol: it performs the
role's part of each event; where it gets a value it is related at the value that was given;
where the world gives a value both are related at every reply; a role that stops performs
the stop, and a role that does not is not constrained by the stop of others. The marks of an
attempt are the role's alone: a role that begins one continues as the protocol does at the
number `0`, and one that settles one continues. -/
inductive Proj (r : Role) {A B : Type} (post : A → B → Prop) :
    Protocol M A → Program M B → Prop where
  | done {a b} : post a b → Proj r post (.done a) (.done b)
  | stopsHere {who why} : r ∈ who → Proj r post (.halt (who, why)) (.halt why)
  | stopsElsewhere {who why q} : r ∉ who → Proj r post (.halt (who, why)) q
  | gave {kind getters at_ τ x} {k : Unit → Protocol M A} {k' : Unit → Program M B} :
      r ∉ getters → Proj r post (k ()) (k' ()) →
      Proj r post (.call (.flow kind r getters at_ τ x) k) (.call (.give kind getters at_ τ x) k')
  | got {kind giver getters at_ τ x} {k : Unit → Protocol M A} {k' : M.Val τ → Program M B} :
      giver ≠ r → r ∈ getters → Proj r post (k ()) (k' x) →
      Proj r post (.call (.flow kind giver getters at_ τ x) k) (.call (.get kind giver at_ τ) k')
  | passed {kind giver getters at_ τ x} {k : Unit → Protocol M A} {q} :
      giver ≠ r → r ∉ getters → Proj r post (k ()) q →
      Proj r post (.call (.flow kind giver getters at_ τ x) k) q
  | owned {kind hearers at_ ins payload τ} {k : M.Val τ → Protocol M A}
      {k' : M.Val τ → Program M B} :
      (∀ v, Proj r post (k v) (k' v)) →
      Proj r post (.call (.given kind r hearers at_ ins payload τ) k)
        (.call (.own kind hearers at_ ins payload τ) k')
  | heard {kind owner hearers at_ ins payload τ} {k : M.Val τ → Protocol M A}
      {k' : M.Val τ → Program M B} :
      owner ≠ r → r ∈ hearers → (∀ v, Proj r post (k v) (k' v)) →
      Proj r post (.call (.given kind owner hearers at_ ins payload τ) k)
        (.call (.hear kind owner at_ τ) k')
  | unheard {kind owner hearers at_ ins payload τ} {k : M.Val τ → Protocol M A} {q} :
      owner ≠ r → r ∉ hearers → (∀ v, Proj r post (k v) q) →
      Proj r post (.call (.given kind owner hearers at_ ins payload τ) k) q
  | begins {at_} {p : Protocol M A} {k' : Nat → Program M B} :
      Proj r post p (k' 0) → Proj r post p (.call (.begin at_) k')
  | settles {at_} {p : Protocol M A} {k' : Unit → Program M B} :
      Proj r post p (k' ()) → Proj r post p (.call (.settle at_) k')

theorem Proj.bind {r : Role} {A B A' B' : Type} {post : A → B → Prop} {post' : A' → B' → Prop}
    {p : Protocol M A} {q : Program M B} {f : A → Protocol M A'} {g : B → Program M B'}
    (h : Proj M r post p q) (hk : ∀ a b, post a b → Proj M r post' (f a) (g b)) :
    Proj M r post' (p.bind f) (q.bind g) := by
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
  | begins _ ih => exact .begins ih
  | settles _ ih => exact .settles ih

theorem Proj.mono {r : Role} {A B : Type} {post post' : A → B → Prop} {p : Protocol M A}
    {q : Program M B} (h : Proj M r post p q) (hw : ∀ a b, post a b → post' a b) :
    Proj M r post' p q := by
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
  | begins _ ih => exact .begins ih
  | settles _ ih => exact .settles ih

/-- Where the role's process is a projection of a map of the protocol's process, it is a
projection of the protocol's process. -/
theorem Proj.of_map_left {r : Role} {A A' B : Type} {post : A' → B → Prop} {f : A → A'}
    (p : Protocol M A) {q : Program M B} (h : Proj M r post (p.map f) q) :
    Proj M r (fun a b => post (f a) b) p q := by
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
  | begins _ ih => exact .begins (ih p e)
  | settles _ ih => exact .settles (ih p e)

/-- A loop: when one iteration of the role is a projection of one iteration of the protocol
at related states, so is the loop. -/
theorem Proj.iterate {r : Role} {A B : Type} {inv : A → B → Prop}
    {stepG : Nat → A → Protocol M A} {stepR : Nat → B → Program M B}
    (hstep : ∀ i a b, inv a b → Proj M r inv (stepG i a) (stepR i b)) :
    ∀ (n i : Nat) (a : A) (b : B), inv a b →
      Proj M r inv (Process.iterate n stepG i a) (Process.iterate n stepR i b)
  | 0, _, _, _, h => .done h
  | n + 1, i, _, _, h =>
      Proj.bind M (hstep i _ _ h) fun a' b' h' => Proj.iterate hstep n (i + 1) a' b' h'

end

end Zkc.Core
