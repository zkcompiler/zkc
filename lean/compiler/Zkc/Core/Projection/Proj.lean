module

public import Zkc.Core.Meaning.Events

@[expose] public section

/-!
`Proj`, the relation of a role's process to a protocol's.

It is what the relation with marks (`Projection/Marked.lean`) becomes when the marks are
resolved, and the proof for a typed term is made there, with that relation's lemmas. Here: the
relation, and a protocol whose results are mapped (`Proj.of_map_left`).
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

end

end Zkc.Core
