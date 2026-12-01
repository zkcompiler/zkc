module

public import Zkc.Core.Meaning.Program
public import Zkc.Core.Program.OccurrenceLemmas
import Zkc.Core.Program.ListsLemmas

@[expose] public section

/-!
The occurrences of a protocol's meaning.

Along every execution path of a typed protocol with its marks, whatever a beginning of an
attempt is answered with, no event's occurrence is asked twice (`protocolMarked_occsOnce`),
and every occurrence is a program's: its path is made of the frames that a program's meaning
makes (`protocolMarked_occsOfProgram`). The same of the protocol as written are corollaries
(`protocolMeaning_uniqueOccs`, `protocolMeaning_occsOfProgram`). Both come from one induction
over the fold of any semantics (`Term.denote_footed`, a lemma of this module): the
occurrences of a term with distinct addresses are of its addresses, each once, where an
operation's are of its own address and the marks of an attempt have none. These are facts of
the meaning of a program, for every program, and name no scheme.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

/-! ## `protocolMeaning_uniqueOccs`: no occurrence is emitted twice along any run -/

section UniqueOccs

/-- Occurrence of a protocol-level event. -/
def GOp.occurrence : GOp M → Occurrence
  | .flow _ _ _ at_ _ _ => at_
  | .given _ _ _ at_ _ _ _ => at_

/-- Every event occurrence along a protocol process satisfies `P`. -/
def Protocol.OccsIn {A : Type} (P : Occurrence → Prop) : Protocol M A → Prop
  | .done _ => True
  | .halt _ => True
  | .call op k => P (GOp.occurrence M op) ∧ ∀ v, Protocol.OccsIn P (k v)

/-- Along every execution path of a protocol process, no occurrence is emitted twice. -/
def Protocol.UniqueOccs {A : Type} : Protocol M A → Prop
  | .done _ => True
  | .halt _ => True
  | .call op k =>
      ∀ v, Protocol.OccsIn M (· ≠ GOp.occurrence M op) (k v) ∧ Protocol.UniqueOccs (k v)

theorem Protocol.occsIn_mono {A : Type} {P Q : Occurrence → Prop}
    (h : ∀ at_, P at_ → Q at_) : ∀ {p : Protocol M A},
    Protocol.OccsIn M P p → Protocol.OccsIn M Q p
  | .done _, _ => trivial
  | .halt _, _ => trivial
  | .call _ _, ⟨ho, hk⟩ => ⟨h _ ho, fun v => Protocol.occsIn_mono h (hk v)⟩

theorem Protocol.occsIn_bind {A B : Type} {P : Occurrence → Prop} :
    ∀ (p : Protocol M A) (f : A → Protocol M B),
      Protocol.OccsIn M P p → (∀ a, Protocol.OccsIn M P (f a)) →
      Protocol.OccsIn M P (p.bind f)
  | .done a, _, _, hf => hf a
  | .halt _, _, _, _ => trivial
  | .call _ k, f, ⟨ho, hk⟩, hf => ⟨ho, fun v => Protocol.occsIn_bind (k v) f (hk v) hf⟩

theorem Protocol.occsIn_map {A B : Type} {P : Occurrence → Prop} (g : A → B) :
    ∀ (p : Protocol M A), Protocol.OccsIn M P p → Protocol.OccsIn M P (p.map g)
  | .done _, _ => trivial
  | .halt _, _ => trivial
  | .call _ k, ⟨ho, hk⟩ => ⟨ho, fun v => Protocol.occsIn_map g (k v) (hk v)⟩

theorem Protocol.occsIn_mapG {A : Type} {P : Occurrence → Prop} (ρ : Role → Role) :
    ∀ (p : Protocol M A), Protocol.OccsIn M P p → Protocol.OccsIn M P (mapG M ρ p)
  | .done _, _ => trivial
  | .halt _, _ => trivial
  | .call (.flow ..) k, ⟨ho, hk⟩ => ⟨ho, fun v => Protocol.occsIn_mapG ρ (k v) (hk v)⟩
  | .call (.given ..) k, ⟨ho, hk⟩ => ⟨ho, fun v => Protocol.occsIn_mapG ρ (k v) (hk v)⟩

theorem Protocol.uniqueOccs_bind {A B : Type} {P Q : Occurrence → Prop}
    (hDisj : ∀ at_, P at_ → Q at_ → False) :
    ∀ (p : Protocol M A) (f : A → Protocol M B),
      Protocol.OccsIn M P p → Protocol.UniqueOccs M p →
      (∀ a, Protocol.OccsIn M Q (f a) ∧ Protocol.UniqueOccs M (f a)) →
      Protocol.UniqueOccs M (p.bind f)
  | .done a, _, _, _, hf => (hf a).2
  | .halt _, _, _, _, _ => trivial
  | .call op k, f, ⟨hp, hkp⟩, hku, hf => fun v =>
      ⟨Protocol.occsIn_bind M (k v) f (hku v).1
          (fun a => Protocol.occsIn_mono M (fun at_ hq (heq : at_ = GOp.occurrence M op) =>
            hDisj _ (heq.symm ▸ hp) hq) (hf a).1),
       Protocol.uniqueOccs_bind hDisj (k v) f (hkp v) (hku v).2 hf⟩

theorem Protocol.uniqueOccs_map {A B : Type} (g : A → B) :
    ∀ (p : Protocol M A), Protocol.UniqueOccs M p → Protocol.UniqueOccs M (p.map g)
  | .done _, _ => trivial
  | .halt _, _ => trivial
  | .call _ k, h => fun v =>
      ⟨Protocol.occsIn_map M g (k v) (h v).1, Protocol.uniqueOccs_map g (k v) (h v).2⟩

theorem Protocol.uniqueOccs_mapG {A : Type} (ρ : Role → Role) :
    ∀ (p : Protocol M A), Protocol.UniqueOccs M p → Protocol.UniqueOccs M (mapG M ρ p)
  | .done _, _ => trivial
  | .halt _, _ => trivial
  | .call (.flow ..) k, h => fun v =>
      ⟨Protocol.occsIn_mapG M ρ (k v) (h v).1, Protocol.uniqueOccs_mapG ρ (k v) (h v).2⟩
  | .call (.given ..) k, h => fun v =>
      ⟨Protocol.occsIn_mapG M ρ (k v) (h v).1, Protocol.uniqueOccs_mapG ρ (k v) (h v).2⟩

private def blockFrames (blocks : List (Key × Nat)) : List Frame :=
  blocks.map fun p => Frame.iteration p.1 p.2

private theorem blockFrames_plain (blocks : List (Key × Nat)) :
    Frame.AllOfProgram (blockFrames blocks) := by
  intro frame here
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp here
  rfl

private theorem plain_under {blocks : List (Key × Nat)} {frame : Frame} {tail : List Frame}
    (made : frame.ofProgram = true) (rest : Frame.AllOfProgram tail) :
    Frame.AllOfProgram (blockFrames blocks ++ frame :: tail) := by
  intro other here
  rcases List.mem_append.mp here with here | here
  · exact blockFrames_plain blocks other here
  · rcases List.mem_cons.mp here with rfl | here
    · exact made
    · exact rest other here

/-- An occurrence `occ` originates from an instruction address `(bs, k)` in `addrs` under base
path `base`: either directly at `⟨base ++ blockFrames bs, k⟩` or inside a loop/application at
`(bs, k)`, by frames of a program. -/
private def OccUnder (base : List Frame) (addrs : List (List (Key × Nat) × Key))
    (occ : Occurrence) : Prop :=
  ∃ bs k, (bs, k) ∈ addrs ∧
    (occ = ⟨base ++ blockFrames bs, k⟩ ∨
     ∃ tail, Frame.AllOfProgram tail ∧ (occ.path = base ++ blockFrames bs ++ .application k :: tail ∨
       ∃ i, occ.path = base ++ blockFrames bs ++ .iteration k i :: tail))

private theorem blockFrames_append (bs₁ bs₂ : List (Key × Nat)) :
    blockFrames (bs₁ ++ bs₂) = blockFrames bs₁ ++ blockFrames bs₂ :=
  List.map_append

private theorem occUnder_mono {base : List Frame} {a₁ a₂ : List (List (Key × Nat) × Key)}
    (h : ∀ x ∈ a₁, x ∈ a₂) {occ : Occurrence} (ho : OccUnder base a₁ occ) : OccUnder base a₂ occ := by
  obtain ⟨bs, k, hmem, hform⟩ := ho
  exact ⟨bs, k, h _ hmem, hform⟩

private theorem list_eq_append_head_ne {α : Type} :
    ∀ {p : List α} {a b : α} {t₁ t₂ : List α}, p ++ a :: t₁ = p ++ b :: t₂ → a = b
  | [], _, _, _, _, h => (List.cons.inj h).1
  | _ :: _, _, _, _, _, h => list_eq_append_head_ne (List.cons.inj h).2

private theorem occUnder_disjoint {base : List Frame}
    {a₁ a₂ : List (List (Key × Nat) × Key)} {bKeys : List Key}
    (hDisj : ∀ x ∈ a₁, x ∉ a₂)
    (hBlk : ∀ bk ∈ bKeys, ∀ x ∈ a₁ ++ a₂, x.2 ≠ bk)
    (hInB : ∀ x ∈ a₁ ++ a₂, ∀ p ∈ x.1, p.1 ∈ bKeys) :
    ∀ occ, OccUnder base a₁ occ → OccUnder base a₂ occ → False := by
  intro occ ⟨bs₁, k₁, h1, hf1⟩ ⟨bs₂, k₂, h2, hf2⟩
  have hnePair : (bs₁, k₁) ≠ (bs₂, k₂) := fun heq => hDisj _ h1 (heq ▸ h2)
  have hPrefCmp : ∀ (l₁ l₂ : List (Key × Nat)),
      (∀ p ∈ l₁, p.1 ∈ bKeys) → (∀ p ∈ l₂, p.1 ∈ bKeys) →
      (l₁ = l₂) ∨
      (∃ pre a b r₁ r₂, l₁ = pre ++ a :: r₁ ∧ l₂ = pre ++ b :: r₂ ∧ a ≠ b) ∨
      (∃ a r, l₂ = l₁ ++ a :: r ∧ a.1 ∈ bKeys) ∨
      (∃ a r, l₁ = l₂ ++ a :: r ∧ a.1 ∈ bKeys) := by
    intro l₁
    induction l₁ with
    | nil =>
        intro l₂ _ hb2
        cases l₂ with
        | nil => exact .inl rfl
        | cons a r => exact .inr (.inr (.inl ⟨a, r, rfl, hb2 a List.mem_cons_self⟩))
    | cons x xs ih =>
        intro l₂ hb1 hb2
        cases l₂ with
        | nil => exact .inr (.inr (.inr ⟨x, xs, rfl, hb1 x List.mem_cons_self⟩))
        | cons y ys =>
            by_cases hxy : x = y
            · subst hxy
              rcases ih ys (fun p hp => hb1 p (List.mem_cons_of_mem _ hp))
                  (fun p hp => hb2 p (List.mem_cons_of_mem _ hp)) with
                rfl | ⟨pre, a, b, r₁, r₂, h1', h2', hab⟩ | ⟨a, r, h', ha⟩ | ⟨a, r, h', ha⟩
              · exact .inl rfl
              · exact .inr (.inl ⟨x :: pre, a, b, r₁, r₂, by simp [h1'], by simp [h2'], hab⟩)
              · exact .inr (.inr (.inl ⟨a, r, by simp [h'], ha⟩))
              · exact .inr (.inr (.inr ⟨a, r, by simp [h'], ha⟩))
            · exact .inr (.inl ⟨[], x, y, xs, ys, rfl, rfl, hxy⟩)
  have hPathOf : ∀ {bs : List (Key × Nat)} {k : Key},
      (occ = ⟨base ++ blockFrames bs, k⟩ ∨
        ∃ tail, Frame.AllOfProgram tail ∧ (occ.path = base ++ blockFrames bs ++ .application k :: tail ∨
          ∃ i, occ.path = base ++ blockFrames bs ++ .iteration k i :: tail)) →
      (occ.path = base ++ blockFrames bs ∧ occ.key = k) ∨
      (∃ f tail, occ.path = base ++ blockFrames bs ++ f :: tail ∧
        (f = .application k ∨ ∃ i, f = .iteration k i)) := by
    rintro bs k (rfl | ⟨tail, _, hp | ⟨i, hp⟩⟩)
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨.application k, tail, hp, .inl rfl⟩
    · exact .inr ⟨.iteration k i, tail, hp, .inr ⟨i, rfl⟩⟩
  have hp1 := hPathOf hf1
  have hp2 := hPathOf hf2
  rcases hPrefCmp bs₁ bs₂ (hInB _ (List.mem_append_left _ h1)) (hInB _ (List.mem_append_right _ h2)) with
    rfl | ⟨pre, a, b, r₁, r₂, hbs1, hbs2, hab⟩ | ⟨a, r, hbs2, ha⟩ | ⟨a, r, hbs1, ha⟩
  · have hkne : k₁ ≠ k₂ := fun hk => hnePair (by rw [hk])
    rcases hp1 with ⟨p1, e1⟩ | ⟨f1, t1, p1, hfk1⟩ <;> rcases hp2 with ⟨p2, e2⟩ | ⟨f2, t2, p2, hfk2⟩
    · exact hkne (e1.symm.trans e2)
    · have hlen := congrArg List.length (p1.symm.trans p2)
      simp only [List.length_append, List.length_cons] at hlen; omega
    · have hlen := congrArg List.length (p1.symm.trans p2)
      simp only [List.length_append, List.length_cons] at hlen; omega
    · have hfeq := list_eq_append_head_ne (p1.symm.trans p2)
      rcases hfk1 with rfl | ⟨_, rfl⟩ <;> rcases hfk2 with rfl | ⟨_, rfl⟩ <;> cases hfeq
      · exact hkne rfl
      · exact hkne rfl
  · have hEq : ∀ (bs : List (Key × Nat)) (suf : List Frame),
        occ.path = base ++ blockFrames bs ++ suf →
        ∀ pre' x r', bs = pre' ++ x :: r' →
        ∃ suf', occ.path = (base ++ blockFrames pre') ++ Frame.iteration x.1 x.2 :: suf' := by
      intro bs suf hp pre' x r' hbs
      subst hbs
      rw [blockFrames_append] at hp
      refine ⟨blockFrames r' ++ suf, ?_⟩
      simpa [blockFrames, List.append_assoc] using hp
    have hA : ∃ s₁, occ.path = (base ++ blockFrames pre) ++ Frame.iteration a.1 a.2 :: s₁ := by
      rcases hp1 with ⟨p1, _⟩ | ⟨f1, t1, p1, _⟩
      · exact hEq bs₁ [] (by simpa using p1) pre a r₁ hbs1
      · exact hEq bs₁ (f1 :: t1) p1 pre a r₁ hbs1
    have hB : ∃ s₂, occ.path = (base ++ blockFrames pre) ++ Frame.iteration b.1 b.2 :: s₂ := by
      rcases hp2 with ⟨p2, _⟩ | ⟨f2, t2, p2, _⟩
      · exact hEq bs₂ [] (by simpa using p2) pre b r₂ hbs2
      · exact hEq bs₂ (f2 :: t2) p2 pre b r₂ hbs2
    obtain ⟨s₁, hs1⟩ := hA
    obtain ⟨s₂, hs2⟩ := hB
    have hfeq := list_eq_append_head_ne (hs1.symm.trans hs2)
    injection hfeq with h1 h2
    exact hab (Prod.ext h1 h2)
  · have hB : ∃ s₂, occ.path = (base ++ blockFrames bs₁) ++ Frame.iteration a.1 a.2 :: s₂ := by
      rcases hp2 with ⟨p2, _⟩ | ⟨f2, t2, p2, _⟩
      · rw [hbs2, blockFrames_append] at p2
        exact ⟨blockFrames r, by simpa [blockFrames, List.append_assoc] using p2⟩
      · rw [hbs2, blockFrames_append] at p2
        exact ⟨blockFrames r ++ f2 :: t2, by simpa [blockFrames, List.append_assoc] using p2⟩
    obtain ⟨s₂, hs2⟩ := hB
    rcases hp1 with ⟨p1, _⟩ | ⟨f1, t1, p1, hfk1⟩
    · have hlen := congrArg List.length (p1.symm.trans hs2)
      simp only [List.length_append, List.length_cons] at hlen; omega
    · have hfeq := list_eq_append_head_ne (p1.symm.trans hs2)
      rcases hfk1 with rfl | ⟨_, rfl⟩
      · cases hfeq
      · injection hfeq with hkeq _
        exact hBlk a.1 ha (bs₁, k₁) (List.mem_append_left _ h1) hkeq
  · have hA : ∃ s₁, occ.path = (base ++ blockFrames bs₂) ++ Frame.iteration a.1 a.2 :: s₁ := by
      rcases hp1 with ⟨p1, _⟩ | ⟨f1, t1, p1, _⟩
      · rw [hbs1, blockFrames_append] at p1
        exact ⟨blockFrames r, by simpa [blockFrames, List.append_assoc] using p1⟩
      · rw [hbs1, blockFrames_append] at p1
        exact ⟨blockFrames r ++ f1 :: t1, by simpa [blockFrames, List.append_assoc] using p1⟩
    obtain ⟨s₁, hs1⟩ := hA
    rcases hp2 with ⟨p2, _⟩ | ⟨f2, t2, p2, hfk2⟩
    · have hlen := congrArg List.length (p2.symm.trans hs1)
      simp only [List.length_append, List.length_cons] at hlen; omega
    · have hfeq := list_eq_append_head_ne (p2.symm.trans hs1)
      rcases hfk2 with rfl | ⟨_, rfl⟩
      · cases hfeq
      · injection hfeq with hkeq _
        exact hBlk a.1 ha (bs₂, k₂) (List.mem_append_right _ h2) hkeq

mutual
  private theorem addresses_blocks_in {D : Dialect} :
      ∀ {Γ outs} (t : Term D Γ outs) (blocks : List (Key × Nat)) (bKeys : List Key),
        (∀ p ∈ blocks, p.1 ∈ bKeys) → (∀ k ∈ t.blockKeys, k ∈ bKeys) →
        ∀ x ∈ t.addresses blocks, ∀ p ∈ x.1, p.1 ∈ bKeys
    | _, _, .ret _, _, _, _, _, _, hx => nomatch hx
    | _, _, .step key i _ rest, blocks, bKeys, hb, hbk, x, hx => by
        simp only [Term.addresses, List.mem_append] at hx
        simp only [Term.blockKeys, List.mem_append] at hbk
        rcases hx with hx | hx
        · exact instr_addresses_blocks_in i key blocks bKeys hb (fun k hk => hbk k (.inl hk)) x hx
        · exact addresses_blocks_in rest blocks bKeys hb (fun k hk => hbk k (.inr hk)) x hx

  private theorem instr_addresses_blocks_in {D : Dialect} :
      ∀ {Γ mid} (i : Instr D Γ mid) (key : Key) (blocks : List (Key × Nat)) (bKeys : List Key),
        (∀ p ∈ blocks, p.1 ∈ bKeys) → (∀ k ∈ i.blockKeys key, k ∈ bKeys) →
        ∀ x ∈ i.addresses blocks key, ∀ p ∈ x.1, p.1 ∈ bKeys
    | _, _, .op .., _, _, _, hb, _, _, hx => by
        simp only [Instr.addresses, List.mem_singleton] at hx; subst hx; exact hb
    | _, _, .guard .., _, _, _, hb, _, _, hx => by
        simp only [Instr.addresses, List.mem_singleton] at hx; subst hx; exact hb
    | _, _, .choose _ _ _ _ onTrue onFalse, _, blocks, bKeys, hb, hbk, x, hx => by
        simp only [Instr.addresses, List.mem_cons, List.mem_append] at hx
        simp only [Instr.blockKeys, List.mem_append] at hbk
        rcases hx with rfl | hx | hx
        · exact hb
        · exact addresses_blocks_in onTrue blocks bKeys hb (fun k hk => hbk k (.inl hk)) x hx
        · exact addresses_blocks_in onFalse blocks bKeys hb (fun k hk => hbk k (.inr hk)) x hx
    | _, _, .cases _ _ _ _ arms, _, blocks, bKeys, hb, hbk, x, hx => by
        simp only [Instr.addresses, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hb
        · exact arms_addresses_blocks_in arms blocks bKeys hb hbk x hx
    | _, _, .loop _ _ _ _ _ body, _, blocks, bKeys, hb, hbk, x, hx => by
        simp only [Instr.addresses, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hb
        · exact addresses_blocks_in body blocks bKeys hb hbk x hx
    | _, _, .block num body, key, blocks, bKeys, hb, hbk, x, hx =>
        addresses_blocks_in body (blocks ++ [(key, num)]) bKeys
          (fun p hp => by
            rcases List.mem_append.mp hp with hp | hp
            · exact hb p hp
            · rw [List.mem_singleton.mp hp]; exact hbk key List.mem_cons_self)
          (fun k hk => hbk k (List.mem_cons_of_mem _ hk)) x hx
    | _, _, .attempt _ _ _ body, _, blocks, bKeys, hb, hbk, x, hx => by
        simp only [Instr.addresses, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hb
        · exact addresses_blocks_in body blocks bKeys hb hbk x hx

  private theorem arms_addresses_blocks_in {D : Dialect} :
      ∀ {Γ mid payloads} (arms : Arms D Γ mid payloads) (blocks : List (Key × Nat)) (bKeys : List Key),
        (∀ p ∈ blocks, p.1 ∈ bKeys) → (∀ k ∈ arms.blockKeys, k ∈ bKeys) →
        ∀ x ∈ arms.addresses blocks, ∀ p ∈ x.1, p.1 ∈ bKeys
    | _, _, _, .nil, _, _, _, _, _, hx => nomatch hx
    | _, _, _, .cons _ arm rest, blocks, bKeys, hb, hbk, x, hx => by
        simp only [Arms.addresses, List.mem_append] at hx
        simp only [Arms.blockKeys, List.mem_append] at hbk
        rcases hx with hx | hx
        · exact addresses_blocks_in arm blocks bKeys hb (fun k hk => hbk k (.inl hk)) x hx
        · exact arms_addresses_blocks_in rest blocks bKeys hb (fun k hk => hbk k (.inr hk)) x hx
end

mutual
  private theorem addresses_shift {D : Dialect} :
      ∀ {Γ outs} (t : Term D Γ outs) (pre bs : List (Key × Nat)),
        t.addresses (pre ++ bs) = (t.addresses bs).map (fun p => (pre ++ p.1, p.2))
    | _, _, .ret _, _, _ => rfl
    | _, _, .step key i _ rest, pre, bs => by
        simp only [Term.addresses, List.map_append, instr_addresses_shift i key pre bs,
          addresses_shift rest pre bs]

  private theorem instr_addresses_shift {D : Dialect} :
      ∀ {Γ mid} (i : Instr D Γ mid) (key : Key) (pre bs : List (Key × Nat)),
        i.addresses (pre ++ bs) key = (i.addresses bs key).map (fun p => (pre ++ p.1, p.2))
    | _, _, .op .., _, _, _ => rfl
    | _, _, .guard .., _, _, _ => rfl
    | _, _, .choose _ _ _ _ onTrue onFalse, _, pre, bs => by
        simp only [Instr.addresses, List.map_cons, List.map_append,
          addresses_shift onTrue pre bs, addresses_shift onFalse pre bs]
    | _, _, .cases _ _ _ _ arms, _, pre, bs => by
        simp only [Instr.addresses, List.map_cons, arms_addresses_shift arms pre bs]
    | _, _, .loop _ _ _ _ _ body, _, pre, bs => by
        simp only [Instr.addresses, List.map_cons, addresses_shift body pre bs]
    | _, _, .block num body, key, pre, bs => by
        simp only [Instr.addresses, List.append_assoc, addresses_shift body pre (bs ++ [(key, num)])]
    | _, _, .attempt _ _ _ body, _, pre, bs => by
        simp only [Instr.addresses, List.map_cons, addresses_shift body pre bs]

  private theorem arms_addresses_shift {D : Dialect} :
      ∀ {Γ mid payloads} (arms : Arms D Γ mid payloads) (pre bs : List (Key × Nat)),
        arms.addresses (pre ++ bs) = (arms.addresses bs).map (fun p => (pre ++ p.1, p.2))
    | _, _, _, .nil, _, _ => rfl
    | _, _, _, .cons _ arm rest, pre, bs => by
        simp only [Arms.addresses, List.map_append, addresses_shift arm pre bs,
          arms_addresses_shift rest pre bs]
end

private theorem nodup_of_map_shift {pre : List (Key × Nat)} {l : List (List (Key × Nat) × Key)}
    (h : (l.map fun p => (pre ++ p.1, p.2)).Nodup) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
      simp only [List.map_cons, List.nodup_cons] at h
      refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
      intro hmem
      exact h.1 (List.mem_map.mpr ⟨x, hmem, rfl⟩)

private theorem occUnder_hasPrefix {base : List Frame} {addrs : List (List (Key × Nat) × Key)}
    {occ : Occurrence} (h : OccUnder base addrs occ) :
    ∃ tail, occ.path = base ++ tail ∧ Frame.AllOfProgram tail := by
  obtain ⟨bs, k, _, rfl | ⟨tail, plain, hp | ⟨i, hp⟩⟩⟩ := h
  · exact ⟨blockFrames bs, rfl, blockFrames_plain bs⟩
  · exact ⟨blockFrames bs ++ .application k :: tail, by simpa [List.append_assoc] using hp,
      plain_under rfl plain⟩
  · exact ⟨blockFrames bs ++ .iteration k i :: tail, by simpa [List.append_assoc] using hp,
      plain_under rfl plain⟩

/-! ## On the fold, for every semantics

An effect of a process may have an occurrence (`occ`): an event has one, a mark of an attempt
has none. `Process.OccsAll` says that every occurrence satisfies a predicate, and
`Process.OccsOnce` that along every path no occurrence is asked twice. For a term with distinct
addresses, the fold of any semantics has both, from what holds of an operation's process and
of the two marks (`Term.denote_footed`). -/

section Fold

variable {S : Sig} {H : Type}

/-- Every occurrence of an effect of the process satisfies `P`. -/
def Process.OccsAll {A : Type} (occ : S.Op → Option Occurrence) (P : Occurrence → Prop) :
    Process S H A → Prop
  | .done _ => True
  | .halt _ => True
  | .call op k => (∀ at_, occ op = some at_ → P at_) ∧ ∀ v, Process.OccsAll occ P (k v)

/-- Along every path of the process, no occurrence is asked twice. -/
def Process.OccsOnce {A : Type} (occ : S.Op → Option Occurrence) : Process S H A → Prop
  | .done _ => True
  | .halt _ => True
  | .call op k =>
      ∀ v, (∀ at_, occ op = some at_ → Process.OccsAll occ (· ≠ at_) (k v)) ∧
        Process.OccsOnce occ (k v)

variable {occ : S.Op → Option Occurrence}

theorem Process.OccsAll.mono {A : Type} {P Q : Occurrence → Prop} (h : ∀ at_, P at_ → Q at_) :
    ∀ {p : Process S H A}, p.OccsAll occ P → p.OccsAll occ Q
  | .done _, _ => trivial
  | .halt _, _ => trivial
  | .call _ _, ⟨here, later⟩ =>
      ⟨fun at_ found => h _ (here at_ found), fun v => Process.OccsAll.mono h (later v)⟩

theorem Process.OccsAll.bind {A B : Type} {P : Occurrence → Prop} :
    ∀ (p : Process S H A) (f : A → Process S H B),
      p.OccsAll occ P → (∀ a, (f a).OccsAll occ P) → (p.bind f).OccsAll occ P
  | .done a, _, _, after => after a
  | .halt _, _, _, _ => trivial
  | .call _ k, f, ⟨here, later⟩, after =>
      ⟨here, fun v => Process.OccsAll.bind (k v) f (later v) after⟩

theorem Process.OccsAll.and {A : Type} {P Q : Occurrence → Prop} :
    ∀ {p : Process S H A}, p.OccsAll occ P → p.OccsAll occ Q →
      p.OccsAll occ (fun at_ => P at_ ∧ Q at_)
  | .done _, _, _ => trivial
  | .halt _, _, _ => trivial
  | .call _ _, ⟨hereP, laterP⟩, ⟨hereQ, laterQ⟩ =>
      ⟨fun at_ found => ⟨hereP at_ found, hereQ at_ found⟩,
        fun v => Process.OccsAll.and (laterP v) (laterQ v)⟩

/-- A process then another, where no occurrence of the first is one of the second. -/
theorem Process.OccsOnce.bind {A B : Type} {P Q : Occurrence → Prop}
    (apart : ∀ at_, P at_ → Q at_ → False) :
    ∀ (p : Process S H A) (f : A → Process S H B),
      p.OccsAll occ P → p.OccsOnce occ →
      (∀ a, (f a).OccsAll occ Q ∧ (f a).OccsOnce occ) → (p.bind f).OccsOnce occ
  | .done a, _, _, _, after => (after a).2
  | .halt _, _, _, _, _ => trivial
  | .call _ k, f, ⟨here, later⟩, once, after => fun v =>
      ⟨fun at_ found => Process.OccsAll.bind (k v) f ((once v).1 at_ found) fun a =>
          Process.OccsAll.mono
            (fun at' second (same : at' = at_) => apart _ (same.symm ▸ here at_ found) second)
            (after a).1,
        Process.OccsOnce.bind apart (k v) f (later v) (once v).2 after⟩

/-- A process none of whose effects has an occurrence asks none twice. -/
theorem Process.OccsOnce.of_none {A : Type} :
    ∀ {p : Process S H A}, p.OccsAll occ (fun _ => False) → p.OccsOnce occ
  | .done _, _ => trivial
  | .halt _, _ => trivial
  | .call _ _, ⟨here, later⟩ => fun v =>
      ⟨fun at_ found => (here at_ found).elim, Process.OccsOnce.of_none (later v)⟩

/-- The occurrences of a process are of the addresses given under a base path, each once. -/
private def Footed {A : Type} (occ : S.Op → Option Occurrence) (base : List Frame)
    (addrs : List (List (Key × Nat) × Key)) (p : Process S H A) : Prop :=
  p.OccsAll occ (OccUnder base addrs) ∧ p.OccsOnce occ

private theorem occUnder_nil {base : List Frame} {at_ : Occurrence} : ¬ OccUnder base [] at_ :=
  fun ⟨_, _, inside, _⟩ => nomatch inside

private theorem Footed.mono {A : Type} {base : List Frame}
    {a₁ a₂ : List (List (Key × Nat) × Key)} {p : Process S H A} (inside : ∀ x ∈ a₁, x ∈ a₂)
    (h : Footed occ base a₁ p) : Footed occ base a₂ p :=
  ⟨h.1.mono fun _ => occUnder_mono inside, h.2⟩

private theorem Footed.none {A : Type} {base : List Frame} {p : Process S H A}
    (h : p.OccsAll occ (fun _ => False)) : Footed occ base [] p :=
  ⟨h.mono fun _ => False.elim, Process.OccsOnce.of_none h⟩

private theorem Footed.step {A B : Type} {base : List Frame}
    {a₁ a₂ all : List (List (Key × Nat) × Key)} (p : Process S H A) (f : A → Process S H B)
    (apart : ∀ at_, OccUnder base a₁ at_ → OccUnder base a₂ at_ → False)
    (first : ∀ x ∈ a₁, x ∈ all) (second : ∀ x ∈ a₂, x ∈ all)
    (head : Footed occ base a₁ p) (rest : ∀ a, Footed occ base a₂ (f a)) :
    Footed occ base all (p.bind f) :=
  ⟨Process.OccsAll.bind p f (head.1.mono fun _ => occUnder_mono first) fun a =>
      (rest a).1.mono fun _ => occUnder_mono second,
    Process.OccsOnce.bind apart p f head.1 head.2 rest⟩

end Fold

section FoldOfTerm

variable {D : Dialect} (sem : Semantics D) (occ : sem.S.Op → Option Occurrence)

mutual
  /-- **The occurrences of a term's fold are of its addresses, each once**, for every semantics
  whose operations are so at their own address and whose marks have no occurrence. -/
  private theorem Term.denote_footed
      (ops : ∀ {ins res : List D.Ty} (key : Key) (o : D.Op ins res) (base : List Frame)
        (blocks : List (Key × Nat)) (vs : HList sem.Val ins),
        Footed occ base [(blocks, key)] (sem.op key o (base ++ blockFrames blocks) vs))
      (begins : ∀ (w : D.Who) (key : Key) (path : List Frame),
        (sem.begin w key path).OccsAll occ (fun _ => False))
      (settles : ∀ (w : D.Who) (key : Key) (path : List Frame),
        (sem.settle w key path).OccsAll occ (fun _ => False)) :
      ∀ {Γ : Ctx D.Ty} {outs : List D.Ty} (t : Term D Γ outs) (base : List Frame)
        (blocks : List (Key × Nat)) (bKeys : List Key) (env : Env sem.Val Γ),
        (t.addresses blocks).Nodup →
        (∀ bk ∈ bKeys, ∀ x ∈ t.addresses blocks, x.2 ≠ bk) →
        (∀ p ∈ blocks, p.1 ∈ bKeys) →
        (∀ k ∈ t.blockKeys, k ∈ bKeys) →
        Footed occ base (t.addresses blocks) (t.denote sem (base ++ blockFrames blocks) env)
    | _, _, .ret _, _, _, _, _, _, _, _, _ => ⟨trivial, trivial⟩
    | _, _, .step key i results rest, base, blocks, bKeys, env, hnd, hblk, hb, hbk => by
        have whole := addresses_blocks_in (.step key i results rest) blocks bKeys hb hbk
        simp only [Term.addresses, List.nodup_append] at hnd
        simp only [Term.blockKeys, List.mem_append] at hbk
        simp only [Term.addresses, List.mem_append] at hblk whole
        simp only [Term.denote, Term.addresses]
        refine Footed.step _ _ ?_ (fun _ h => List.mem_append_left _ h)
          (fun _ h => List.mem_append_right _ h)
          (Instr.denote_footed ops begins settles key i base blocks bKeys env hnd.1
            (fun bk inB x hx => hblk bk inB x (.inl hx)) hb (fun k hk => hbk k (.inl hk)))
          (fun values => Term.denote_footed ops begins settles rest base blocks bKeys _ hnd.2.1
            (fun bk inB x hx => hblk bk inB x (.inr hx)) hb (fun k hk => hbk k (.inr hk)))
        exact occUnder_disjoint (bKeys := bKeys) (fun x hx hxr => hnd.2.2 x hx x hxr rfl)
          (fun bk inB x hx => hblk bk inB x (List.mem_append.mp hx))
          (fun x hx => whole x (List.mem_append.mp hx))
  private theorem Instr.denote_footed
      (ops : ∀ {ins res : List D.Ty} (key : Key) (o : D.Op ins res) (base : List Frame)
        (blocks : List (Key × Nat)) (vs : HList sem.Val ins),
        Footed occ base [(blocks, key)] (sem.op key o (base ++ blockFrames blocks) vs))
      (begins : ∀ (w : D.Who) (key : Key) (path : List Frame),
        (sem.begin w key path).OccsAll occ (fun _ => False))
      (settles : ∀ (w : D.Who) (key : Key) (path : List Frame),
        (sem.settle w key path).OccsAll occ (fun _ => False)) (key : Key) :
      ∀ {Γ : Ctx D.Ty} {mid : List D.Ty} (i : Instr D Γ mid) (base : List Frame)
        (blocks : List (Key × Nat)) (bKeys : List Key) (env : Env sem.Val Γ),
        (i.addresses blocks key).Nodup →
        (∀ bk ∈ bKeys, ∀ x ∈ i.addresses blocks key, x.2 ≠ bk) →
        (∀ p ∈ blocks, p.1 ∈ bKeys) →
        (∀ k ∈ i.blockKeys key, k ∈ bKeys) →
        Footed occ base (i.addresses blocks key)
          (Instr.denote sem key i (base ++ blockFrames blocks) env)
    | _, _, .op o operands, base, blocks, _, env, _, _, _, _ =>
        ops key o base blocks (env.all operands)
    | _, _, .guard w c ok why, base, blocks, _, env, _, _, _, _ => by
        simp only [Instr.denote]
        cases sem.holds ok (env.get c) <;> exact ⟨trivial, trivial⟩
    | _, _, .choose w c ok gives onTrue onFalse, base, blocks, bKeys, env, hnd, hblk, hb, hbk => by
        simp only [Instr.addresses, List.nodup_cons, List.nodup_append] at hnd
        simp only [Instr.blockKeys, List.mem_append] at hbk
        simp only [Instr.addresses, List.mem_cons, List.mem_append] at hblk
        simp only [Instr.denote]
        cases sem.holds ok (env.get c)
        · exact (Term.denote_footed ops begins settles onFalse base blocks bKeys env hnd.2.2.1
            (fun bk inB x hx => hblk bk inB x (.inr (.inr hx))) hb
            (fun k hk => hbk k (.inr hk))).mono fun x hx => by
              simp [Instr.addresses, hx]
        · exact (Term.denote_footed ops begins settles onTrue base blocks bKeys env hnd.2.1
            (fun bk inB x hx => hblk bk inB x (.inr (.inl hx))) hb
            (fun k hk => hbk k (.inl hk))).mono fun x hx => by
              simp [Instr.addresses, hx]
    | _, _, .cases w x ok gives arms, base, blocks, bKeys, env, hnd, hblk, hb, hbk => by
        simp only [Instr.addresses, List.nodup_cons] at hnd
        simp only [Instr.addresses, List.mem_cons] at hblk
        simp only [Instr.denote]
        exact (Arms.denote_footed ops begins settles arms base blocks bKeys env
          (sem.pick ok (env.get x)) hnd.2 (fun bk inB a ha => hblk bk inB a (.inr ha)) hb
          hbk).mono fun a ha => by simp [Instr.addresses, ha]
    | _, _, .loop (carried := carried) (each := each) w times gives initial inputs body, base,
        blocks, bKeys, env, hnd, hblk, hb, hbk => by
        simp only [Instr.addresses, List.nodup_cons] at hnd
        simp only [Instr.addresses, List.mem_cons] at hblk
        have shift : body.addresses blocks =
            (body.addresses []).map (fun p => (blocks ++ p.1, p.2)) := by
          simpa using addresses_shift body blocks []
        have bodyAt : ∀ i (state : sem.LoopState carried each),
            (sem.loopStep w inputs (fun path' env' => body.denote sem path' env') key
              (base ++ blockFrames blocks) env i state).OccsAll occ
                (fun at_ => ∃ tail, Frame.AllOfProgram tail ∧
                  at_.path = base ++ blockFrames blocks ++ .iteration key i :: tail) ∧
              (sem.loopStep w inputs (fun path' env' => body.denote sem path' env') key
                (base ++ blockFrames blocks) env i state).OccsOnce occ := by
          intro i state
          have inner := Term.denote_footed ops begins settles body
            (base ++ blockFrames blocks ++ [.iteration key i]) [] bKeys
            (env.extend inputs (.cons (sem.index w i) state.1))
            (nodup_of_map_shift (shift ▸ hnd.2))
            (fun bk inB x hx => hblk bk inB (blocks ++ x.1, x.2)
              (.inr (shift ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)))
            (fun _ h => nomatch h) hbk
          rw [show blockFrames [] = [] from rfl, List.append_nil] at inner
          simp only [Semantics.loopStep]
          refine ⟨Process.OccsAll.bind _ _ (inner.1.mono fun at_ under => ?_) fun _ => trivial,
            Process.OccsOnce.bind (P := fun _ => True) (Q := fun _ => False)
              (fun _ _ h => h) _ _ (inner.1.mono fun _ _ => trivial) inner.2
              fun _ => ⟨trivial, trivial⟩⟩
          obtain ⟨tail, at', plain⟩ := occUnder_hasPrefix under
          exact ⟨tail, plain, by simpa [List.append_assoc] using at'⟩
        have iterated : ∀ (n start : Nat) (state : sem.LoopState carried each),
            (Process.iterate n
              (sem.loopStep w inputs (fun path' env' => body.denote sem path' env') key
                (base ++ blockFrames blocks) env) start state).OccsAll occ
                (fun at_ => ∃ j tail, start ≤ j ∧ Frame.AllOfProgram tail ∧
                  at_.path = base ++ blockFrames blocks ++ .iteration key j :: tail) ∧
              (Process.iterate n
                (sem.loopStep w inputs (fun path' env' => body.denote sem path' env') key
                  (base ++ blockFrames blocks) env) start state).OccsOnce occ := by
          intro n
          induction n with
          | zero => intro _ _; exact ⟨trivial, trivial⟩
          | succ m ih =>
              intro start state
              simp only [Process.iterate]
              have one := bodyAt start state
              have apart : ∀ (at_ : Occurrence),
                  (∃ tail, Frame.AllOfProgram tail ∧
                    at_.path = base ++ blockFrames blocks ++ .iteration key start :: tail) →
                  (∃ j tail, start + 1 ≤ j ∧ Frame.AllOfProgram tail ∧
                    at_.path = base ++ blockFrames blocks ++ .iteration key j :: tail) →
                  False := by
                rintro at_ ⟨t1, _, hp1⟩ ⟨j, t2, hle, _, hp2⟩
                have same := list_eq_append_head_ne (hp1.symm.trans hp2)
                cases same
                omega
              exact ⟨Process.OccsAll.bind _ _
                  (one.1.mono fun _ ⟨t, plain, hp⟩ => ⟨start, t, Nat.le_refl _, plain, hp⟩)
                  (fun next => (ih (start + 1) next).1.mono fun _ ⟨j, t, hle, plain, hp⟩ =>
                    ⟨j, t, Nat.le_trans (Nat.le_succ _) hle, plain, hp⟩),
                Process.OccsOnce.bind apart _ _ one.1 one.2 fun next => ih (start + 1) next⟩
        have all := iterated (sem.times times env) 0 (env.all initial, HList.empties each)
        simp only [Instr.denote]
        refine Footed.mono (a₁ := [(blocks, key)]) (fun x hx => by
          rw [List.mem_singleton.mp hx]; exact List.mem_cons_self) ?_
        exact ⟨Process.OccsAll.bind _ _
            (all.1.mono fun _ ⟨j, tail, _, plain, hp⟩ =>
              ⟨blocks, key, List.mem_singleton_self _, .inr ⟨tail, plain, .inr ⟨j, hp⟩⟩⟩)
            fun _ => trivial,
          Process.OccsOnce.bind (P := fun _ => True) (Q := fun _ => False) (fun _ _ h => h) _ _
            (all.1.mono fun _ _ => trivial) all.2 fun _ => ⟨trivial, trivial⟩⟩
    | _, _, .block number body, base, blocks, bKeys, env, hnd, hblk, hb, hbk => by
        simp only [Instr.addresses] at hnd hblk
        simp only [Instr.blockKeys, List.mem_cons] at hbk
        have path : base ++ blockFrames blocks ++ [.iteration key number] =
            base ++ blockFrames (blocks ++ [(key, number)]) := by
          rw [blockFrames_append, List.append_assoc]; rfl
        simp only [Instr.denote, Instr.addresses, path]
        exact Term.denote_footed ops begins settles body base (blocks ++ [(key, number)]) bKeys
          env hnd hblk
          (fun p hp => by
            rcases List.mem_append.mp hp with hp | hp
            · exact hb p hp
            · rw [List.mem_singleton.mp hp]; exact hbk key (.inl rfl))
          (fun k hk => hbk k (.inr hk))
    | _, _, .attempt w owns inputs body, base, blocks, bKeys, env, hnd, hblk, hb, hbk => by
        simp only [Instr.addresses, List.nodup_cons] at hnd
        simp only [Instr.addresses, List.mem_cons] at hblk
        simp only [Instr.denote]
        refine Footed.mono (a₁ := body.addresses blocks) (fun x hx => by
          simp [Instr.addresses, hx]) ?_
        refine Footed.step (a₁ := []) _ _ (fun _ none _ => occUnder_nil none)
          (fun _ h => nomatch h) (fun _ h => h) (Footed.none (begins w key _)) fun n => ?_
        refine Footed.step (a₂ := []) _ _ (fun _ _ none => occUnder_nil none) (fun _ h => h)
          (fun _ h => nomatch h)
          (Term.denote_footed ops begins settles body base blocks bKeys _ hnd.2
            (fun bk inB x hx => hblk bk inB x (.inr hx)) hb hbk) fun mids => ?_
        exact Footed.step (a₁ := []) (a₂ := []) _ _ (fun _ none _ => occUnder_nil none)
          (fun _ h => h) (fun _ h => h) (Footed.none (settles w key _)) fun _ => ⟨trivial, trivial⟩
  private theorem Arms.denote_footed
      (ops : ∀ {ins res : List D.Ty} (key : Key) (o : D.Op ins res) (base : List Frame)
        (blocks : List (Key × Nat)) (vs : HList sem.Val ins),
        Footed occ base [(blocks, key)] (sem.op key o (base ++ blockFrames blocks) vs))
      (begins : ∀ (w : D.Who) (key : Key) (path : List Frame),
        (sem.begin w key path).OccsAll occ (fun _ => False))
      (settles : ∀ (w : D.Who) (key : Key) (path : List Frame),
        (sem.settle w key path).OccsAll occ (fun _ => False)) :
      ∀ {Γ : Ctx D.Ty} {mid payloads : List D.Ty} (arms : Arms D Γ mid payloads)
        (base : List Frame) (blocks : List (Key × Nat)) (bKeys : List Key) (env : Env sem.Val Γ)
        (pick : Pick sem.Val payloads),
        (arms.addresses blocks).Nodup →
        (∀ bk ∈ bKeys, ∀ x ∈ arms.addresses blocks, x.2 ≠ bk) →
        (∀ p ∈ blocks, p.1 ∈ bKeys) →
        (∀ k ∈ arms.blockKeys, k ∈ bKeys) →
        Footed occ base (arms.addresses blocks)
          (arms.denote sem (base ++ blockFrames blocks) env pick)
    | _, _, _, .cons inputs arm rest, base, blocks, bKeys, env, .here v, hnd, hblk, hb, hbk => by
        simp only [Arms.addresses, List.nodup_append] at hnd
        simp only [Arms.addresses, List.mem_append] at hblk
        simp only [Arms.blockKeys, List.mem_append] at hbk
        simp only [Arms.denote]
        exact (Term.denote_footed ops begins settles arm base blocks bKeys _ hnd.1
          (fun bk inB x hx => hblk bk inB x (.inl hx)) hb (fun k hk => hbk k (.inl hk))).mono
          fun x hx => by simp [Arms.addresses, hx]
    | _, _, _, .cons inputs arm rest, base, blocks, bKeys, env, .there p, hnd, hblk, hb, hbk => by
        simp only [Arms.addresses, List.nodup_append] at hnd
        simp only [Arms.addresses, List.mem_append] at hblk
        simp only [Arms.blockKeys, List.mem_append] at hbk
        simp only [Arms.denote]
        exact (Arms.denote_footed ops begins settles rest base blocks bKeys env p hnd.2.1
          (fun bk inB x hx => hblk bk inB x (.inr hx)) hb (fun k hk => hbk k (.inr hk))).mono
          fun x hx => by simp [Arms.addresses, hx]
end

end FoldOfTerm

/-! ## The process with marks -/

/-- The occurrence of an effect of a process with marks: an event's. A mark of an attempt has
none. -/
def MarkedOp.occurrence : MarkedOp M → Option Occurrence
  | .event op => some (GOp.occurrence M op)
  | .begin _ _ => none
  | .settle _ _ => none

theorem Process.OccsAll.map {S : Sig} {H A B : Type} {occ : S.Op → Option Occurrence}
    {P : Occurrence → Prop} (g : A → B) :
    ∀ (p : Process S H A), p.OccsAll occ P → (p.map g).OccsAll occ P
  | .done _, _ => trivial
  | .halt _, _ => trivial
  | .call _ k, ⟨here, later⟩ => ⟨here, fun v => Process.OccsAll.map g (k v) (later v)⟩

theorem Process.OccsOnce.map {S : Sig} {H A B : Type} {occ : S.Op → Option Occurrence}
    (g : A → B) : ∀ (p : Process S H A), p.OccsOnce occ → (p.map g).OccsOnce occ
  | .done _, _ => trivial
  | .halt _, _ => trivial
  | .call _ k, once => fun v =>
      ⟨fun at_ found => Process.OccsAll.map g (k v) ((once v).1 at_ found),
        Process.OccsOnce.map g (k v) (once v).2⟩

theorem mapMarked_occsAll {A : Type} {P : Occurrence → Prop} (ρ : Role → Role) :
    ∀ (p : Marked M A), p.OccsAll (MarkedOp.occurrence M) P →
      (mapMarked M ρ p).OccsAll (MarkedOp.occurrence M) P
  | .done _, _ => trivial
  | .halt _, _ => trivial
  | .call (.event (.flow ..)) k, ⟨here, later⟩ =>
      ⟨here, fun v => mapMarked_occsAll ρ (k v) (later v)⟩
  | .call (.event (.given ..)) k, ⟨here, later⟩ =>
      ⟨here, fun v => mapMarked_occsAll ρ (k v) (later v)⟩
  | .call (.begin ..) k, ⟨_, later⟩ =>
      ⟨fun _ found => (nomatch found), fun v => mapMarked_occsAll ρ (k v) (later v)⟩
  | .call (.settle ..) k, ⟨_, later⟩ =>
      ⟨fun _ found => (nomatch found), fun v => mapMarked_occsAll ρ (k v) (later v)⟩

theorem mapMarked_occsOnce {A : Type} (ρ : Role → Role) :
    ∀ (p : Marked M A), p.OccsOnce (MarkedOp.occurrence M) →
      (mapMarked M ρ p).OccsOnce (MarkedOp.occurrence M)
  | .done _, _ => trivial
  | .halt _, _ => trivial
  | .call (.event (.flow ..)) k, once => fun v =>
      ⟨fun at_ found => mapMarked_occsAll M ρ (k v) ((once v).1 at_ found),
        mapMarked_occsOnce ρ (k v) (once v).2⟩
  | .call (.event (.given ..)) k, once => fun v =>
      ⟨fun at_ found => mapMarked_occsAll M ρ (k v) ((once v).1 at_ found),
        mapMarked_occsOnce ρ (k v) (once v).2⟩
  | .call (.begin ..) k, once => fun v =>
      ⟨fun _ found => (nomatch found), mapMarked_occsOnce ρ (k v) (once v).2⟩
  | .call (.settle ..) k, once => fun v =>
      ⟨fun _ found => (nomatch found), mapMarked_occsOnce ρ (k v) (once v).2⟩

/-- A mark of an attempt has no occurrence. -/
theorem markBegin_occsAll (w : Holders) (at_ : Occurrence) :
    (markBegin M w at_).OccsAll (MarkedOp.occurrence M) (fun _ => False) := by
  unfold markBegin
  split
  · exact ⟨fun _ found => (nomatch found), fun _ => trivial⟩
  · trivial

theorem markEnd_occsAll (w : Holders) (at_ : Occurrence) :
    (markEnd M w at_).OccsAll (MarkedOp.occurrence M) (fun _ => False) := by
  unfold markEnd
  split
  · exact ⟨fun _ found => (nomatch found), fun _ => trivial⟩
  · trivial

/-- The occurrences of an operation of a protocol are of its own address, each once, where
those of each callee are under the callee's path, each once. -/
private theorem markedOp_footed {hs : Headers V} (fns : FnTable M hs.fns)
    (mTable : MTable M hs.protocols)
    (callees : ∀ hdr (callee : Member hs.protocols hdr) (path : List Frame)
      (args : HList (LVal M) hdr.ins),
      (mTable hdr callee path args).OccsAll (MarkedOp.occurrence M)
          (fun at_ => ∃ tail, at_.path = path ++ tail ∧ Frame.AllOfProgram tail) ∧
        (mTable hdr callee path args).OccsOnce (MarkedOp.occurrence M))
    {ins res : List (LTy V)} (key : Key) (o : ProtocolOp V hs ins res) (base : List Frame)
    (blocks : List (Key × Nat)) (vs : HList (LVal M) ins) :
    Footed (MarkedOp.occurrence M) base [(blocks, key)]
      (markedOp M fns mTable key o (base ++ blockFrames blocks) vs) := by
  have here : OccUnder base [(blocks, key)] ⟨base ++ blockFrames blocks, key⟩ :=
    ⟨blocks, key, List.mem_singleton_self _, .inl rfl⟩
  cases o with
  | compute R op operands types held acts =>
      simp only [markedOp]
      cases localOp M fns op (computeArgs M types vs) with
      | done _ => exact ⟨trivial, trivial⟩
      | halt _ => exact ⟨trivial, trivial⟩
      | call op _ => cases op
  | narrow R among =>
      obtain ⟨x, rfl⟩ := HList.one vs
      exact ⟨trivial, trivial⟩
  | flow kind giver getters holds unique =>
      obtain ⟨x, rfl⟩ := HList.one vs
      exact ⟨⟨fun _ found => Option.some.inj found ▸ here, fun _ => trivial⟩,
        fun _ => ⟨fun _ _ => trivial, trivial⟩⟩
  | given kind owner hearers operands τ typed held unique =>
      exact ⟨⟨fun _ found => Option.some.inj found ▸ here, fun _ => trivial⟩,
        fun _ => ⟨fun _ _ => trivial, trivial⟩⟩
  | apply callee peers distinct covers operands fits =>
      simp only [markedOp]
      have call := callees _ callee (base ++ blockFrames blocks ++ [.application key])
        (unmapAll M (RoleMap.ofList peers distinct).to (fitAll M fits vs))
      exact ⟨Process.OccsAll.map _ _ (mapMarked_occsAll M _ _
          (call.1.mono fun at_ ⟨tail, under, plain⟩ =>
            ⟨blocks, key, List.mem_singleton_self _,
              .inr ⟨tail, plain, .inl (by simpa [List.append_assoc] using under)⟩⟩)),
        Process.OccsOnce.map _ _ (mapMarked_occsOnce M _ _ call.2)⟩

private theorem defs_mTable_footed :
    ∀ {hs : Headers V} (defs : Defs V hs) (hdr : ProtocolHeader V)
      (callee : Member hs.protocols hdr) (path : List Frame) (args : HList (LVal M) hdr.ins),
      (Defs.mTable M defs hdr callee path args).OccsAll (MarkedOp.occurrence M)
          (fun at_ => ∃ tail, at_.path = path ++ tail ∧ Frame.AllOfProgram tail) ∧
        (Defs.mTable M defs hdr callee path args).OccsOnce (MarkedOp.occurrence M)
  | _, .nil, _, p, _, _ => nomatch p
  | _, .fn _ _ _ _ rest _, hdr, callee, path, args =>
      defs_mTable_footed rest hdr callee path args
  | _, .protocol hdr inputs body ok rest, _, callee, path, args => by
      cases callee with
      | head =>
          have distinct := ok.distinct
          unfold Term.Distinct at distinct
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne,
            ne_eq] at distinct
          have folded := Term.denote_footed
            (markedSem M (Defs.fnTable M rest) (Defs.mTable M rest)) (MarkedOp.occurrence M)
            (fun key o base blocks vs =>
              markedOp_footed M _ _ (defs_mTable_footed rest) key o base blocks vs)
            (fun w key path => markBegin_occsAll M w ⟨path, key⟩)
            (fun w key path => markEnd_occsAll M w ⟨path, key⟩)
            body path [] body.blockKeys (Env.empty.extend inputs args) distinct.1 distinct.2
            (fun _ h => nomatch h) (fun _ h => h)
          simp only [blockFrames, List.map_nil, List.append_nil] at folded
          exact ⟨folded.1.mono fun _ => occUnder_hasPrefix, folded.2⟩
      | tail callee => exact defs_mTable_footed rest _ callee path args

unseal protocolMarked in
/-- **Along every path of a typed protocol with its marks, no event's occurrence is asked
twice**, whatever number a beginning is answered with. -/
theorem protocolMarked_occsOnce (p : Typed V) {hdr : ProtocolHeader V}
    (callee : Member p.headers.protocols hdr) (path : List Frame)
    (args : HList (LVal M) hdr.ins) :
    (protocolMarked M p callee path args).OccsOnce (MarkedOp.occurrence M) :=
  (defs_mTable_footed M p.defs hdr callee path args).2

unseal protocolMarked in
/-- Every occurrence of a typed protocol with its marks is under the path that the meaning was
given, by frames of a program: applications and iterations. -/
theorem protocolMarked_occsUnder (p : Typed V) {hdr : ProtocolHeader V}
    (callee : Member p.headers.protocols hdr) (path : List Frame)
    (args : HList (LVal M) hdr.ins) :
    (protocolMarked M p callee path args).OccsAll (MarkedOp.occurrence M)
      (fun at_ => ∃ tail, at_.path = path ++ tail ∧ Frame.AllOfProgram tail) :=
  (defs_mTable_footed M p.defs hdr callee path args).1

/-- From a path of frames of a program, every occurrence of a typed protocol with its marks is
an occurrence of a program. -/
theorem protocolMarked_occsOfProgram (p : Typed V) {hdr : ProtocolHeader V}
    (callee : Member p.headers.protocols hdr) (path : List Frame)
    (root : Frame.AllOfProgram path) (args : HList (LVal M) hdr.ins) :
    (protocolMarked M p callee path args).OccsAll (MarkedOp.occurrence M)
      Occurrence.OfProgram :=
  (protocolMarked_occsUnder M p callee path args).mono
    fun _ ⟨_, under, made⟩ => Occurrence.ofProgram_of_append under root made

/-! ## Resolved as written: the protocol's meaning -/

theorem Marked.plain_occsIn {A : Type} {P : Occurrence → Prop} :
    ∀ (p : Marked M A), p.OccsAll (MarkedOp.occurrence M) P →
      Protocol.OccsIn M P (Marked.plain M p)
  | .done _, _ => trivial
  | .halt _, _ => trivial
  | .call (.event _) k, ⟨here, later⟩ =>
      ⟨here _ rfl, fun v => Marked.plain_occsIn (k v) (later v)⟩
  | .call (.begin _ _) k, ⟨_, later⟩ => Marked.plain_occsIn (k 0) (later 0)
  | .call (.settle _ _) k, ⟨_, later⟩ => Marked.plain_occsIn (k ()) (later ())

theorem Marked.plain_uniqueOccs {A : Type} :
    ∀ (p : Marked M A), p.OccsOnce (MarkedOp.occurrence M) →
      Protocol.UniqueOccs M (Marked.plain M p)
  | .done _, _ => trivial
  | .halt _, _ => trivial
  | .call (.event _) k, once => fun v =>
      ⟨Marked.plain_occsIn M (k v) ((once v).1 _ rfl), Marked.plain_uniqueOccs (k v) (once v).2⟩
  | .call (.begin _ _) k, once => Marked.plain_uniqueOccs (k 0) (once 0).2
  | .call (.settle _ _) k, once => Marked.plain_uniqueOccs (k ()) (once ()).2

theorem Protocol.occsIn_of_map {A B : Type} {P : Occurrence → Prop} (g : A → B) :
    ∀ (p : Protocol M A), Protocol.OccsIn M P (p.map g) → Protocol.OccsIn M P p
  | .done _, _ => trivial
  | .halt _, _ => trivial
  | .call _ k, ⟨here, later⟩ => ⟨here, fun v => Protocol.occsIn_of_map g (k v) (later v)⟩

theorem Protocol.uniqueOccs_of_map {A B : Type} (g : A → B) :
    ∀ (p : Protocol M A), Protocol.UniqueOccs M (p.map g) → Protocol.UniqueOccs M p
  | .done _, _ => trivial
  | .halt _, _ => trivial
  | .call _ k, once => fun v =>
      ⟨Protocol.occsIn_of_map M g (k v) (once v).1, Protocol.uniqueOccs_of_map g (k v) (once v).2⟩

/-- Along every execution path of a typed protocol, no occurrence is queried twice. -/
theorem protocolMeaning_uniqueOccs (p : Typed V) {hdr : ProtocolHeader V}
    (callee : Member p.headers.protocols hdr) (path : List Frame)
    (args : HList (LVal M) hdr.ins) :
    Protocol.UniqueOccs M (protocolMeaning M p callee path args) :=
  Protocol.uniqueOccs_of_map M Prod.fst _
    (protocolMarked_plain M p callee path args ▸
      Marked.plain_uniqueOccs M _ (protocolMarked_occsOnce M p callee path args))

/-- Every occurrence of a typed protocol's meaning is under the path that the meaning was given,
by frames of a program: applications and iterations. -/
theorem protocolMeaning_occsUnder (p : Typed V) {hdr : ProtocolHeader V}
    (callee : Member p.headers.protocols hdr) (path : List Frame)
    (args : HList (LVal M) hdr.ins) :
    Protocol.OccsIn M
      (fun occ => ∃ tail, occ.path = path ++ tail ∧ Frame.AllOfProgram tail)
      (protocolMeaning M p callee path args) :=
  Protocol.occsIn_of_map M Prod.fst _
    (protocolMarked_plain M p callee path args ▸
      Marked.plain_occsIn M _ (protocolMarked_occsUnder M p callee path args))

/-- From a path of frames of a program, every occurrence of a typed protocol's meaning is an
occurrence of a program. An occurrence under the frame of an attempt, which a deployment that
retries puts in front, is then none of them (`Occurrence.under_ne_ofProgram`). -/
theorem protocolMeaning_occsOfProgram (p : Typed V) {hdr : ProtocolHeader V}
    (callee : Member p.headers.protocols hdr) (path : List Frame)
    (root : Frame.AllOfProgram path) (args : HList (LVal M) hdr.ins) :
    Protocol.OccsIn M Occurrence.OfProgram (protocolMeaning M p callee path args) :=
  Protocol.occsIn_mono M
    (fun _ ⟨_, under, made⟩ => Occurrence.ofProgram_of_append under root made)
    (protocolMeaning_occsUnder M p callee path args)

end UniqueOccs

end

end Zkc.Core
