module

public import Zkc.Core.Meaning.Program

@[expose] public section

/-!
A role's process conforms to the shape of its protocol.

`Shape.Conforms fnStop j ren path K p`: the process `p` of the role `j` (numbered as in the shape),
whose peers are renamed by `ren`, at the path `path`, does what the shape says and then
satisfies `K`. Defined by recursion on the shape, as a transformer of the condition on what
follows: an event the role takes part in is its effect, then for every reply the rest; one arm
of a choice that the role performs; some number of iterations of a loop that it performs, each
under its frame; the callee's shape under an application, at the role that it plays there; the
body of a block under its frame; a guard that it performs goes on or stops with its reason;
the two marks around an attempt's body for its owner; and at every point a stop that the
functions may make (`fnStop`).
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

/-- The process stops with a stop that the functions may make. -/
def Program.Stopped (fnStop : Stop → Prop) {A : Type} (p : Program M A) : Prop :=
  ∃ why, p = .halt why ∧ fnStop why

/-- The end of an attempt's body at an occurrence, then what follows. -/
def Program.SettlesAt {A : Type} (at_ : Occurrence) (K : Program M A → Prop) (p : Program M A) : Prop :=
  ∃ k, p = .call (.settle at_) k ∧ ∀ u, K (k u)

/-- `n` iterations of a loop's body from the number `i`, each under its frame, then `K`. -/
def Shape.Iterations {A : Type} (body : List Frame → (Program M A → Prop) → Program M A → Prop)
    (key : Key) (path : List Frame) : Nat → Nat → (Program M A → Prop) → Program M A → Prop
  | 0, _, K => K
  | n + 1, i, K => body (path ++ [.iteration key i]) (Shape.Iterations body key path n (i + 1) K)

mutual
  /-- **The process of a role conforms to a shape**, then satisfies `K`. -/
  def Shape.Conforms (fnStop : Stop → Prop) {A : Type} :
      Shape V → Role → (Role → Role) → List Frame → (Program M A → Prop) → Program M A → Prop
    | .nil, _, _, _, K, p => Program.Stopped M fnStop p ∨ K p
    | .event key (.flow kind giver getters) τ rest, j, ren, path, K, p =>
        if j = giver then
          Program.Stopped M fnStop p ∨ ∃ x k, p = .call (.give kind (getters.map ren) ⟨path, key⟩ τ x) k ∧
            ∀ u, Shape.Conforms fnStop rest j ren path K (k u)
        else if j ∈ getters then
          Program.Stopped M fnStop p ∨ ∃ k, p = .call (.get kind (ren giver) ⟨path, key⟩ τ) k ∧
            ∀ x, Shape.Conforms fnStop rest j ren path K (k x)
        else Shape.Conforms fnStop rest j ren path K p
    | .event key (.given kind owner hearers) τ rest, j, ren, path, K, p =>
        if j = owner then
          Program.Stopped M fnStop p ∨ ∃ ins payload k,
            p = .call (.own kind (hearers.map ren) ⟨path, key⟩ ins payload τ) k ∧
            ∀ x, Shape.Conforms fnStop rest j ren path K (k x)
        else if j ∈ hearers then
          Program.Stopped M fnStop p ∨ ∃ k, p = .call (.hear kind (ren owner) ⟨path, key⟩ τ) k ∧
            ∀ x, Shape.Conforms fnStop rest j ren path K (k x)
        else Shape.Conforms fnStop rest j ren path K p
    | .choice _ ps arms rest, j, ren, path, K, p =>
        if j ∈ ps then Shapes.Conforms fnStop arms j ren path (Shape.Conforms fnStop rest j ren path K) p
        else Shape.Conforms fnStop rest j ren path K p
    | .loop key ps body rest, j, ren, path, K, p =>
        if j ∈ ps then
          ∃ n, Shape.Iterations M (fun path' K' q => Shape.Conforms fnStop body j ren path' K' q) key path n 0
            (Shape.Conforms fnStop rest j ren path K) p
        else Shape.Conforms fnStop rest j ren path K p
    | .apply key _ roles inner rest, j, ren, path, K, p =>
        Shape.Conforms fnStop inner ((RoleMap.ofRoles roles).back j) (fun x => ren ((RoleMap.ofRoles roles).to x))
          (path ++ [.application key]) (Shape.Conforms fnStop rest j ren path K) p
    | .block key number body rest, j, ren, path, K, p =>
        Shape.Conforms fnStop body j ren (path ++ [.iteration key number])
          (Shape.Conforms fnStop rest j ren path K) p
    | .guard key who why rest, j, ren, path, K, p =>
        if j ∈ who then
          p = .halt (.declared why ⟨path, key⟩) ∨ Shape.Conforms fnStop rest j ren path K p
        else Shape.Conforms fnStop rest j ren path K p
    | .attempt key w body rest, j, ren, path, K, p =>
        if j ∈ w then
          Program.Stopped M fnStop p ∨ ∃ k, p = .call (.begin ⟨path, key⟩) k ∧
            ∀ n, Shape.Conforms fnStop body j ren path
              (Program.SettlesAt M ⟨path, key⟩ (Shape.Conforms fnStop rest j ren path K)) (k n)
        else
          Shape.Conforms fnStop body j ren path (Shape.Conforms fnStop rest j ren path K) p
  /-- One of the arms. -/
  def Shapes.Conforms (fnStop : Stop → Prop) {A : Type} :
      Shapes V → Role → (Role → Role) → List Frame → (Program M A → Prop) → Program M A → Prop
    | .nil, _, _, _, _, p => Program.Stopped M fnStop p
    | .cons arm rest, j, ren, path, K, p =>
        Shape.Conforms fnStop arm j ren path K p ∨ Shapes.Conforms fnStop rest j ren path K p
end

/-! ## What follows, sequenced -/

variable {M}

theorem Program.Stopped.bind {fnStop : Stop → Prop} {A B : Type} {p : Program M A} (f : A → Program M B)
    (h : Program.Stopped M fnStop p) : Program.Stopped M fnStop (p.bind f) := by
  obtain ⟨why, rfl, ok⟩ := h
  exact ⟨why, rfl, ok⟩

theorem Shape.Iterations.bind {A B : Type} {f : A → Program M B}
    {bodyA : List Frame → (Program M A → Prop) → Program M A → Prop}
    {bodyB : List Frame → (Program M B → Prop) → Program M B → Prop} (key : Key) (path : List Frame)
    (hbody : ∀ path' (K : Program M A → Prop) (K' : Program M B → Prop) p,
      (∀ q, K q → K' (q.bind f)) → bodyA path' K p → bodyB path' K' (p.bind f)) :
    ∀ (n i : Nat) (K : Program M A → Prop) (K' : Program M B → Prop) p,
      (∀ q, K q → K' (q.bind f)) → Shape.Iterations M bodyA key path n i K p →
        Shape.Iterations M bodyB key path n i K' (p.bind f)
  | 0, _, _, _, _, hK, h => hK _ h
  | n + 1, i, K, K', p, hK, h =>
      hbody _ _ _ p (fun q hq => Shape.Iterations.bind key path hbody n (i + 1) K K' q hK hq) h

mutual
  /-- **Conformance is kept by sequencing**: what follows the shape is carried by the bind. -/
  theorem Shape.Conforms.bind {fnStop : Stop → Prop} {A B : Type} {f : A → Program M B} :
      ∀ (s : Shape V) (j : Role) (ren : Role → Role) (path : List Frame)
        (K : Program M A → Prop) (K' : Program M B → Prop) (p : Program M A),
        (∀ q, K q → K' (q.bind f)) → Shape.Conforms M fnStop s j ren path K p →
          Shape.Conforms M fnStop s j ren path K' (p.bind f)
    | .nil, _, _, _, K, K', p, hK, h => by
        rw [Shape.Conforms] at h ⊢
        exact h.imp (Program.Stopped.bind f) (hK p)
    | .event key (.flow kind giver getters) τ rest, j, ren, path, K, K', p, hK, h => by
        rw [Shape.Conforms] at h ⊢
        split
        · next hg =>
            rw [ite_eq_left hg] at h
            rcases h with h | ⟨x, k, rfl, hk⟩
            · exact .inl (Program.Stopped.bind f h)
            · exact .inr ⟨x, fun u => (k u).bind f, rfl,
                fun u => Shape.Conforms.bind rest j ren path K K' (k u) hK (hk u)⟩
        · next hg =>
            rw [ite_eq_right hg] at h
            split
            · next hm =>
                rw [ite_eq_left hm] at h
                rcases h with h | ⟨k, rfl, hk⟩
                · exact .inl (Program.Stopped.bind f h)
                · exact .inr ⟨fun u => (k u).bind f, rfl,
                    fun u => Shape.Conforms.bind rest j ren path K K' (k u) hK (hk u)⟩
            · next hm =>
                rw [ite_eq_right hm] at h
                exact Shape.Conforms.bind rest j ren path K K' p hK h
    | .event key (.given kind owner hearers) τ rest, j, ren, path, K, K', p, hK, h => by
        rw [Shape.Conforms] at h ⊢
        split
        · next ho =>
            rw [ite_eq_left ho] at h
            rcases h with h | ⟨ins, payload, k, rfl, hk⟩
            · exact .inl (Program.Stopped.bind f h)
            · exact .inr ⟨ins, payload, fun u => (k u).bind f, rfl,
                fun u => Shape.Conforms.bind rest j ren path K K' (k u) hK (hk u)⟩
        · next ho =>
            rw [ite_eq_right ho] at h
            split
            · next hh =>
                rw [ite_eq_left hh] at h
                rcases h with h | ⟨k, rfl, hk⟩
                · exact .inl (Program.Stopped.bind f h)
                · exact .inr ⟨fun u => (k u).bind f, rfl,
                    fun u => Shape.Conforms.bind rest j ren path K K' (k u) hK (hk u)⟩
            · next hh =>
                rw [ite_eq_right hh] at h
                exact Shape.Conforms.bind rest j ren path K K' p hK h
    | .choice key ps arms rest, j, ren, path, K, K', p, hK, h => by
        rw [Shape.Conforms] at h ⊢
        split
        · next hp =>
            rw [ite_eq_left hp] at h
            exact Shapes.Conforms.bind arms j ren path _ _ p
              (fun q hq => Shape.Conforms.bind rest j ren path K K' q hK hq) h
        · next hp =>
            rw [ite_eq_right hp] at h
            exact Shape.Conforms.bind rest j ren path K K' p hK h
    | .loop key ps body rest, j, ren, path, K, K', p, hK, h => by
        rw [Shape.Conforms] at h ⊢
        split
        · next hp =>
            rw [ite_eq_left hp] at h
            obtain ⟨n, hn⟩ := h
            exact ⟨n, Shape.Iterations.bind key path
              (fun path' K₁ K₁' q hK₁ hq => Shape.Conforms.bind body j ren path' K₁ K₁' q hK₁ hq)
              n 0 _ _ p (fun q hq => Shape.Conforms.bind rest j ren path K K' q hK hq) hn⟩
        · next hp =>
            rw [ite_eq_right hp] at h
            exact Shape.Conforms.bind rest j ren path K K' p hK h
    | .apply key callee roles inner rest, j, ren, path, K, K', p, hK, h => by
        rw [Shape.Conforms] at h ⊢
        exact Shape.Conforms.bind inner _ _ _ _ _ p
          (fun q hq => Shape.Conforms.bind rest j ren path K K' q hK hq) h
    | .block key number body rest, j, ren, path, K, K', p, hK, h => by
        rw [Shape.Conforms] at h ⊢
        exact Shape.Conforms.bind body _ _ _ _ _ p
          (fun q hq => Shape.Conforms.bind rest j ren path K K' q hK hq) h
    | .guard key who why rest, j, ren, path, K, K', p, hK, h => by
        rw [Shape.Conforms] at h ⊢
        split
        · next hw =>
            rw [ite_eq_left hw] at h
            rcases h with rfl | h
            · exact .inl rfl
            · exact .inr (Shape.Conforms.bind rest j ren path K K' p hK h)
        · next hw =>
            rw [ite_eq_right hw] at h
            exact Shape.Conforms.bind rest j ren path K K' p hK h
    | .attempt key w body rest, j, ren, path, K, K', p, hK, h => by
        rw [Shape.Conforms] at h ⊢
        split
        · next hw =>
            rw [ite_eq_left hw] at h
            rcases h with h | ⟨k, rfl, hk⟩
            · exact .inl (Program.Stopped.bind f h)
            · refine .inr ⟨fun n => (k n).bind f, rfl, fun n => ?_⟩
              refine Shape.Conforms.bind body j ren path _ _ (k n) (fun q hq => ?_) (hk n)
              obtain ⟨k', rfl, hk'⟩ := hq
              exact ⟨fun u => (k' u).bind f, rfl,
                fun u => Shape.Conforms.bind rest j ren path K K' (k' u) hK (hk' u)⟩
        · next hw =>
            rw [ite_eq_right hw] at h
            exact Shape.Conforms.bind body j ren path _ _ p
              (fun q hq => Shape.Conforms.bind rest j ren path K K' q hK hq) h
  theorem Shapes.Conforms.bind {fnStop : Stop → Prop} {A B : Type} {f : A → Program M B} :
      ∀ (ss : Shapes V) (j : Role) (ren : Role → Role) (path : List Frame)
        (K : Program M A → Prop) (K' : Program M B → Prop) (p : Program M A),
        (∀ q, K q → K' (q.bind f)) → Shapes.Conforms M fnStop ss j ren path K p →
          Shapes.Conforms M fnStop ss j ren path K' (p.bind f)
    | .nil, _, _, _, _, _, p, _, h => by
        rw [Shapes.Conforms] at h ⊢
        exact Program.Stopped.bind f h
    | .cons arm rest, j, ren, path, K, K', p, hK, h => by
        rw [Shapes.Conforms] at h ⊢
        exact h.imp (Shape.Conforms.bind arm j ren path K K' p hK)
          (Shapes.Conforms.bind rest j ren path K K' p hK)
end

/-! ## A stop of the functions, anywhere -/

mutual
  /-- A stop that the functions may make conforms to every shape, whatever follows. -/
  theorem Shape.Conforms.halts {fnStop : Stop → Prop} {A : Type} :
      ∀ (s : Shape V) (j : Role) (ren : Role → Role) (path : List Frame)
        (K : Program M A → Prop) (p : Program M A),
        Program.Stopped M fnStop p → Shape.Conforms M fnStop s j ren path K p
    | .nil, _, _, _, _, _, h => by rw [Shape.Conforms]; exact .inl h
    | .event key (.flow kind giver getters) τ rest, j, ren, path, K, p, h => by
        rw [Shape.Conforms]
        split
        · exact .inl h
        · split
          · exact .inl h
          · exact Shape.Conforms.halts rest j ren path K p h
    | .event key (.given kind owner hearers) τ rest, j, ren, path, K, p, h => by
        rw [Shape.Conforms]
        split
        · exact .inl h
        · split
          · exact .inl h
          · exact Shape.Conforms.halts rest j ren path K p h
    | .choice key ps arms rest, j, ren, path, K, p, h => by
        rw [Shape.Conforms]
        split
        · exact Shapes.Conforms.halts arms j ren path _ p h
        · exact Shape.Conforms.halts rest j ren path K p h
    | .loop key ps body rest, j, ren, path, K, p, h => by
        rw [Shape.Conforms]
        split
        · exact ⟨0, Shape.Conforms.halts rest j ren path K p h⟩
        · exact Shape.Conforms.halts rest j ren path K p h
    | .apply key callee roles inner rest, j, ren, path, K, p, h => by
        rw [Shape.Conforms]
        exact Shape.Conforms.halts inner _ _ _ _ p h
    | .block key number body rest, j, ren, path, K, p, h => by
        rw [Shape.Conforms]
        exact Shape.Conforms.halts body _ _ _ _ p h
    | .guard key who why rest, j, ren, path, K, p, h => by
        rw [Shape.Conforms]
        split
        · exact .inr (Shape.Conforms.halts rest j ren path K p h)
        · exact Shape.Conforms.halts rest j ren path K p h
    | .attempt key w body rest, j, ren, path, K, p, h => by
        rw [Shape.Conforms]
        split
        · exact .inl h
        · exact Shape.Conforms.halts body _ _ _ _ p h
  theorem Shapes.Conforms.halts {fnStop : Stop → Prop} {A : Type} :
      ∀ (ss : Shapes V) (j : Role) (ren : Role → Role) (path : List Frame)
        (K : Program M A → Prop) (p : Program M A),
        Program.Stopped M fnStop p → Shapes.Conforms M fnStop ss j ren path K p
    | .nil, _, _, _, _, _, h => by rw [Shapes.Conforms]; exact h
    | .cons arm rest, j, ren, path, K, p, h => by
        rw [Shapes.Conforms]; exact .inl (Shape.Conforms.halts arm j ren path K p h)
end

/-! ## A callee's process as the caller's role performs it -/

theorem Program.Stopped.mapR_bind {fnStop : Stop → Prop} {A B : Type} (ρ : Role → Role) {p : Program M A}
    (g : A → Program M B) (h : Program.Stopped M fnStop p) : Program.Stopped M fnStop ((mapR M ρ p).bind g) := by
  obtain ⟨why, rfl, ok⟩ := h
  exact ⟨why, rfl, ok⟩

theorem Shape.Iterations.mapR_bind {A B : Type} (ρ : Role → Role) {g : A → Program M B}
    {bodyA : List Frame → (Program M A → Prop) → Program M A → Prop}
    {bodyB : List Frame → (Program M B → Prop) → Program M B → Prop} (key : Key) (path : List Frame)
    (hbody : ∀ path' (K : Program M A → Prop) (K' : Program M B → Prop) p,
      (∀ q, K q → K' ((mapR M ρ q).bind g)) → bodyA path' K p → bodyB path' K' ((mapR M ρ p).bind g)) :
    ∀ (n i : Nat) (K : Program M A → Prop) (K' : Program M B → Prop) p,
      (∀ q, K q → K' ((mapR M ρ q).bind g)) → Shape.Iterations M bodyA key path n i K p →
        Shape.Iterations M bodyB key path n i K' ((mapR M ρ p).bind g)
  | 0, _, _, _, _, hK, h => hK _ h
  | n + 1, i, K, K', p, hK, h =>
      hbody _ _ _ p (fun q hq => Shape.Iterations.mapR_bind ρ key path hbody n (i + 1) K K' q hK hq) h

mutual
  /-- **A callee's process, with its peers renamed, conforms with the renaming composed.** -/
  theorem Shape.Conforms.mapR_bind {fnStop : Stop → Prop} {A B : Type} (ρ : Role → Role)
      {g : A → Program M B} :
      ∀ (s : Shape V) (j : Role) (ren : Role → Role) (path : List Frame)
        (K : Program M A → Prop) (K' : Program M B → Prop) (p : Program M A),
        (∀ q, K q → K' ((mapR M ρ q).bind g)) → Shape.Conforms M fnStop s j ren path K p →
          Shape.Conforms M fnStop s j (fun x => ρ (ren x)) path K' ((mapR M ρ p).bind g)
    | .nil, _, _, _, K, K', p, hK, h => by
        rw [Shape.Conforms] at h ⊢
        exact h.imp (Program.Stopped.mapR_bind ρ g) (hK p)
    | .event key (.flow kind giver getters) τ rest, j, ren, path, K, K', p, hK, h => by
        rw [Shape.Conforms] at h ⊢
        split
        · next hg =>
            rw [ite_eq_left hg] at h
            rcases h with h | ⟨x, k, rfl, hk⟩
            · exact .inl (Program.Stopped.mapR_bind ρ g h)
            · refine .inr ⟨x, fun u => (mapR M ρ (k u)).bind g, ?_,
                fun u => Shape.Conforms.mapR_bind ρ rest j ren path K K' (k u) hK (hk u)⟩
              simp only [mapR, Process.bind]
              congr 2
              exact List.map_map
        · next hg =>
            rw [ite_eq_right hg] at h
            split
            · next hm =>
                rw [ite_eq_left hm] at h
                rcases h with h | ⟨k, rfl, hk⟩
                · exact .inl (Program.Stopped.mapR_bind ρ g h)
                · exact .inr ⟨fun u => (mapR M ρ (k u)).bind g, rfl,
                    fun u => Shape.Conforms.mapR_bind ρ rest j ren path K K' (k u) hK (hk u)⟩
            · next hm =>
                rw [ite_eq_right hm] at h
                exact Shape.Conforms.mapR_bind ρ rest j ren path K K' p hK h
    | .event key (.given kind owner hearers) τ rest, j, ren, path, K, K', p, hK, h => by
        rw [Shape.Conforms] at h ⊢
        split
        · next ho =>
            rw [ite_eq_left ho] at h
            rcases h with h | ⟨ins, payload, k, rfl, hk⟩
            · exact .inl (Program.Stopped.mapR_bind ρ g h)
            · refine .inr ⟨ins, payload, fun u => (mapR M ρ (k u)).bind g, ?_,
                fun u => Shape.Conforms.mapR_bind ρ rest j ren path K K' (k u) hK (hk u)⟩
              simp only [mapR, Process.bind]
              congr 2
              exact List.map_map
        · next ho =>
            rw [ite_eq_right ho] at h
            split
            · next hh =>
                rw [ite_eq_left hh] at h
                rcases h with h | ⟨k, rfl, hk⟩
                · exact .inl (Program.Stopped.mapR_bind ρ g h)
                · exact .inr ⟨fun u => (mapR M ρ (k u)).bind g, rfl,
                    fun u => Shape.Conforms.mapR_bind ρ rest j ren path K K' (k u) hK (hk u)⟩
            · next hh =>
                rw [ite_eq_right hh] at h
                exact Shape.Conforms.mapR_bind ρ rest j ren path K K' p hK h
    | .choice key ps arms rest, j, ren, path, K, K', p, hK, h => by
        rw [Shape.Conforms] at h ⊢
        split
        · next hp =>
            rw [ite_eq_left hp] at h
            exact Shapes.Conforms.mapR_bind ρ arms j ren path _ _ p
              (fun q hq => Shape.Conforms.mapR_bind ρ rest j ren path K K' q hK hq) h
        · next hp =>
            rw [ite_eq_right hp] at h
            exact Shape.Conforms.mapR_bind ρ rest j ren path K K' p hK h
    | .loop key ps body rest, j, ren, path, K, K', p, hK, h => by
        rw [Shape.Conforms] at h ⊢
        split
        · next hp =>
            rw [ite_eq_left hp] at h
            obtain ⟨n, hn⟩ := h
            exact ⟨n, Shape.Iterations.mapR_bind ρ key path
              (fun path' K₁ K₁' q hK₁ hq => Shape.Conforms.mapR_bind ρ body j ren path' K₁ K₁' q hK₁ hq)
              n 0 _ _ p (fun q hq => Shape.Conforms.mapR_bind ρ rest j ren path K K' q hK hq) hn⟩
        · next hp =>
            rw [ite_eq_right hp] at h
            exact Shape.Conforms.mapR_bind ρ rest j ren path K K' p hK h
    | .apply key callee roles inner rest, j, ren, path, K, K', p, hK, h => by
        rw [Shape.Conforms] at h ⊢
        exact Shape.Conforms.mapR_bind ρ inner _ _ _ _ _ p
          (fun q hq => Shape.Conforms.mapR_bind ρ rest j ren path K K' q hK hq) h
    | .block key number body rest, j, ren, path, K, K', p, hK, h => by
        rw [Shape.Conforms] at h ⊢
        exact Shape.Conforms.mapR_bind ρ body _ _ _ _ _ p
          (fun q hq => Shape.Conforms.mapR_bind ρ rest j ren path K K' q hK hq) h
    | .guard key who why rest, j, ren, path, K, K', p, hK, h => by
        rw [Shape.Conforms] at h ⊢
        split
        · next hw =>
            rw [ite_eq_left hw] at h
            rcases h with rfl | h
            · exact .inl rfl
            · exact .inr (Shape.Conforms.mapR_bind ρ rest j ren path K K' p hK h)
        · next hw =>
            rw [ite_eq_right hw] at h
            exact Shape.Conforms.mapR_bind ρ rest j ren path K K' p hK h
    | .attempt key w body rest, j, ren, path, K, K', p, hK, h => by
        rw [Shape.Conforms] at h ⊢
        split
        · next hw =>
            rw [ite_eq_left hw] at h
            rcases h with h | ⟨k, rfl, hk⟩
            · exact .inl (Program.Stopped.mapR_bind ρ g h)
            · refine .inr ⟨fun n => (mapR M ρ (k n)).bind g, rfl, fun n => ?_⟩
              refine Shape.Conforms.mapR_bind ρ body j ren path _ _ (k n) (fun q hq => ?_) (hk n)
              obtain ⟨k', rfl, hk'⟩ := hq
              exact ⟨fun u => (mapR M ρ (k' u)).bind g, rfl,
                fun u => Shape.Conforms.mapR_bind ρ rest j ren path K K' (k' u) hK (hk' u)⟩
        · next hw =>
            rw [ite_eq_right hw] at h
            exact Shape.Conforms.mapR_bind ρ body j ren path _ _ p
              (fun q hq => Shape.Conforms.mapR_bind ρ rest j ren path K K' q hK hq) h
  theorem Shapes.Conforms.mapR_bind {fnStop : Stop → Prop} {A B : Type} (ρ : Role → Role)
      {g : A → Program M B} :
      ∀ (ss : Shapes V) (j : Role) (ren : Role → Role) (path : List Frame)
        (K : Program M A → Prop) (K' : Program M B → Prop) (p : Program M A),
        (∀ q, K q → K' ((mapR M ρ q).bind g)) → Shapes.Conforms M fnStop ss j ren path K p →
          Shapes.Conforms M fnStop ss j (fun x => ρ (ren x)) path K' ((mapR M ρ p).bind g)
    | .nil, _, _, _, _, _, p, _, h => by
        rw [Shapes.Conforms] at h ⊢
        exact Program.Stopped.mapR_bind ρ g h
    | .cons arm rest, j, ren, path, K, K', p, hK, h => by
        rw [Shapes.Conforms] at h ⊢
        exact h.imp (Shape.Conforms.mapR_bind ρ arm j ren path K K' p hK)
          (Shapes.Conforms.mapR_bind ρ rest j ren path K K' p hK)
end

end

end Zkc.Core
