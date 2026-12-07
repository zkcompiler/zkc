module

public import Zkc.Core.Scheme.Resolve

@[expose] public section

/-!
The cover of a record, clause by clause and by name.

A record holds that its tables cover the entry's events as one decided proposition
(`Lines.covered`, of `Lines.Data.covers`). `Lines.cover` reads it once into its clauses
(`Lines.Covered`, and `Lines.Derived.Covered` for the transcript's part of a derived scheme),
so that a theorem names the clause that it uses and a clause that is added moves no other.
-/

namespace Zkc.Core

namespace Lines

variable {V : Vocabulary} {L : Lines V}

/-- **One type a site**, of the table of what is absorbed: two entries at one site have one
type. A label names the site alone, so this is what lets an entry of a transcript name its
message's type. -/
def Derived.OneTypeASite (d : L.DerivedPart) : Prop :=
  ∀ e, e ∈ d.absorbed → ∀ e', e' ∈ d.absorbed → e.1.site = e'.1.site → e.2.1 = e'.2.1

/-- **One coin a site**, of the table of the derived coins: two entries at one site have one
type, one law and one reach. A coin's question names its site and its reach, so this is what
makes the reach, and the plan, a function of the site. -/
def Derived.OneCoinASite (d : L.DerivedPart) : Prop :=
  ∀ e, e ∈ d.derived → ∀ e', e' ∈ d.derived → e.1.site = e'.1.site →
    e.2.1 = e'.2.1 ∧ e.2.2.1 = e'.2.2.1 ∧ Draw.reach e.2.2.2 = Draw.reach e'.2.2.2

/-- **What the cover says of the transcript's part of a derived scheme**
(`Lines.Data.coversDerived`). -/
structure Derived.Covered (d : L.DerivedPart) : Prop where
  /-- The unit table has every leaf type of a label, of each input of the statement and of
  each absorbed type. -/
  units : ∀ τ, τ ∈ bytesTy :: statementOf L.entry L.prover L.verifier ++ d.absorbed.map (·.2.1) →
    ∀ leaf, leaf ∈ τ.leafTypes → (d.units.find leaf).isSome = true
  /-- The suite has a `squeeze` at the reach of each derived coin's draw. -/
  squeezes : ∀ coin, coin ∈ d.derived → (d.squeezes.find (Draw.reach coin.2.2.2)).isSome = true
  /-- The definition that derives a sample is there at the reach of each sample that reads a
  unit. -/
  samplers : ∀ coin, coin ∈ d.sampled →
    Draw.reach coin.2.2.2 = 0 ∨ (d.samplers.find (Draw.reach coin.2.2.2)).isSome = true
  /-- The label of a message at each absorbed slot is shorter than `2^64` bytes. -/
  messageLabels : ∀ entry, entry ∈ d.absorbed →
    (msgLabel entry.1.site).length < Format.naturalBound
  /-- The label of a draw at each slot with a plan is shorter than `2^64` bytes. -/
  drawLabels : ∀ entry, entry ∈ d.derived → (drawLabel entry.1.site).length < Format.naturalBound
  /-- The label of each input of the statement is shorter than `2^64` bytes. -/
  statementLabels : ∀ i, i < (statementOf L.entry L.prover L.verifier).length →
    (stmtLabel i).length < Format.naturalBound
  /-- Two absorbed messages at one site have one type. -/
  oneType : d.OneTypeASite
  /-- Two derived coins at one site have one type, one law and one reach. -/
  oneCoin : d.OneCoinASite

/-- **What the cover says** (`Lines.Data.covers`), clause by clause. -/
structure Covered (L : Lines V) : Prop where
  /-- Each event that a line reads has its entries (`Lines.Data.coversEvent`). -/
  events : ∀ e, e ∈ L.toData.events → L.toData.coversEvent e = true
  /-- Every leaf type of a type that the proof holds has a leaf in the table. -/
  leaves : ∀ held, held ∈ L.written →
    ∀ leaf, leaf ∈ held.2.leafTypes → (L.leaves.find leaf).isSome = true
  /-- The transcript's part of a derived scheme is covered. -/
  derived : ∀ d : L.DerivedPart, L.derived = some d → d.Covered
  /-- `wire` is the shape's order. -/
  wire : L.wire = wireOf L.entry L.prover L.verifier L.layout
  /-- The proof holds every value that has an equality. -/
  compared : ∀ entry, entry ∈ L.compared → (entry.1, entry.2.1) ∈ L.written

/-- **The cover of a record, by name.** The one place that reads `Lines.covered` by the order
of its clauses. -/
theorem cover (L : Lines V) : L.Covered := by
  have covered := L.covered
  simp only [Lines.Data.covers, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at covered
  obtain ⟨⟨⟨⟨events, leaves⟩, derived⟩, wire⟩, compared⟩ := covered
  refine ⟨events, leaves, fun d some_ => ?_, wire, compared⟩
  rw [show L.toData.derived = some d from some_] at derived
  simp only [Lines.Data.coversDerived, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at derived
  obtain ⟨⟨⟨⟨⟨⟨⟨units, squeezes⟩, samplers⟩, messages⟩, draws⟩, numbers⟩, oneType⟩, oneCoin⟩ :=
    derived
  exact ⟨units, squeezes, samplers, messages, draws, numbers, oneType, oneCoin⟩

/-- The cover of the transcript's part of a derived scheme. -/
theorem derivedCover {d : L.DerivedPart} (some_ : L.derived = some d) : d.Covered :=
  L.cover.derived d some_

end Lines

end Zkc.Core
