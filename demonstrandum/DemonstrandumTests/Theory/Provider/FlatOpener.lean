module

public import Demonstrandum.Theory.Provider.Opener

/-!
# A second opener: a hash of the whole vector, whose one opening answers every position

The law of the prover's side of a provider over a hash is proved once from the law of an opener
(`Hashed.Checking.provider_opens`). The binary hash tree is one opener
(`Demonstrandum.treeOpener`): it says one opening for each position. This module gives another,
so that the interface is not the tree's shape: the commitment of a vector is the hash of the
whole vector, an opening is the whole vector, and it answers every position. The prover keeps
nothing, and at a commitment it says the vector as many times as the bound, whatever positions
were asked. Its law holds (`flatOpener_opens`), and with it the law of the provider's prover
(`flat_opens`), at two commitments of one label with queries at both names.

Two controls of the opener's law. An opener that says the vector once, whatever the bound, does
not say as many values as the bound (`once_fails`). An opener that says another vector says a
value that does not pass the check (`other_fails`).
-/

namespace DemonstrandumTests.Theory.Provider.FlatOpener

open Demonstrandum Demonstrandum.Hashed OracleSpec OracleComp

@[expose] public section

/-- The layout of labels over whole vectors: the length of the vector of a label, the position
of the vector that a position of the label reads, and the reply of a leaf there. -/
structure FlatLayout (Label : Type) (Position Reply : Label → Type) (Leaf : Type) where
  length : Label → Nat
  index : (label : Label) → Position label → Fin (length label)
  reply : (label : Label) → Position label → Leaf → Reply label

section Flat

variable {Leaf Digest Label : Type} {Position Reply : Label → Type} [DecidableEq Digest]
  (layout : FlatLayout Label Position Reply Leaf)

/-- The check of a whole vector against a root: it has the length of the label, and its hash is
the root. -/
def flatVerify (label : Label) (root : Digest) (whole : List Leaf) :
    OptionT (OracleComp (List Leaf →ₒ Digest)) PUnit.{1} :=
  if whole.length = layout.length label then do
    let computed ← OptionT.lift (liftM ((List Leaf →ₒ Digest).query whole))
    if computed = root then pure ⟨⟩ else failure
  else failure

/-- **The verifier's side of the hash of a whole vector.** An opening is the whole vector, and
it opens every position that it has. -/
abbrev flatChecking [Inhabited Leaf] :
    Checking (List Leaf) Digest (List Leaf) Label Position Reply
      (fun label => Fin (layout.length label) → Leaf) where
  Leaf := Leaf
  index := fun label position => (layout.index label position).val
  reply := layout.reply
  verify := flatVerify layout
  claimed := fun whole position => whole[position]?
  read := fun label leaves position => layout.reply label position (leaves (layout.index label
    position))
  extract := fun _ root log position =>
    ((log.findSome? fun entry => if entry.2 = root then some entry.1 else none).getD
      [])[position.val]?.getD default

/-- **The prover's side of the hash of a whole vector, at one commitment.** It keeps nothing,
commits to the hash of the vector, and says the vector as many times as the bound. -/
abbrev flatOpener :
    Opener (List Leaf) Digest (List Leaf) Label (fun label => Fin (layout.length label) → Leaf)
      where
  Kept := fun _ => Unit
  commit := fun _ leaves =>
    (fun digest => (digest, ())) <$> liftM ((List Leaf →ₒ Digest).query (List.ofFn leaves))
  said := fun _ leaves _ most _ => List.replicate most (List.ofFn leaves)

/-- **The law of the flat opener.** The vector said has the length of the label and its hash is
the commitment; where a position was asked the bound is positive, so the vector is said, and it
has the leaf of the payload at every position. -/
theorem flatOpener_opens [Inhabited Leaf] :
    (flatOpener (Digest := Digest) layout).Opens (flatChecking layout) where
  length := fun _ _ _ _ _ => List.length_replicate
  passes := fun answers label leaves most positions _ plain member => by
    rw [List.eq_of_mem_replicate member]
    simp [flatOpener, flatVerify]
  answers := fun answers label leaves most positions position asked within => by
    have positive : most = (most - 1) + 1 := by
      have some := List.length_pos_of_mem asked
      omega
    have found : (flatChecking (Digest := Digest) layout).leafOpened
        (layout.index label position).val
        (List.replicate most (List.ofFn leaves)) = some (leaves (layout.index label position)) := by
      rw [positive, List.replicate_succ]
      simp [Checking.leafOpened, flatChecking]
    change Option.map _ ((flatChecking (Digest := Digest) layout).leafOpened
      (layout.index label position).val (List.replicate most (List.ofFn leaves))) = _
    rw [found]
    rfl

/-- **The flat provider's prover passes its check**, by the theorem proved once. -/
theorem flat_opens [Inhabited Leaf] [DecidableEq Label] {CoinType : Type} [DecidableEq CoinType]
    {Coin : CoinType → Type} :
    ((flatChecking layout).provider
      ((flatOpener (Digest := Digest) layout).prover (flatChecking layout) (Coin := Coin))).Opens :=
  (flatChecking layout).provider_opens _ (flatOpener_opens layout)

end Flat

/-! ## An instance: two commitments of one label, queried at both names -/

/-- One label of two bits; a position is a position of the vector and a reply is the bit. -/
def pairLayout : FlatLayout Unit (fun _ => Fin 2) (fun _ => Bool) Bool :=
  ⟨fun _ => 2, fun _ position => position, fun _ _ bit => bit⟩

/-- Two different vectors of the one label. -/
def payloads : List ((_ : Unit) × (Fin 2 → Bool)) :=
  [⟨(), ![true, false]⟩, ⟨(), ![false, false]⟩]

/-- Three queries: both positions of the first name, one of the second. -/
def asked : List ((_ : Unit) × Nat × Fin 2) := [⟨(), 0, 1⟩, ⟨(), 1, 0⟩, ⟨(), 0, 0⟩]

/-- A hash that answers a vector with itself. -/
def itself : QueryImpl (List Bool →ₒ List Bool) Id := ⟨fun whole => whole⟩

/-- Each query is at a name that holds a payload of its label. -/
theorem asked_named : ∀ query ∈ asked, ∃ payload,
    payloads[query.2.1]? = some ⟨query.1, payload⟩ := by
  intro query member
  simp only [asked, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

/-- At a hash that answers a vector with itself, at the bound three, the prover of the two
commitments ends the opening phase at what passes the check with a table that answers each of
the three queries as the payload at its name reads, whatever coins are chosen. -/
example (choose : Path (List Bool) Unit (fun _ => Bool) → (type : Unit) → Bool) :=
  flat_opens (Digest := List Bool) (Coin := fun _ : Unit => Bool) pairLayout
    itself payloads (fun _ => 3) asked choose asked_named (by decide)

/-! ## Controls of the opener's law -/

/-- An opener that says the vector once, whatever the bound. -/
abbrev onceOpener :
    Opener (List Bool) (List Bool) (List Bool) Unit (fun _ => Fin 2 → Bool) where
  Kept := fun _ => Unit
  commit := (flatOpener pairLayout).commit
  said := fun _ leaves _ _ _ => [List.ofFn leaves]

/-- It does not say as many values as the bound: at the bound zero it says one. -/
theorem once_fails : ¬onceOpener.Opens (flatChecking pairLayout) := fun opens =>
  absurd (opens.length () ![true, false] () 0 []) (by decide)

/-- An opener that says the vector of two false bits, whatever was committed. -/
abbrev otherOpener :
    Opener (List Bool) (List Bool) (List Bool) Unit (fun _ => Fin 2 → Bool) where
  Kept := fun _ => Unit
  commit := (flatOpener pairLayout).commit
  said := fun _ _ _ most _ => List.replicate most [false, false]

/-- It says a value that does not pass the check: at a hash that answers a vector with itself,
the vector said is not the one committed. -/
theorem other_fails : ¬otherOpener.Opens (flatChecking pairLayout) := fun opens => by
  have passed := opens.passes itself () ![true, false] 1 []
    (fun _ member => absurd member List.not_mem_nil) [false, false] (by simp)
  have different : ¬(Id.run [false, false] = Id.run [true, false]) := by decide
  revert passed
  simp [flatVerify, pairLayout, itself, different]

end

end DemonstrandumTests.Theory.Provider.FlatOpener
