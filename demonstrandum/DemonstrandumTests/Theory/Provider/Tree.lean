module

public import Demonstrandum.Theory.Provider.Tree

/-!
# The binary hash tree at depth two

A tree of four bits under a hash of a bit and of two digests, of sixteen values. Under a hash with
no collision on the trees of the tests (`mixing`), the honest opening of a position passes the check
against the root, and the check refuses an opening with a wrong sibling, with the other leaf, with a
path of another length, at a position past the leaves or at another position. The log of the
commitment extracts the vector at its root.

Under a hash that hashes two leaves alike (`flat`) the opening with the other leaf passes too, and
where the root collides with a node under it the log extracts another vector than the one committed,
though an honest opening passes. This is what the loss of the theorem of the tree
(`Demonstrandum.Opening.Tree.sound`) charges.
-/

namespace DemonstrandumTests.Theory.Provider.Tree

open Demonstrandum OracleSpec OracleComp

@[expose] public section

/-- A digest. -/
abbrev Digest := Fin 16

/-- An opening of a tree of bits. -/
abbrev Opening : Type := TreeOpening Bool Digest

/-- The hash of the trees of the tests. -/
abbrev TreeSpec : OracleSpec.{0, 0} (Bool ⊕ Digest × Digest) := TreeHash Bool Digest

/-- A vector of four bits. -/
def sample : Fin 4 → Bool := ![true, false, true, true]

/-- A hash with no collision on the trees of the tests: a bit to one or two, two digests to a
mix of them. -/
def mixing : QueryImpl TreeSpec Id := ⟨fun
  | .inl leaf => (if leaf then 1 else 2 : Digest)
  | .inr (left, right) => (3 * left + 5 * right + 7 : Digest)⟩

/-- Whether an opening passes the check against a root at depth two, under a hash. -/
def passes (answers : QueryImpl TreeSpec Id) (root : Digest) (opening : Opening) : Bool :=
  (simulateQ answers (checkOpening (OpeningFormat.self Bool Digest) 2 root opening).run).run.isSome

/-! ## The honest opening -/

/-- The tree of the sample under `mixing`. -/
def sampleTree : DigestTree Digest 2 := (simulateQ mixing (buildTree 2 sample)).run

/-- The root of the sample under `mixing`. -/
def sampleRoot : Digest := sampleTree.digest

example : sampleRoot = 14 := by decide

/-- The honest opening of the position one of the sample. -/
def openOne : Opening := ⟨1, sample 1, sampleTree.siblings 1⟩

example : openOne = ⟨1, false, [15, 1]⟩ := by decide
example : passes mixing sampleRoot openOne = true := by decide

/-! ## What the check refuses -/

-- A wrong sibling, at each of the two levels.
example : passes mixing sampleRoot ⟨1, false, [15, 2]⟩ = false := by decide
example : passes mixing sampleRoot ⟨1, false, [14, 1]⟩ = false := by decide
-- The other leaf.
example : passes mixing sampleRoot ⟨1, true, [15, 1]⟩ = false := by decide
-- A path with a sibling too few or too many.
example : passes mixing sampleRoot ⟨1, false, [15]⟩ = false := by decide
example : passes mixing sampleRoot ⟨1, false, [15, 1, 1]⟩ = false := by decide
-- A position past the leaves, and the leaf and the path of the position one at the position zero.
example : passes mixing sampleRoot ⟨5, false, [15, 1]⟩ = false := by decide
example : passes mixing sampleRoot ⟨0, false, [15, 1]⟩ = false := by decide

/-! ## What the log extracts -/

/-- The log of the commitment of the sample under `mixing`: each leaf, then each node, from the
left half to the root. -/
def sampleLog : QueryLog TreeSpec :=
  [⟨.inl true, 1⟩, ⟨.inl false, 2⟩, ⟨.inr (1, 2), 4⟩, ⟨.inl true, 1⟩, ⟨.inl true, 1⟩,
    ⟨.inr (1, 1), 15⟩, ⟨.inr (4, 15), 14⟩]

-- The log extracts the sample at its root, and the fixed leaf everywhere at a digest that it does
-- not hold.
example : extractLeaves sampleLog 2 sampleRoot = sample := by decide
example : extractLeaves sampleLog 2 3 = fun _ => false := by decide

/-! ## Under a hash that collides -/

/-- A hash that hashes every leaf alike. -/
def flat : QueryImpl TreeSpec Id := ⟨fun
  | .inl _ => (1 : Digest)
  | .inr (left, right) => (3 * left + 5 * right + 7 : Digest)⟩

/-- The tree of the sample under `flat`. -/
def flatTree : DigestTree Digest 2 := (simulateQ flat (buildTree 2 sample)).run

example : flatTree.digest = 15 := by decide

-- The opening of the position one passes with either leaf.
example : passes flat flatTree.digest ⟨1, false, flatTree.siblings 1⟩ = true := by decide
example : passes flat flatTree.digest ⟨1, true, flatTree.siblings 1⟩ = true := by decide

/-- The log of the commitment of the sample under `flat`: every leaf has the one digest, and the
root collides with the nodes under it. -/
def flatLog : QueryLog TreeSpec :=
  [⟨.inl true, 1⟩, ⟨.inl false, 1⟩, ⟨.inr (1, 1), 15⟩, ⟨.inl true, 1⟩, ⟨.inl true, 1⟩,
    ⟨.inr (1, 1), 15⟩, ⟨.inr (15, 15), 15⟩]

-- The walk from the root takes the first node hashed to it, whose children no node was hashed to:
-- the log extracts the fixed leaf everywhere. The honest opening of the position zero, whose leaf
-- is another, passes.
example : extractLeaves flatLog 2 flatTree.digest = fun _ => false := by decide
example : passes flat flatTree.digest ⟨0, true, flatTree.siblings 0⟩ = true := by decide

end

end DemonstrandumTests.Theory.Provider.Tree
