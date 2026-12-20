module

public import Demonstrandum.Theory.Provider.TreeBound
public import Demonstrandum.Theory.Provider.Extracting
public import Demonstrandum.Theory.Provider.Ideal
public import DemonstrandumTests.Theory.Provider

/-!
The provider of a binary hash tree at depth two: trees of four bits under a hash of a bit and of
two digests of sixteen values, openings heard as themselves.

An honest commitment and opening pass the check, and the compiled point shape accepts them.
What the check and the table refuse: a path with a wrong sibling fails the check; the table
does not answer a position that was not opened, and the decision's query there is a refusal; a
query recorded over the bound of its label is not opened. What breaks the provider: a table
that answers a verified position with another leaf than the one extracted from the log of the
commitment, and not the honest table; under a hash that hashes two leaves alike, such an
opening passes the check, which is what the loss of the provider's theorem charges.

The deployed routes of the point shape and of the folding shape at the tree provider, with the
transfer of a provider all of whose labels extract and the provider's theorem as terms; the
values heard by the two compiled shapes, from the general bound; and the folding shape's route
from evidence at an ideal game whose payloads are lists of bits. Two tree providers over one
hash as one provider, with its law.
-/

namespace DemonstrandumTests.Theory.Provider.Tree

open Demonstrandum OracleSpec OracleComp
open DemonstrandumTests.Theory.Provider

@[expose] public section

/-! ## The provider -/

/-- An opening of a tree of bits. -/
abbrev Opening : Type := TreeOpening Bool Digest

/-- The hash of the trees of the tests. -/
abbrev TreeSpec : OracleSpec.{0, 0} (Bool ⊕ Digest × Digest) := TreeHash Bool Digest

/-- Labels of depth two whose positions are the four positions of their vectors and whose
replies are the leaves. -/
def layout (Label : Type) : TreeLayout Label (fun _ => Fin 4) (fun _ => Bool) Bool :=
  TreeLayout.whole Bool fun _ => 2

/-- The tree provider of the tests: trees of four bits, openings heard as themselves. -/
abbrev treeProvider (Label : Type) [DecidableEq Label] {CoinType : Type}
    {Coin : CoinType → Type} :
    Provider TreeSpec Opening Label CoinType Coin (fun _ => Fin 4) (fun _ => Bool)
      (fun _ => Digest) (fun _ => Fin 4 → Bool) :=
  Provider.tree (OpeningFormat.self Bool Digest) (layout Label)

/-- The tree provider keeps the law of the prover's side. -/
theorem treeProvider_opens (Label : Type) [DecidableEq Label] {CoinType : Type}
    [DecidableEq CoinType] {Coin : CoinType → Type} :
    (treeProvider Label (CoinType := CoinType) (Coin := Coin)).Opens :=
  Provider.tree_opens _ _

/-- A hash with no collision on the trees of the tests: a bit to one or two, two digests to a
mix of them. -/
def mixing : QueryImpl TreeSpec Id := ⟨fun
  | .inl leaf => (if leaf then 1 else 2 : Digest)
  | .inr (left, right) => (3 * left + 5 * right + 7 : Digest)⟩

/-- The tree of the sample under `mixing`. -/
def sampleTree : DigestTree Digest 2 := (simulateQ mixing (buildTree 2 sample)).run

/-- The root of the sample under `mixing`. -/
def sampleRoot : Digest := sampleTree.digest

example : sampleRoot = 14 := by decide

/-- The honest opening of the position one of the sample. -/
def openOne : Opening := ⟨1, sample 1, sampleTree.siblings 1⟩

example : openOne = ⟨1, false, [15, 1]⟩ := by decide

-- The honest prover opens the position of the query that it recorded.
example : (treeProvider Unit (Coin := Positions)).respond [⟨(), sampleRoot, sample, sampleTree⟩]
    (fun _ => 1) [⟨(), 0, 1⟩] = Speaking.sayAll [openOne] :=
  congrArg Speaking.sayAll (by decide)

-- The compiled hearing: the commitment, the coin, and the opening phase of one opening.
example : (((treeProvider Unit).compile (fun _ => 1) (point Opening)).hearing false).advance
    [.heard (.oracle () sampleRoot), .coin () 1, .heard (.plain openOne)] =
      some (.done ((((0, 1), [⟨(), sampleRoot⟩]), [[openOne]]))) := by
  simp [Provider.compile, NamedInteraction.over, Hearing.positioned, Hearing.bind, Hearing.advance,
    Heard.named, Heard.handles, Hearing.reading, plainOnly, Hearing.map, hearList_succ,
    hearList_zero, point, hearEach]

-- The opening recomputes the root, and its leaf at the coin is the claim: accepted.
example : (((treeProvider Unit).compile (fun _ => 1) (point Opening)).answered mixing).accepts
    false ((((0, 1), [⟨(), sampleRoot⟩]), [[openOne]])) () := rfl

-- The leaf at the coin is not the claim: rejected.
example : ¬ (((treeProvider Unit).compile (fun _ => 1) (point Opening)).answered mixing).accepts
    true ((((0, 1), [⟨(), sampleRoot⟩]), [[openOne]])) () := by
  show ¬ (none : Option Unit) = some ()
  decide

/-! ## What the check and the table refuse -/

/-- The opening of the position one with its first sibling wrong. -/
def wrongSibling : Opening := ⟨1, false, [15, 2]⟩

-- A path with a wrong sibling fails the check.
example : (simulateQ mixing ((treeProvider Unit (Coin := Positions)).check
    [⟨(), sampleRoot⟩] [[wrongSibling]]).run).run.isNone = true := by decide

example : ¬ (((treeProvider Unit).compile (fun _ => 1) (point Opening)).answered mixing).accepts
    false ((((0, 1), [⟨(), sampleRoot⟩]), [[wrongSibling]])) () := by
  show ¬ (none : Option Unit) = some ()
  decide

-- The table answers the position opened and refuses the others.
example : ((simulateQ mixing ((treeProvider Unit (Coin := Positions)).check [⟨(), sampleRoot⟩]
    [[openOne]]).run).run.map fun table =>
      (table () 0 1, table () 0 2)) = some (some false, none) := by decide

-- The decision's query at a position that was not opened is a refusal.
example : ¬ (((treeProvider Unit).compile (fun _ => 1) (point Opening)).answered mixing).accepts
    true ((((0, 2), [⟨(), sampleRoot⟩]), [[openOne]])) () := by
  show ¬ (none : Option Unit) = some ()
  decide

-- Over the bound: two queries recorded at the bound of one. The honest prover opens the first
-- only, and the table does not answer the second.
example : Ends ((treeProvider Unit (Coin := Positions)).opening [⟨(), sampleRoot⟩] (fun _ => 1))
    (fun opened (_ : Unit) => opened = [[openOne]])
    (Speaking.said (answering mixing) (fun _ _ => some 0)
      ((treeProvider Unit).respond [⟨(), sampleRoot, sample, sampleTree⟩] (fun _ => 1)
        [⟨(), 0, 1⟩, ⟨(), 0, 2⟩]) []) := by
  have opens : (treeProvider Unit (Coin := Positions)).respond
      [⟨(), sampleRoot, sample, sampleTree⟩] (fun _ => 1)
      [⟨(), 0, 1⟩, ⟨(), 0, 2⟩] = Speaking.sayAll [openOne] :=
    congrArg Speaking.sayAll (by decide)
  rw [opens, Speaking.said_sayAll_alone]
  exact ⟨(), _, [[openOne]], rfl, rfl, rfl⟩

/-! ## What breaks the provider -/

/-- The log of the commitment of the sample under `mixing`: each leaf, then each node, from the
left half to the root. -/
def sampleLog : QueryLog TreeSpec :=
  [⟨.inl true, 1⟩, ⟨.inl false, 2⟩, ⟨.inr (1, 2), 4⟩, ⟨.inl true, 1⟩, ⟨.inl true, 1⟩,
    ⟨.inr (1, 1), 15⟩, ⟨.inr (4, 15), 14⟩]

-- The log extracts the sample at its root.
example : extractLeaves sampleLog 2 sampleRoot = sample := by decide

/-- The root of the sample, seen at that log. -/
def sampleSeen : Seen TreeSpec Unit fun _ => Digest := Seen.note [] sampleLog [⟨(), sampleRoot⟩]

/-- The opening of the position one with the other leaf, and the honest siblings. -/
def wrongLeaf : Opening := ⟨1, true, [15, 1]⟩

-- A table that answers a verified position at the name of the root with another leaf than the
-- one extracted breaks the provider.
example : (treeProvider Unit (Coin := Positions)).Broken [⟨(), sampleRoot⟩] sampleSeen
    [(treeChecking (OpeningFormat.self Bool Digest) (layout Unit)).table [⟨(), sampleRoot⟩]
      [[wrongLeaf]]] :=
  Or.inl ⟨_, List.mem_singleton_self _, 0, _, rfl, _, rfl, 1, true, by decide, by decide⟩

-- The honest table does not.
example : ¬ (treeProvider Unit (Coin := Positions)).Broken [⟨(), sampleRoot⟩] sampleSeen
    [(treeChecking (OpeningFormat.self Bool Digest) (layout Unit)).table [⟨(), sampleRoot⟩]
      [[openOne]]] := by
  rintro (⟨answers, member, name, entry, inside, extract, holding, position, reply, answered,
    wrong⟩ | ⟨_, entry, _, binds, _⟩)
  · simp only [List.mem_singleton] at member
    subst member
    rcases name with _ | _
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at inside
      subst inside
      cases holding
      revert position reply
      decide
    · simp at inside
  · cases binds

-- Under `mixing` the other leaf fails the check, so no accepted table has it.
example : (simulateQ mixing ((treeProvider Unit (Coin := Positions)).check
    [⟨(), sampleRoot⟩] [[wrongLeaf]]).run).run.isNone = true := by decide

/-- A hash that hashes every leaf alike. -/
def flat : QueryImpl TreeSpec Id := ⟨fun
  | .inl _ => (1 : Digest)
  | .inr (left, right) => (3 * left + 5 * right + 7 : Digest)⟩

-- Under it, the opening of the position one with either leaf passes the check against the root
-- of the sample: a collision of leaves is what the loss of the provider's theorem charges.
example : ((simulateQ flat ((treeProvider Unit (Coin := Positions)).check
    [⟨(), (simulateQ flat (buildTree 2 sample)).run.digest⟩]
    [[⟨1, true, (simulateQ flat (buildTree 2 sample)).run.siblings 1⟩,
      ⟨1, false, (simulateQ flat (buildTree 2 sample)).run.siblings 1⟩]]).run).run.isSome) =
    true := by decide

/-- The log of the commitment of the sample under `flat`: every leaf has the one digest, and the
root collides with the nodes under it. -/
def flatLog : QueryLog TreeSpec :=
  [⟨.inl true, 1⟩, ⟨.inl false, 1⟩, ⟨.inr (1, 1), 15⟩, ⟨.inl true, 1⟩, ⟨.inl true, 1⟩,
    ⟨.inr (1, 1), 15⟩, ⟨.inr (15, 15), 15⟩]

example : (simulateQ flat (buildTree 2 sample)).run.digest = 15 := by decide

-- The walk from the root takes the first node hashed to it, whose children no node was hashed
-- to: the log extracts the fixed leaf everywhere.
example : extractLeaves flatLog 2 15 = fun _ => false := by decide

-- So under a collision the honest opening of the position zero, which the check verifies,
-- breaks the provider: the loss of the theorem is not to be removed.
example : (treeProvider Unit (Coin := Positions)).Broken [⟨(), 15⟩]
    (Seen.note [] flatLog [⟨(), 15⟩])
    [(treeChecking (OpeningFormat.self Bool Digest) (layout Unit)).table [⟨(), 15⟩]
      [[⟨0, true, (simulateQ flat (buildTree 2 sample)).run.siblings 0⟩]]] :=
  Or.inl ⟨_, List.mem_singleton_self _, 0, _, rfl, _, rfl, 0, true, by decide, by decide⟩

-- The check verifies that opening.
example : ((simulateQ flat ((treeProvider Unit (Coin := Positions)).check [⟨(), 15⟩]
    [[⟨0, true, (simulateQ flat (buildTree 2 sample)).run.siblings 0⟩]]).run).run.isSome) =
    true := by decide

/-! ## The deployed route at the point shape -/

/-- The context of the tree provider's game at the point shape: the claim and the values heard
before the opening. -/
abbrev PointContext : Type := Bool × List (Heard Opening Unit fun _ => Digest)

/-- No path of the point shape compiled at the tree provider hears more than two values: the
commitment and the opening. -/
theorem pointHeardTwo (claim : Bool) :
    (((treeProvider Unit).compile (fun _ => 1) (point Opening)).hearing claim).heardAtMost 2 :=
  Provider.tree_compile_heardAtMost _ _ _ (point Opening) 1 1
    (fun _ message => by
      rcases message with _ | _ <;> first | trivial | exact fun _ => trivial) (fun _ => le_rfl)
    claim

/-- The transfer at the tree provider and the point shape. -/
noncomputable def pointTransfer {Bytes : Type} [DecidableEq Bytes]
    (line : Line Bool (Heard Opening Unit fun _ => Digest) Bytes)
    (drawing : Drawing Unit Positions) (valid : Bool → Prop) :
    Route ((treeProvider Unit).nonInteractive (fun _ => 1) (point Opening) line drawing
        TreeSpec.randomOracle ∅ (treeClasses Bool Digest) valid)
      [(treeProvider Unit).ideal (point Opening) drawing valid,
        (treeProvider Unit).game PointContext (fun _ => 1) 2 1 drawing TreeSpec.randomOracle ∅
          (treeClasses Bool Digest)] :=
  (treeProvider Unit).extractingTransfer
    (fun label root log => extractLeaves log ((layout Unit).depth label) root) (fun _ => rfl)
    (point Opening) (fun _ => 1) 2 pointHeardTwo (fun _ => Provider.tree_hearsFirst _ _ _ _) line
    drawing
    TreeSpec.randomOracle ∅ (treeClasses Bool Digest) valid

/-- The tree provider's theorem at the point shape: one query of the label, depth two. -/
noncomputable def pointTheorem (drawing : Drawing Unit Positions) :
    ProviderTheorem (treeProvider Unit) PointContext (fun _ => 1) 2 1 drawing
      TreeSpec.randomOracle ∅ (treeClasses Bool Digest) :=
  Provider.treeTheorem (OpeningFormat.self Bool Digest) (layout Unit) PointContext (fun _ => 1) 2
    drawing 1 2 (fun _ => le_rfl) (fun _ _ => le_rfl)

-- The loss is a function of the budget: with no query of the hash, no declaration and no
-- commitment it is nothing; with one commitment opened once at depth two, the check's three
-- queries are each charged ten digests, three for each query logged and the one root, over
-- sixteen.
example : treeLoss Digest 0 1 2 (fun _ => 0) = 0 := by simp [treeLoss, Hashed.loss]
example : treeLoss Digest 1 1 2 (fun _ => 0) = 30 / 16 := by simp [treeLoss, Hashed.loss]

/-- **The deployed route at the tree provider and the point shape.** From the author's evidence,
with the transfer and the provider's theorem as terms: the targets of the evidence and no
problem of the provider. -/
noncomputable def pointDeployed {Bytes : Type} [DecidableEq Bytes]
    (line : Line Bool (Heard Opening Unit fun _ => Digest) Bytes)
    (drawing : Drawing Unit Positions) (valid : Bool → Prop) {targets : List Game}
    (evidence : Route ((treeProvider Unit).ideal (point Opening) drawing valid) targets) :
    Route ((treeProvider Unit).nonInteractive (fun _ => 1) (point Opening) line drawing
      TreeSpec.randomOracle ∅ (treeClasses Bool Digest) valid) (targets ++ []) :=
  (treeProvider Unit).deployed (fun _ => 1) (point Opening) line drawing TreeSpec.randomOracle ∅
    (treeClasses Bool Digest) valid PointContext 2 1 (pointTransfer line drawing valid) evidence
    (pointTheorem drawing)

/-! ## The deployed route at the folding shape -/

instance foldCoinSampleable : ∀ type, SampleableType (FoldCoin type)
  | false => inferInstanceAs (SampleableType Bool)
  | true => inferInstanceAs (SampleableType (Fin 2))

/-- The context of the tree provider's game at the folding shape. -/
abbrev FoldContext : Type := Unit × List (Heard Opening (Fin 2) fun _ => Digest)

/-- The folding shape hears at most two values: its two commitments. -/
theorem foldingHeardTwo (claim : Unit) : ((folding Opening).hearing claim).heardAtMost 2 := by
  rintro (_ | ⟨label, _⟩)
  · trivial
  · dsimp only
    split
    · rintro _ (_ | ⟨other, _⟩)
      · trivial
      · dsimp only
        split <;> first | trivial | exact fun _ => trivial
    · trivial

/-- No path of the folding shape compiled at the tree provider, at two queries of each label,
hears more than six values: the two commitments and two openings of each. -/
theorem foldingHeardSix (claim : Unit) :
    (((treeProvider (Fin 2)).compile (fun _ => 2) (folding Opening)).hearing claim).heardAtMost
      6 :=
  Provider.tree_compile_heardAtMost _ _ _ (folding Opening) 2 2 foldingHeardTwo
    (fun _ => le_rfl) claim

/-- **The deployed route at the tree provider and the folding shape.** The transfer and the
provider's theorem, at two queries of each label and depth two, are terms. -/
noncomputable def foldingDeployed {Bytes : Type} [DecidableEq Bytes]
    (line : Line Unit (Heard Opening (Fin 2) fun _ => Digest) Bytes)
    (drawing : Drawing Bool FoldCoin) (valid : Unit → Prop) {targets : List Game}
    (evidence : Route ((treeProvider (Fin 2)).ideal (folding Opening) drawing valid) targets) :
    Route ((treeProvider (Fin 2)).nonInteractive (fun _ => 2) (folding Opening) line drawing
      TreeSpec.randomOracle ∅ (treeClasses Bool Digest) valid) (targets ++ []) :=
  (treeProvider (Fin 2)).deployed (fun _ => 2) (folding Opening) line drawing TreeSpec.randomOracle
    ∅ (treeClasses Bool Digest) valid FoldContext 6 1
    ((treeProvider (Fin 2)).extractingTransfer
      (fun label root log => extractLeaves log ((layout (Fin 2)).depth label) root) (fun _ => rfl)
      (folding Opening) (fun _ => 2) 6 foldingHeardSix
      (fun _ => Provider.tree_hearsFirst _ _ _ _) line
      drawing TreeSpec.randomOracle ∅ (treeClasses Bool Digest) valid)
    evidence
    (Provider.treeTheorem (OpeningFormat.self Bool Digest) (layout (Fin 2)) FoldContext
      (fun _ => 2) 6 drawing 2 2 (fun _ => le_rfl) (fun _ _ => le_rfl))

/-- A list of bits read at a position: the bit there, and false beyond the list. -/
def readList (_ : Fin 2) (bits : List Bool) (position : Fin 4) : Bool := bits.getD position false

/-- A vector of the tree read as the list of its bits is read as the tree provider reads it. -/
theorem readList_ofFn (label : Fin 2) (vector : Fin 4 → Bool) (position : Fin 4) :
    readList label (List.ofFn vector) position = (treeProvider (Fin 2) (Coin := FoldCoin)).read
      label vector position := by
  simp only [readList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, position.isLt]
  rfl

/-- **The deployed route at the folding shape from evidence at an ideal game of lists.** The
ideal game of the shape whose payloads are lists of bits, read at a position, and salted with
the tree provider's whole salted payload, carries evidence to the provider's ideal game: the
vector of a tree is the list of its bits. A list of another length is the payload of no
vector, so the map is not onto. -/
noncomputable def foldingDeployedFromLists {Bytes : Type} [DecidableEq Bytes]
    (line : Line Unit (Heard Opening (Fin 2) fun _ => Digest) Bytes)
    (drawing : Drawing Bool FoldCoin) (valid : Unit → Prop) {targets : List Game}
    (evidence : Route ((folding Opening).idealGame
      (Salted (fun _ => Digest) fun _ => Fin 4 → Bool) readList drawing valid) targets) :
    Route ((treeProvider (Fin 2)).nonInteractive (fun _ => 2) (folding Opening) line drawing
      TreeSpec.randomOracle ∅ (treeClasses Bool Digest) valid) (targets ++ [] ++ []) :=
  foldingDeployed line drawing valid
    (((treeProvider (Fin 2)).payloadRoute (folding Opening) readList (fun _ => List.ofFn)
      readList_ofFn drawing valid).substitute evidence)

/-! ## Two tree providers over one hash -/

/-- Two tree providers over one hash as one provider, for a protocol with two kinds. -/
abbrev twoTrees : Provider TreeSpec Opening (Unit ⊕ Fin 2) Unit Positions
    (Sum.elim (fun _ => Fin 4) fun _ => Fin 4) (Sum.elim (fun _ => Bool) fun _ => Bool)
    (Sum.elim (fun _ => Digest) fun _ => Digest)
    (Sum.elim (fun _ => Fin 4 → Bool) fun _ => Fin 4 → Bool) :=
  Provider.sum (treeProvider Unit) (treeProvider (Fin 2))

/-- The two tree providers as one keep the law. -/
theorem twoTrees_opens : twoTrees.Opens :=
  Provider.Opens.sum (treeProvider_opens Unit) (treeProvider_opens (Fin 2))

-- The prover of the sum says what the first tree's prover says and then what the second's
-- says.
example : twoTrees.respond [⟨.inl (), sampleRoot, sample, sampleTree⟩,
    ⟨.inr 0, sampleRoot, sample, sampleTree⟩] (fun _ => 1)
    [⟨.inl (), 0, (1 : Fin 4)⟩, ⟨.inr 0, 1, (1 : Fin 4)⟩] =
      (Speaking.sayAll [openOne] >>= fun _ => Speaking.sayAll [openOne]) :=
  congrArg₂ (fun first second => Speaking.sayAll first >>= fun _ => Speaking.sayAll second)
    (by decide) (by decide)

end

end DemonstrandumTests.Theory.Provider.Tree
