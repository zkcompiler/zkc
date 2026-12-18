module

public import Demonstrandum.Theory.Provider.TreePaths
public import Demonstrandum.Theory.Provider.HashedBound

/-!
# The bound of the tree provider's game

The binary hash tree supplies what the soundness of a provider over a hash asks of a commitment
(`treeSound`): a query takes its two children at a node and nothing at a leaf, so the weight is
three; a check asks one query more than the depth; an accepted opening leaves its path in the
log (`checkOpening_logged`); and a path of a log whose answers are apart is a path of the vector
extracted at a part that is closed under children and holds the entries of the root
(`extractLeaves_of_logged`).

So, at one opening, under the hash drawn as it is asked, the player of the tree provider's game
wins with at most the loss in its budget (`Provider.tree_bounded`), and the game is routed to no
problem (`Provider.treeTheorem`): both are the theorems of a provider over a hash
(`Hashed.Checking.bounded`, `Hashed.Checking.providerTheorem`) at the tree.

Nothing is assumed of the order of draws and declarations, of the context, of the format of an
opening or of the layout; a label with no opening is not checked, so its depth costs nothing.

SKELETON: real.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

section Theorem

variable {Leaf Digest Plain Label : Type} {Position Reply : Label → Type}
  [DecidableEq Leaf] [DecidableEq Digest] [Fintype Digest] [SampleableType Digest]
  [DecidableEq Label] [Inhabited Leaf] [DecidableEq Plain]
  {CoinType : Type} {Coin : CoinType → Type} [∀ type, SampleableType (Coin type)]

/-- **What the binary hash tree supplies for soundness.** -/
def treeSound (format : OpeningFormat Plain Leaf Digest)
    (layout : TreeLayout Label Position Reply Leaf) : (treeChecking format layout).Sound where
  children := treeChildren
  weight := 3
  children_le := fun asked => by cases asked <;> simp [treeChildren]
  cost := fun label => layout.depth label + 1
  Logged := fun label root plain log => OpeningLogged format (layout.depth label) root plain log
  logged_mono := fun logged within => logged.mono within
  verify_logged := fun ran => checkOpening_logged ran
  agrees := by
    intro full part label root plain position (leaf : Leaf) apart within closed rooted logged
      claimed
    obtain ⟨opening, read, _, length, path⟩ := logged
    change ((format.read plain).bind fun opening =>
      if opening.position = (layout.index label position).val then some opening.leaf
      else none) = some leaf at claimed
    rw [read, Option.bind_some, Option.ite_none_right_eq_some, Option.some.injEq] at claimed
    obtain ⟨atPosition, rfl⟩ := claimed
    have extracted (depth : Nat) (index : Fin (2 ^ depth)) (same : opening.siblings.length = depth)
        (onPath : PathLogged full opening.leaf opening.siblings index.val root) :
        extractLeaves part depth root index = opening.leaf := by
      subst depth
      exact extractLeaves_of_logged apart part within
        (fun _ _ _ node entry inFull child =>
          closed _ node entry inFull (by simpa [treeChildren] using child))
        index.isLt onPath rooted
    rw [atPosition] at path
    change layout.reply label position opening.leaf = layout.reply label position
      (extractLeaves part (layout.depth label) root (layout.index label position))
    rw [extracted _ _ length path]

/-- **The bound of the tree provider's game.** At one opening, under the hash drawn as it is
asked, with at most `width` queries of each label and depth at most `height` at each label that
is opened at all, the player's advantage is at most the loss in its budget. A label with no
opening is not checked, so its depth costs nothing. It is the bound of a provider over a hash at
what the tree supplies. -/
theorem Provider.tree_bounded (format : OpeningFormat Plain Leaf Digest)
    (layout : TreeLayout Label Position Reply Leaf) (Context : Type) [DecidableEq Context]
    (most : Label → Nat) (messages : Nat) (drawing : Drawing CoinType Coin) (width height : Nat)
    (narrow : ∀ label, most label ≤ width)
    (shallow : ∀ label, 0 < most label → layout.depth label ≤ height) :
    ((Provider.tree format layout (CoinType := CoinType) (Coin := Coin)).game Context most
      messages 1 drawing (TreeHash Leaf Digest).randomOracle ∅ (treeClasses Leaf Digest)).bounded
      (treeLoss Digest messages width height) :=
  (treeChecking format layout).bounded (treeSound format layout) (treeProver format layout)
    treeHashed Context most messages drawing width (height + 1) narrow
    fun label opened => Nat.succ_le_succ (shallow label opened)

/-- **The tree provider's theorem.** At one opening, under the hash drawn as it is asked, a
route from its game to no problem, with the loss in the player's budget. -/
noncomputable def Provider.treeTheorem (format : OpeningFormat Plain Leaf Digest)
    (layout : TreeLayout Label Position Reply Leaf) (Context : Type) [DecidableEq Context]
    (most : Label → Nat) (messages : Nat) (drawing : Drawing CoinType Coin) (width height : Nat)
    (narrow : ∀ label, most label ≤ width)
    (shallow : ∀ label, 0 < most label → layout.depth label ≤ height) :
    ProviderTheorem (Provider.tree format layout (CoinType := CoinType) (Coin := Coin)) Context
      most messages 1 drawing (TreeHash Leaf Digest).randomOracle ∅ (treeClasses Leaf Digest) where
  problems := []
  route := Route.ofBounded
    (Provider.tree_bounded format layout Context most messages drawing width height narrow shallow)

end Theorem

end

end Demonstrandum
