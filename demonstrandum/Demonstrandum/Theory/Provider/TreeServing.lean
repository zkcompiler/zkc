module

public import Demonstrandum.Theory.Provider.Tree
public import Demonstrandum.Theory.Provider.Ideal

/-!
# What labels supply to be served by binary hash trees

The provider of a binary hash tree commits to vectors of leaves through a layout
(`TreeLayout`). An interaction reads its own payloads by its own read. What makes the first
serve the second, at some of the interaction's labels, is a serving (`TreeServing`): the labels
served; the layout of the served labels; a payload of the interaction for each vector of leaves,
which the interaction reads as the layout reads the vector (the law of soundness, `reads`); and
a vector of leaves for each payload of the interaction, which the layout reads as the
interaction reads the payload (the law of the honest prover, `answers`).

The first law is what a route needs: the tree provider's ideal game of the interaction at the
served labels is routed, with no loss and no hypothesis, to the interaction's own ideal game at
its own read (`TreeServing.route`, through `Provider.servedRoute`). The second law is what
makes a serving right: a layout whose leaves cannot hold the answers of a label does not serve
that label, since no vector of such leaves is read as every payload there is read. A label
that is not served is not committed to at all, so a label whose payloads are none (a kind
that the vocabulary does not declare) needs nothing.

Nothing here reads a kind. A kind whose payload is a vector of items of its answer's type is
one serving (`Demonstrandum.vectorServing`); a kind of another shape supplies its own four
parts and two laws: a payload of polynomials served by the leaves of their evaluations, for
one, gives the payload of a vector by interpolation and the vector of a payload by evaluation.

SKELETON: real.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

/-- **What labels supply to be served by binary hash trees.** The labels served; the layout of
the served labels over trees of leaves; the payload of a vector of leaves, which the
interaction reads as the layout reads the vector; and the vector of leaves of a payload, which
the layout reads as the interaction reads the payload. -/
structure TreeServing (Label : Type) (Position Reply Payload : Label → Type)
    (read : (label : Label) → Payload label → Position label → Reply label) (Leaf : Type) where
  serves : Label → Bool
  layout : TreeLayout (Served fun label => serves label = true) (fun label => Position label.1)
    (fun label => Reply label.1) Leaf
  payload : (label : Served fun label => serves label = true) →
    (Fin (2 ^ layout.depth label) → Leaf) → Payload label.1
  reads : ∀ label leaves position, read label.1 (payload label leaves) position =
    layout.reply label position (leaves (layout.index label position))
  leaves : (label : Served fun label => serves label = true) → Payload label.1 →
    Fin (2 ^ layout.depth label) → Leaf
  answers : ∀ label held position,
    layout.reply label position (leaves label held (layout.index label position)) =
      read label.1 held position

variable {Label : Type} {Position Reply Payload : Label → Type}
  {read : (label : Label) → Payload label → Position label → Reply label} {Leaf : Type}

/-- The labels that a serving serves. -/
abbrev TreeServing.Labels (serving : TreeServing Label Position Reply Payload read Leaf) : Type :=
  Served fun label => serving.serves label = true

/-- The salt of a label at the interaction's ideal game that the tree provider of a serving is
routed to: the root and the vector of leaves where the label is served. -/
abbrev TreeServing.Salt (serving : TreeServing Label Position Reply Payload read Leaf)
    (Digest : Type) : Label → Type :=
  ServedSalt (fun label => serving.serves label = true) (fun _ => Digest)
    fun label => Fin (2 ^ serving.layout.depth label) → Leaf

/-- The honest prover's vector of a payload is read by the tree provider as the interaction
reads the payload. -/
theorem TreeServing.tree_read_leaves [DecidableEq Label] [Inhabited Leaf]
    {Digest Plain CoinType : Type} [DecidableEq Digest] {Coin : CoinType → Type}
    (serving : TreeServing Label Position Reply Payload read Leaf)
    (format : OpeningFormat Plain Leaf Digest) (label : serving.Labels) (held : Payload label.1)
    (position : Position label.1) :
    (Provider.tree (CoinType := CoinType) (Coin := Coin) format serving.layout).read label
        (serving.leaves label held) position = read label.1 held position :=
  serving.answers label held position

/-- **The route from the tree provider to the interaction's own ideal game.** The tree
provider's ideal game of the interaction at the served labels is routed, with no loss, to the
interaction's ideal game at its own read, salted with the root and the vector of each served
label. -/
noncomputable def TreeServing.route [DecidableEq Label] [Inhabited Leaf] [DecidableEq Leaf]
    {Digest Plain CoinType : Type} [DecidableEq Digest] [DecidableEq Plain] [DecidableEq CoinType]
    {Coin : CoinType → Type} [∀ type, SampleableType (Coin type)] {Claim View Output : Type}
    [DecidableEq Claim] [∀ label, DecidableEq (Payload label)]
    (serving : TreeServing Label Position Reply Payload read Leaf)
    (format : OpeningFormat Plain Leaf Digest)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (drawing : Drawing CoinType Coin) (valid : Claim → Prop) :
    Route ((Provider.tree (CoinType := CoinType) (Coin := Coin) format serving.layout).ideal
        (names.served fun label => serving.serves label = true) drawing valid)
      [names.idealGame (serving.Salt Digest) read drawing valid] :=
  Provider.servedRoute (fun label => serving.serves label = true)
    (Provider.tree format serving.layout) names read serving.payload serving.reads drawing valid

end

end Demonstrandum
