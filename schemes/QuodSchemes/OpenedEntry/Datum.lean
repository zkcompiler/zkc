module

public import Quod.Description.Linked
public import QuodLibrary.Transport.Datum
public import QuodLibrary.Tree.Datum
public import QuodLibrary.Position.Datum

/-!
# An entry opened: the description

A claim is a Boolean. The prover commits to a vector of four naturals by one oracle message of a
kind of fixed vectors (`entries`). The verifier draws one block of three coins: two positions in
the vector, and a natural below the size, 256 (`target`). The check told to the decision computes
the position that it asks as the sum of the two positions at the length, by the position unit's
function (`QuodLibrary.Position.add`), and asks the vector there (`accepts`). It accepts where the
answer is the natural drawn, or where the claim is true and the answer is zero. Whatever the
prover commits, a false claim is accepted with one in the size: the natural is drawn after the
commitment and the positions, whatever the distribution of the position.

The position is computed from the coins by a declared function: an expression of a natural
(`Quod.Datum.Expression.natural`) reads only static parameters and loop indices, and the core's
coin from bytes (`Core.coinDecode`) reads a value below a bound only from the leading bytes of
its input, as many as the bound needs, so at a length below 256 it reads one coin of two written
one after the other.

The expressions of code have no equality of two values, so the check compares the answer with
the natural drawn by the tree unit's comparison of a natural with a value below a bound
(`QuodLibrary.Tree.opened`), and tests the answer for zero as a position below two to the depth
zero (`QuodLibrary.Tree.inside`).

The descriptions are over the vocabulary of the transport unit at one slot of one byte and a
capacity of three coins, so that one block of three coins fits a line, of the tree unit at
digests of one byte, so that the scheme can be deployed at the tree provider over the line, of
the position unit, and of the kind.
-/
namespace QuodSchemes.OpenedEntry

open Quod.Datum

@[expose] public section

/-- The size of the natural drawn. -/
def size : Nat := 256

/-- The length of the vector committed. -/
def length : Nat := 4

/-- **The kind of the oracle message**: a fixed vector of four naturals, asked at a position below
its length and answered by the natural there. -/
def entries : KindDecl where
  key := key% "entries"
  statics := ⟨0, []⟩
  payload := .sequence .nat (.literal length)
  index := .bounded (.literal length)
  answer := .nat
  read := Core.sequenceItem.key
  readArgs := ⟨[.literal length], [.nat]⟩

/-- The vocabulary: the transport unit's at one slot of one byte and three coins, the tree
unit's at digests of one byte, the position unit's, and the kind. -/
def vocabulary : Vocabulary :=
  ⟨[], [QuodLibrary.Transport.same, QuodLibrary.Tree.bit, QuodLibrary.Tree.same 1,
      QuodLibrary.Transport.slot, QuodLibrary.Tree.inside, QuodLibrary.Tree.opened,
      QuodLibrary.Transport.concat, QuodLibrary.Transport.chunked, QuodLibrary.Position.add],
    [QuodLibrary.Transport.hash 1 3, QuodLibrary.Tree.leafHash 1, QuodLibrary.Tree.nodeHash 1],
    [entries]⟩

/-- The empty tuple. -/
abbrev unit : Ty := Core.unit

/-- A handle of the kind. -/
def handle : Ty := .handle entries.key [] []

/-- A position in the vector. -/
def position : Ty := .bounded (.literal length)

/-- A natural below the size. -/
def target : Ty := .bounded (.literal size)

/-- The vector that the prover commits to. -/
def vector : Ty := .sequence .nat (.literal length)

/-- **The check told to the decision**: the position asked, the sum of the two positions drawn
at the length; the answer of the vector there; and then whether the answer is the natural drawn,
or else the claim and whether the answer is zero. Its parameters are the handle, the two
positions, the natural drawn and the claim, the last nearest. -/
def accepts : Def where
  vocabulary := ⟨[], [QuodLibrary.Tree.inside, QuodLibrary.Tree.opened,
    QuodLibrary.Position.add], [], [entries]⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [handle, position, position, target, .bool], .bool,
    ⟨[.ofKind entries.key .query], []⟩⟩
  body := .mk [
    .compute position
      (.function QuodLibrary.Position.add.key ⟨[.literal length], []⟩ [3, 2]),
    .op .nat (.ofKind entries.key .query) ⟨[], []⟩ [5, 0],
    .compute .bool (.function QuodLibrary.Tree.opened.key ⟨[.literal size], []⟩ [0, 3]),
    .branch .bool .boolean 0 [
      .mk [.branch .bool .boolean 3 [
        .mk [] 0,
        .mk [.compute .nat (.natural (.literal 0)),
          .compute .bool (.function QuodLibrary.Tree.inside.key ⟨[], []⟩ [2, 0])] 0]] 0,
      .mk [] 0]] 0

/-- The prover, whose witness is the vector, and which commits to it. -/
def prover : Role :=
  ⟨false, vector, unit, ⟨[], []⟩, [.fixed (.ofKind entries.key .send)], []⟩

/-- The public verifier, which draws coins. -/
def verifier : Role := ⟨true, unit, unit, ⟨[], []⟩, [Core.coin.key], []⟩

/-- The transcript: the handle, the two positions and the natural drawn. -/
def transcript : Ty := .tuple [handle, position, position, target]

/-- **The protocol**: the prover commits to the vector, the verifier draws two positions and a
natural below the size in one block, and the check is told. -/
def opening : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [accepts.signature]
  packages := []
  protocols := []
  signature := { naturals := 0, roles := [prover, verifier], claim := .bool, output := unit,
                 transcript := transcript,
                 decisionInterface := ⟨[.ofKind entries.key .query], []⟩ }
  body := .mk [
    .sendOracle 0 entries.key ⟨[], []⟩ 1,
    .coin 1 position,
    .coin 1 position,
    .coin 1 target,
    .tell 0 [] [3, 2, 1, 0, 6],
    .shared (.compute unit (.tuple []))] [0, 0, 0]

/-- The protocol linked with its check. -/
def openingLinked : ResolvedDescription :=
  .mk opening 0 [] [] [(.mk accepts 0 [] [] [] [], [])] [] []

end

end QuodSchemes.OpenedEntry
