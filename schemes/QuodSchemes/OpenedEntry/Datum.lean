module

public import Quod.Description.Linked
public import QuodLibrary.Transport.Datum
public import QuodLibrary.Tree.Datum

/-!
# An entry opened: the description

A claim is a Boolean, and it holds where it is `true`. The prover commits to a vector of two
naturals by one oracle message of a kind of fixed vectors (`entries`). The verifier draws one
block of two coins: a position in the vector, and a natural below the size, 256 (`target`). The
check told to the decision asks the vector at the position; where the claim is false, it accepts
only where the answer is the natural drawn (`accepts`). Whatever the prover commits, a false
claim is accepted with one in the size: the natural is drawn after the commitment.

The position is the first coin itself. The datum computes no value of a type below a bound from
other values: an expression of a natural (`Quod.Datum.Expression.natural`) reads only static
parameters and loop indices and has the type of a natural, and no function of the core gives a
value below a bound from run values. So a position cannot be computed from several coins here; a
function or an expression from values to a type below a bound would be needed for it.

The expressions of code have no equality of two values, so the check compares the answer with
the natural drawn by the tree unit's comparison of a natural with a value below a bound
(`QuodLibrary.Tree.opened`), which it declares.

The descriptions are over the vocabulary of the transport unit at one slot of one byte and a
capacity of two coins, so that one block of two coins fits a line, of the tree unit at digests of
one byte, so that the scheme can be deployed at the tree provider over the line, and of the
kind.
-/

namespace QuodSchemes.OpenedEntry

open Quod.Datum

@[expose] public section

/-- The size of the natural drawn. -/
def size : Nat := 256

/-- The length of the vector committed. -/
def length : Nat := 2

/-- **The kind of the oracle message**: a fixed vector of two naturals, asked at a position below
its length and answered by the natural there. -/
def entries : KindDecl where
  key := key% "entries"
  statics := ⟨0, []⟩
  payload := .sequence .nat (.literal length)
  index := .bounded (.literal length)
  answer := .nat
  read := Core.sequenceItem.key
  readArgs := ⟨[.literal length], [.nat]⟩

/-- The vocabulary: the transport unit's at one slot of one byte and two coins, the tree unit's
at digests of one byte, and the kind. -/
def vocabulary : Vocabulary :=
  ⟨[], [QuodLibrary.Transport.same, QuodLibrary.Tree.bit, QuodLibrary.Tree.same 1,
      QuodLibrary.Transport.slot, QuodLibrary.Tree.inside, QuodLibrary.Tree.opened,
      QuodLibrary.Transport.concat, QuodLibrary.Transport.chunked],
    [QuodLibrary.Transport.hash 1 2, QuodLibrary.Tree.leafHash 1, QuodLibrary.Tree.nodeHash 1],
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

/-- **The check told to the decision**: the answer of the vector at the position, and then the
claim, or whether the answer is the natural drawn. Its parameters are the handle, the position,
the natural drawn and the claim, the last nearest. -/
def accepts : Def where
  vocabulary := ⟨[], [QuodLibrary.Tree.opened], [], [entries]⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [handle, position, target, .bool], .bool, ⟨[.ofKind entries.key .query], []⟩⟩
  body := .mk [
    .op .nat (.ofKind entries.key .query) ⟨[], []⟩ [3, 2],
    .branch .bool .boolean 1 [
      .mk [.compute .bool (.function QuodLibrary.Tree.opened.key ⟨[.literal size], []⟩ [0, 2])]
        0,
      .mk [.compute .bool (.boolean true)] 0]] 0

/-- The prover, whose witness is the vector, and which commits to it. -/
def prover : Role :=
  ⟨false, vector, unit, ⟨[], []⟩, [.fixed (.ofKind entries.key .send)], []⟩

/-- The public verifier, which draws coins. -/
def verifier : Role := ⟨true, unit, unit, ⟨[], []⟩, [Core.coin.key], []⟩

/-- The transcript: the handle, the position and the natural drawn. -/
def transcript : Ty := .tuple [handle, position, target]

/-- **The protocol**: the prover commits to the vector, the verifier draws a position and a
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
    .coin 1 target,
    .tell 0 [] [2, 1, 0, 5],
    .shared (.compute unit (.tuple []))] [0, 0, 0]

/-- The protocol linked with its check. -/
def openingLinked : ResolvedDescription :=
  .mk opening 0 [] [] [(.mk accepts 0 [] [] [] [], [])] [] []

end

end QuodSchemes.OpenedEntry
