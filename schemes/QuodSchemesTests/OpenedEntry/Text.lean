module

import Quod.Description.Least
import QuodLibrary.HashTree.Datum
import QuodLibrary.Transport.Datum
import QuodSchemes.OpenedEntry.Spec
import QuodSchemesTests.Support.Units
import QuodTests.Support.KernelRfl
import QuodTests.Support.SourceText

/-!
# The opened entry as a text

The text says the protocol, its check and the relation. The kernel finds that the description is
the written one, and that the check and the relation are the written ones with the least vocabulary
of each. The kind of the oracle message is what a unit declares, so the text uses the unit of the
kind beside those of the line and the tree. The text names the tree by its unit; what it is given
under that name are the tree's hashes at the key of the kind that it commits.
-/

namespace QuodSchemesTests.OpenedEntry.Text

open Quod.Datum Quod.Frontend QuodTests.Frontend QuodSchemes.OpenedEntry

/-- The unit of the line, at three slots of one byte, that of the tree, at the key of the kind and
digests of one byte, and that of the kind. -/
def units : List TextUnit := [
  ⟨QuodLibrary.Transport.declarations 1 3, []⟩,
  ⟨{ QuodLibrary.HashTree.declarations entries.key 1 with name := ⟨key% "tree", 1⟩ }, []⟩,
  ⟨kindUnit.declarations, []⟩]

/-- The text before the protocol. -/
abbrev before : List Nat := characters% "module opened_entry

use transport 1
use tree 1
use entries 1

type Position = index<4>

def accepts(vector: Oracle<entries>, first: Position, second: Position, target: index<256>,
        claim: bool) -> bool:
    split = bounded::split<2, 4>(bounded::add<4, 4>(first, second))
    answer <- ask entries::query(vector, split.1)
    hit = bounded::is<256>(answer, target)
    return if hit then hit else if claim then answer == 0 else hit
"

/-- The protocol and the relation. -/
abbrev after : List Nat := characters% "
pub protocol Opening roles(P, public V)(claim: bool @(P, V), values: [nat; 4] @P):
    vector <- send values to V as oracle entries
    first <- draw Position from V to P
    second <- draw Position from V to P
    target <- draw index<256> from V to P
    guard @V accepts(vector, first, second, target, claim)

relation Zero of Opening:
    nought = 0
    zeros = (values[0] == nought and values[1] == nought and values[2] == nought
        and values[3] == nought)
    return if claim then zeros else false
"

abbrev text : List Nat := before ++ after

/-- The units in use declare the vocabulary of the scheme. -/
example : valueOf (·.vocabulary) (elaborateWith units text) = some vocabulary := by kernel_rfl

/-- **The text gives the written protocol.** -/
example : valueOf (·.protocols.map (·.code)) (elaborateWith units text) = some [opening] := by
  kernel_rfl

/-- With their least vocabularies the check and the relation are the written ones. -/
example : valueOf (·.definitions.map (·.code.map (·.least))) (elaborateWith units text) =
    some [some accepts.least] := by
  kernel_rfl

example : valueOf (·.relations.map fun made => (made.protocol, made.definition.code.map (·.least)))
      (elaborateWith units text) =
    some [(key% "Opening", some relation.least)] := by
  kernel_rfl

/-- And so are the linked protocol and the linked relation, which a scheme holds, with the least
vocabulary at every item of their trees. -/
example : valueOf (·.protocols.map (·.linked.map (·.least))) (elaborateWith units text) =
    some [some openingLinked.least] := by
  kernel_rfl

example : valueOf (·.relations.map (·.definition.linked.map (·.least)))
      (elaborateWith units text) =
    some [some relationR.least] := by
  kernel_rfl

/-- The headers that differ: the check and the relation of the text hold its whole vocabulary, the
written check holds the kind alone, and the written relation nothing. -/
example : valueOf (fun made => (made.definitions ++ made.relations.map (·.definition)).map
      (·.code.map (·.vocabulary))) (elaborateWith units text) =
    some [some vocabulary, some vocabulary] := by
  kernel_rfl

example : [accepts, relation].map (·.vocabulary) =
    [⟨[], [], [], [entries]⟩, ⟨[], [], [], []⟩] := rfl

example : gives units [opening] text = some true := by kernel_rfl

/-- Where the vector is sent after a coin, the text gives another protocol. -/
example : gives units [opening] (before ++
    characters% "
pub protocol Opening roles(P, public V)(claim: bool @(P, V), values: [nat; 4] @P):
    first <- draw Position from V to P
    vector <- send values to V as oracle entries
    second <- draw Position from V to P
    target <- draw index<256> from V to P
    guard @V accepts(vector, first, second, target, claim)
") = some false := by
  kernel_rfl

/-- The kind is known by the unit that declares it, and not where the text does not use it. -/
example : refusedIn (elaborateWith units) .name (.unknown .kind) (characters% "use transport 1
use tree 1

def same(vector: Oracle<¶entries>) -> bool: true
") = true := by
  kernel_rfl

end QuodSchemesTests.OpenedEntry.Text
