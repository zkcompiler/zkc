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

The text says the protocol, its check, the relation, and the scheme with its deployment and its
goals. The kernel finds that the scheme of the text is the written one (`written`), with the least
vocabulary of each item on both sides. The kind of the oracle message is what a unit declares, so
the text uses the unit of the kind beside those of the line and the tree. The text names the tree by
its unit; what it is given under that name are the tree's hashes at the key of the kind that it
commits, which is the key of the tree's use in the deployment.
-/

namespace QuodSchemesTests.OpenedEntry.Text

open Quod.Datum Quod.Frontend QuodTests.Frontend QuodSchemes.OpenedEntry
open Demonstrandum (CheckedScheme)

/-- The unit of the line, at three slots of one byte, that of the tree, at the key of the kind and
digests of one byte, and that of the kind. -/
def units : List TextUnit := [
  ⟨QuodLibrary.Transport.declarations 1 3, []⟩,
  ⟨{ QuodLibrary.HashTree.declarations entries.key 1 with name := ⟨key% "tree", 1⟩ }, []⟩,
  ⟨kindUnit.declarations, []⟩]

/-- What a text reads of the records of the three units. The line is the one whose readers read a
deployment with commitments. -/
def records : List UnitRecord := [
  { transport with name := ⟨key% "transport.commitments", 1⟩ },
  record ⟨key% "tree", 1⟩ .commitment [.bytes] [key% "digest"] [key% "queries"],
  record ⟨key% "entries", 1⟩ .protocol [] [] []]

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

/-- The protocol, the relation, and the scheme up to its goals. -/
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

scheme Entry of Opening:
    relation = Zero
    deployment = line(purpose = \"\\x03\", format = 0):
        line = transport::commitments 1 (slot = 1, hash = \"sha2-256.mgf1\")
        entries = tree 1 (digest = 1, hash = \"sha2-256.mgf1\")
        entry_kind = entries 1
"

abbrev goals : List Nat := characters% "    goal soundness <= (
        (line::queries + 4) * (4913 / 4096 * (1 / 256))
        + (entries::queries + 6) * (3 * (entries::queries + 6) + (line::queries * 2 + 2))
            * (1 / 256))
    goal completeness <= 0
"

abbrev text : List Nat := before ++ after ++ goals

/-! ## The scheme -/

/-- A scheme with the least vocabulary at every item of its protocols and of its relation. -/
def least (scheme : CheckedScheme) : CheckedScheme :=
  { scheme with stages := scheme.stages.map (·.least), relation := scheme.relation.least }

/-- The scheme of a text as a statement reads it, at a capacity of a block of coins, where the
deployment is a line with the tree and one unit that has no settings. A statement says which kind
the tree serves: here the kind whose key is that of the tree's use. -/
def stated (capacity : Nat) (made : SchemeDefinition) : Option CheckedScheme :=
  match made.deployment with
  | ⟨format, .line purpose ⟨_, _, [slot], _⟩, [⟨kind, _, [_], _⟩, ⟨_, _, [], _⟩]⟩ => some {
      stages := made.stages
      relation := made.relation
      deployment := QuodLibrary.Transport.commitmentDeployment purpose format slot capacity
        [⟨kind, QuodLibrary.HashTree.commitmentUnit.name, QuodLibrary.HashTree.hashKey⟩]
      naturals := []
      goals := made.goals }
  | _ => none

/-- The schemes of the text, seen through a function. -/
def schemes {α : Type} (read : SchemeDefinition → α) : Option (List α) :=
  valueOf (·.schemes.map read) (elaborateWith units text records)

/-- **The scheme of the text is the written one**, at blocks of three coins, with the least
vocabulary at every item. -/
theorem written : schemes (fun made => (stated 3 made).map least) =
    some [some (least scheme)] := by
  kernel_rfl

/-- Whether a text with these goals has the bounds of the written scheme. -/
def bounds (goals : List Nat) : Option (List Bool) :=
  valueOf (·.schemes.map fun made =>
      decide (made.goals.map (·.error) = [goal.error, complete.error]))
    (elaborateWith units (before ++ after ++ goals) records)

example : bounds goals = some [true] := by kernel_rfl

/-- With one hash of the tree fewer, the bound is another one. -/
example : bounds (characters% "    goal soundness <= (
        (line::queries + 4) * (4913 / 4096 * (1 / 256))
        + (entries::queries + 5) * (3 * (entries::queries + 5) + (line::queries * 2 + 2))
            * (1 / 256))
    goal completeness <= 0
") = some [false] := by kernel_rfl

/-- What is chosen of the deployment. The uses stand in the order of their keys, a shorter one
first. -/
example : schemes (·.deployment) = some [{
    format := 0
    carrier := .line purpose
      ⟨key% "line", ⟨key% "transport.commitments", 1⟩, [1], [.named key% "sha2-256.mgf1"]⟩
    uses := [
      ⟨key% "entries", ⟨key% "tree", 1⟩, [1], [.named key% "sha2-256.mgf1"]⟩,
      ⟨key% "entry_kind", ⟨key% "entries", 1⟩, [], []⟩] }] := by
  kernel_rfl

/-! ## The items of the scheme -/

/-- The units in use declare the vocabulary of the scheme. -/
example : valueOf (·.vocabulary) (elaborateWith units text records) = some vocabulary := by
  kernel_rfl

/-- **The text gives the written protocol.** -/
example : valueOf (·.protocols.map (·.code)) (elaborateWith units text records) =
    some [opening] := by
  kernel_rfl

/-- With their least vocabularies the check and the relation are the written ones. -/
example : valueOf (·.definitions.map (·.code.map (·.least)))
      (elaborateWith units text records) =
    some [some accepts.least] := by
  kernel_rfl

example : valueOf (·.relations.map fun made => (made.protocol, made.definition.code.map (·.least)))
      (elaborateWith units text records) =
    some [(key% "Opening", some relation.least)] := by
  kernel_rfl

/-- The headers that differ: the check and the relation of the text hold its whole vocabulary, the
written check holds the kind alone, and the written relation nothing. -/
example : valueOf (fun made => (made.definitions ++ made.relations.map (·.definition)).map
      (·.code.map (·.vocabulary))) (elaborateWith units text records) =
    some [some vocabulary, some vocabulary] := by
  kernel_rfl

example : [accepts, relation].map (·.vocabulary) =
    [⟨[], [], [], [entries]⟩, ⟨[], [], [], []⟩] := rfl

/-! ## Texts of other protocols -/

/-- Where the vector is sent before the coins, the text gives the written protocol, and where it is
sent after one, another. -/
example : gives units [opening] (before ++
    characters% "
pub protocol Opening roles(P, public V)(claim: bool @(P, V), values: [nat; 4] @P):
    vector <- send values to V as oracle entries
    first <- draw Position from V to P
    second <- draw Position from V to P
    target <- draw index<256> from V to P
    guard @V accepts(vector, first, second, target, claim)
") = some true := by
  kernel_rfl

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
