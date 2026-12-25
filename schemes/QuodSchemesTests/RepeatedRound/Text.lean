module

import Quod.Description.Least
import QuodLibrary.Transport.Datum
import QuodSchemes.RepeatedRound.Spec
import QuodSchemesTests.Support.Units
import QuodTests.Support.KernelRfl
import QuodTests.Support.SourceText

/-!
# The repeated round as a text

The text says the two protocols, the definitions that they call and the relation. The kernel finds
that the descriptions are the written ones, and that the definitions and the relation are the
written ones with the least vocabulary of each: a text gives every item the vocabulary of the whole
text, and the written ones hold none.
-/

namespace QuodSchemesTests.RepeatedRound.Text

open Quod.Datum Quod.Frontend QuodTests.Frontend QuodSchemes.RepeatedRound

/-- The unit of the line, at one slot of one byte. -/
def units : List TextUnit := [⟨QuodLibrary.Transport.declarations 1 1, []⟩]

/-- The text before the head of the loop. -/
abbrev before : List Nat := characters% "module repeated_round

use transport 1

def passes<top: nat>(claim: bool, said: index<top + 1>, drawn: index<top + 1>) -> bool:
    return if claim then true else (
        format::write<0, index<top + 1>>(said) == format::write<0, index<top + 1>>(drawn))

def holds(claim: bool) -> bool: claim

pub protocol Round<top: nat> roles(P, public V)(
        claim: bool @(P, V), guess: index<top + 1> @P) -> passed: bool @(P, V):
    said <- send guess to V
    drawn <- draw index<top + 1> from V to P
    return passes<top>(claim, said, drawn)

pub protocol Repeated<count: nat, top: nat> roles(P, public V)(
        claim: bool @(P, V), guess: index<top + 1> @P):
    mut running = claim
"

/-- The text from the head of the loop on. -/
abbrev after : List Nat := characters% "    for i in 0..count:
        next <- Round<top>(running, guess)
        running := next
    guard @V holds(running)

relation Valid of Repeated: claim
"

abbrev text : List Nat := before ++ after

/-- The units in use declare the vocabulary of the scheme. -/
example : valueOf (·.vocabulary) (elaborateWith units text) = some vocabulary := by kernel_rfl

/-- **The text gives the written protocols.** -/
example : valueOf (·.protocols.map (·.code)) (elaborateWith units text) =
    some [round, QuodSchemes.RepeatedRound.repeated] := by
  kernel_rfl

/-- With their least vocabularies the definitions and the relation are the written ones. -/
example : valueOf (·.definitions.map (·.code.map (·.least))) (elaborateWith units text) =
    some [some passes.least, some holds.least] := by
  kernel_rfl

example : valueOf (·.relations.map fun made => (made.protocol, made.definition.code.map (·.least)))
      (elaborateWith units text) =
    some [(key% "Repeated", some relation.least)] := by
  kernel_rfl

/-- And so are the linked protocols and the linked relation, which a scheme holds, with the least
vocabulary at every item of their trees. -/
example : valueOf (·.protocols.map (·.linked.map (·.least))) (elaborateWith units text) =
    some [some roundLinked.least, some repeatedLinked.least] := by
  kernel_rfl

example : valueOf (·.relations.map (·.definition.linked.map (·.least)))
      (elaborateWith units text) =
    some [some relationR.least] := by
  kernel_rfl

/-- The headers that differ: a definition and a relation of the text hold its whole vocabulary, and
the written ones hold none. -/
example : valueOf (fun made => (made.definitions ++ made.relations.map (·.definition)).map
      (·.code.map (·.vocabulary))) (elaborateWith units text) =
    some [some vocabulary, some vocabulary, some vocabulary] := by
  kernel_rfl

example : [passes, holds, relation].map (·.vocabulary) =
    [⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩] := rfl

example : gives units [round, QuodSchemes.RepeatedRound.repeated] text = some true := by kernel_rfl

/-- With a round more, the text gives other protocols. -/
example : gives units [round, QuodSchemes.RepeatedRound.repeated] (before ++
    characters% "    for i in 0..count + 1:
        next <- Round<top>(running, guess)
        running := next
    guard @V holds(running)
") = some false := by
  kernel_rfl

/-- With a check of the claim that the loop starts with, and not of the one that it ends with, the
text gives other protocols. -/
example : gives units [round, QuodSchemes.RepeatedRound.repeated] (before ++
    characters% "    for i in 0..count:
        next <- Round<top>(running, guess)
        running := next
    guard @V holds(claim)
") = some false := by
  kernel_rfl

end QuodSchemesTests.RepeatedRound.Text
