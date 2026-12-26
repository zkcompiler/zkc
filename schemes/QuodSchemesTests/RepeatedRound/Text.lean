module

public import Quod.Frontend.File
public import QuodLibrary.Catalogue.Datum
public import QuodSchemesTests.Support.Units
import Quod.Description.Least
import QuodSchemes.RepeatedRound.Spec
import QuodTests.Support.KernelRfl
import QuodTests.Support.SourceText

/-!
# The repeated round as a text

The text says the two protocols, the definitions that they call, the relation, and the scheme with
its deployment and its goals. The kernel finds that the scheme of the text is the written one
(`written`), with the least vocabulary of each item on both sides: a text gives every item the
vocabulary of the whole text, and the written definitions and the written relation hold none.
-/

namespace QuodSchemesTests.RepeatedRound.Text

open Quod.Datum Quod.Frontend QuodTests.Frontend QuodSchemes.RepeatedRound
open Demonstrandum (CheckedScheme)

@[expose] public section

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

/-- The scheme up to its deployment. -/
abbrev head : List Nat := characters% "
scheme Rounds of Repeated:
    relation = Valid
"

abbrev deployment : List Nat := characters% "    deployment = line(purpose = \"\\x02\", format = 0):
        line = transport 1 (slot = 1, hash = \"sha2-256.mgf1\")
"

abbrev goals : List Nat :=
  characters% "    goal soundness <= (line::queries + count) * (17 / 16 * (1 / (top + 1)))
    goal completeness <= 0
"

abbrev text : List Nat := before ++ after ++ head ++ deployment ++ goals

end

/-! ## The scheme -/

/-- A scheme with the least vocabulary at every item of its protocols and of its relation. -/
def least (scheme : CheckedScheme) : CheckedScheme :=
  { scheme with stages := scheme.stages.map (·.least), relation := scheme.relation.least }

/-- The scheme of a text as a statement reads it, at a capacity of a block of coins and at its
naturals, where the deployment is a line with no unit beside its transport. A statement names no
implementation and no key of a use. -/
def stated (capacity : Nat) (naturals : List Nat) (made : SchemeDefinition) :
    Option CheckedScheme :=
  match made.deployment with
  | ⟨format, .line purpose ⟨_, _, [slot], _⟩, [], []⟩ => some {
      stages := made.stages
      relation := made.relation
      deployment := QuodLibrary.Transport.lineDeployment purpose format slot capacity
      naturals
      goals := made.goals }
  | _ => none

/-- The schemes that a text gives, seen through a function. -/
def schemes {α : Type} (read : SchemeDefinition → α) (text : List Nat) : Option (List α) :=
  valueOf (·.schemes.map read) (elaborateWith units text QuodLibrary.records)

/-- **The scheme of the text is the written one**, at blocks of one coin, at every count of rounds
and every top value, with the least vocabulary at every item. -/
theorem written (count top : Nat) :
    schemes (fun made => (stated 1 [count, top] made).map least) text =
      some [some (least (scheme count top))] := by
  kernel_rfl

/-- The naturals are those of the protocol, in this order, and the scheme names the protocol and
the relation of the text. -/
example : schemes (fun made => (made.protocol, made.related, made.naturals)) text =
    some [(key% "Repeated", key% "Valid", [key% "count", key% "top"])] := by
  kernel_rfl

/-- **What the text chooses of the deployment is the scheme's value**, with the key of the
transport's use and the function that computes the hash of the line. -/
example : schemes (·.deployment) text = some [choices] := by
  kernel_rfl

/-! ## The items of the scheme -/

/-- The units in use declare the vocabulary of the scheme. -/
example : valueOf (·.vocabulary) (elaborateWith units text QuodLibrary.records) =
    some vocabulary := by kernel_rfl

/-- **The text gives the written protocols.** -/
example : valueOf (·.protocols.map (·.code)) (elaborateWith units text QuodLibrary.records) =
    some [round, QuodSchemes.RepeatedRound.repeated] := by
  kernel_rfl

/-- With their least vocabularies the definitions and the relation are the written ones. -/
example : valueOf (·.definitions.map (·.code.map (·.least)))
      (elaborateWith units text QuodLibrary.records) =
    some [some passes.least, some holds.least] := by
  kernel_rfl

example : valueOf (·.relations.map fun made => (made.protocol, made.definition.code.map (·.least)))
      (elaborateWith units text QuodLibrary.records) =
    some [(key% "Repeated", some relation.least)] := by
  kernel_rfl

/-- The protocol of one round in hand, which the repeated one calls. -/
example : valueOf (·.protocols.map (·.linked.map (·.least)))
      (elaborateWith units text QuodLibrary.records) =
    some [some roundLinked.least, some repeatedLinked.least] := by
  kernel_rfl

/-- The headers that differ: a definition and a relation of the text hold its whole vocabulary, and
the written ones hold none. -/
example : valueOf (fun made => (made.definitions ++ made.relations.map (·.definition)).map
      (·.code.map (·.vocabulary))) (elaborateWith units text QuodLibrary.records) =
    some [some vocabulary, some vocabulary, some vocabulary] := by
  kernel_rfl

example : [passes, holds, relation].map (·.vocabulary) =
    [⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩] := rfl

/-! ## Texts of other schemes -/

/-- Whether the scheme of these lines, after the protocols and the relation, has the deployment, the
relation and the bounds of the written one. -/
def agrees (lines : List Nat) : Option (List Bool) :=
  schemes (fun made => match stated 1 [1, 3] made with
    | some said => decide (said.deployment = (scheme 1 3).deployment ∧
        said.relation.least = relationR.least ∧
        said.goals.map (·.error) = [goal.error, complete.error])
    | none => false) (before ++ after ++ lines)

example : agrees (head ++ deployment ++ goals) = some [true] := by kernel_rfl

/-- The lines of the scheme with another purpose, another format and another slot. -/
example : agrees (head ++ (characters% "    deployment = line(purpose = \"\\x03\", format = 0):
        line = transport 1 (slot = 1)
") ++ goals) = some [false] := by kernel_rfl

example : agrees (head ++ (characters% "    deployment = line(purpose = \"\\x02\", format = 1):
        line = transport 1 (slot = 1)
") ++ goals) = some [false] := by kernel_rfl

example : agrees (head ++ (characters% "    deployment = line(purpose = \"\\x02\", format = 0):
        line = transport 1 (slot = 2)
") ++ goals) = some [false] := by kernel_rfl

/-- With a bound that does not count the rounds, and with the one goal alone. -/
example : agrees (head ++ deployment ++ characters% "
    goal soundness <= line::queries * (17 / 16 * (1 / (top + 1)))
    goal completeness <= 0
") = some [false] := by kernel_rfl

example : agrees (head ++ deployment ++ characters% "
    goal soundness <= (line::queries + count) * (17 / 16 * (1 / (top + 1)))
") = some [false] := by kernel_rfl

/-- With another relation of the protocol. -/
example : agrees ((characters% "
relation Never of Repeated: not claim

scheme Rounds of Repeated:
    relation = Never
") ++ deployment ++ goals) = some [false] := by kernel_rfl

/-- What the uses beside the transport give their units, where the deployment of the text has these
lines too and the field is among the units in use. -/
def arguments (lines : List Nat) : Except Refusal (List (List (List Nat))) :=
  (elaborateWith (units ++ [arithmetic])
      (before ++ after ++ head ++ deployment ++ lines ++ goals) QuodLibrary.records).map
    (·.schemes.map (·.deployment.uses.map (·.arguments)))

/-- **A text names the numbers of a unit as its record does**, in the record's order: of a field the
modulus and the bytes of an element. -/
example : valueOf id (arguments
    (characters% "        field = arithmetic 1 (modulus = 257, bytes = 2)
")) = some [[[257, 2]]] := by kernel_rfl

example : (match arguments (characters% "        field = arithmetic 1 (bytes = 2, modulus = 257)
") with
    | .error refusal => refusal.rule = .setting key% "modulus" false
    | .ok _ => false) = true := by kernel_rfl

example : gives units [round, QuodSchemes.RepeatedRound.repeated] (before ++ after) =
    some true := by
  kernel_rfl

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
