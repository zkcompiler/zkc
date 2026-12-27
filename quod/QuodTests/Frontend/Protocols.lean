module

import Quod.Frontend.File
import QuodTests.Description.Calls
import QuodTests.Description.Check
import QuodTests.Description.Folding
import QuodTests.Description.Sumcheck
import QuodTests.Support.KernelRfl
import QuodTests.Support.SourceText
import QuodTests.Support.SourceTexts

/-!
# Texts of the descriptions that are written by hand

Descriptions that other tests use are written there as data. Here each has a text, in
`QuodTests.Support.SourceTexts`, and the kernel computes that the text gives that data whole, with
the least vocabulary: the steps, who holds each value, the records of the roles, the transcript and
the slots.

The slots of a text are in the order in which the first calls are computed. Two of the descriptions
by hand have another order, and they are compared with the slots renumbered, by a function that is
written here. The sumcheck by hand has a last protocol that a text cannot say (it is a parameter):
the one that is compared here is written from the same steps and code, without it.
-/

namespace QuodTests.Frontend.Protocols

open Quod.Datum Quod.Frontend

/-- The description of each protocol that a text gives, in order. -/
def descriptions (vocabulary : Vocabulary) (text : List Nat) : Option (List Description) :=
  valueOf (·.protocols.map (·.code)) (elaborate vocabulary text)

/-! ## The three moves -/

example : descriptions Description.Thread.vocabulary Texts.threeMoves =
    some [Description.Thread.schnorr.least] := by kernel_rfl

/-! ## Rounds -/

example : descriptions Description.Thread.rounds.vocabulary Texts.rounds =
    some [Description.Thread.rounds.least] := by kernel_rfl

/-! ## The last checks of the sumcheck -/

example : descriptions Description.Sumcheck.vocabulary Texts.terminal =
    some [(Description.Sumcheck.terminal false).least, Description.Sumcheck.direct.least] := by
  kernel_rfl

example : (valueOf (·.definitions.map (·.code)) (elaborate Description.Sumcheck.vocabulary
    Texts.terminal)) = some [some Description.Sumcheck.ask.least, none] := by kernel_rfl

/-! ## Messages in private -/

example : descriptions ⟨[], [], [], []⟩ Texts.dealing =
    some [Description.Thread.delivery false, Description.Thread.gathering true,
      Description.Check.dealt false] := by kernel_rfl

/-! ## Calls -/

example : descriptions Description.Calls.words Texts.calling =
    some [Description.Calls.child, { Description.Calls.child with
        signature := Description.Calls.signature 0 Description.Calls.two },
      { Description.Calls.child with
        signature := Description.Calls.signature 0 Description.Calls.three },
      Description.Calls.parent, Description.Calls.sendBit,
      Description.Calls.readAfterCall 3] := by kernel_rfl

/-! ## With everything that is called -/

/-- Whether each protocol of a text is in hand, with the definitions and protocols that it calls,
and passes the check of a description in hand. -/
def inHand (vocabulary : Vocabulary) (text : List Nat) : Option (List Bool) :=
  valueOf (·.protocols.map fun found =>
    (found.linked.map (·.checked vocabulary)).getD false) (elaborate vocabulary text)

/-- `checked_of_elaborate` read at one text that declares no kind of oracle message: a description
in hand that the text gives passes the check of one. -/
theorem checked_of_inHand {vocabulary : Vocabulary} {text : List Nat} {place : Nat}
    {whole : ResolvedDescription}
    (found : ((valueOf (fun made => (made.kinds, made.protocols)) (elaborate vocabulary text)).bind
      fun | ([], protocols) => (protocols[place]?).bind (·.linked) | _ => none) = some whole) :
    whole.checked vocabulary = true := by
  cases accepted : elaborate vocabulary text with
  | error => rw [accepted] at found; nomatch found
  | ok made =>
    rw [accepted] at found
    obtain ⟨read, same, found⟩ := Option.bind_eq_some_iff.mp found
    split at found
    case h_2 => nomatch found
    obtain ⟨kinds, protocols⟩ := Prod.mk.inj (Option.some.inj same)
    subst protocols
    obtain ⟨protocol, at_, linked⟩ := Option.bind_eq_some_iff.mp found
    rw [← vocabulary_of_elaborate_of_none accepted kinds]
    exact (((checked_of_elaborate accepted).protocols protocol
      (List.mem_of_getElem? at_)).linked whole linked).checked

-- The three moves by hand, with their check in the slot.
example : (ResolvedDescription.mk Description.Thread.schnorr.least 0 [] []
    [(.mk Description.Thread.check.least 0 [] [] [] [], [])] [] []).checked
      Description.Thread.vocabulary = true :=
  checked_of_inHand (text := Texts.threeMoves) (place := 0) (by kernel_rfl)

-- What fills a place for a protocol is checked beside the description.
example : joinsProtocols Description.Thread.vocabulary Description.Thread.schnorr
    [(.mk Description.Thread.check 0 [] [] [] [], [])] [] = true := by kernel_rfl

example : joinsProtocols Description.Thread.vocabulary Description.Thread.schnorr
    [(.mk Description.Thread.halve 0 [] [] [] [], [])] [] = false := by kernel_rfl

example : joinsProtocols Description.Thread.vocabulary Description.Thread.schnorr
    [(.mk Description.Thread.check 0 [] [] [] [], [])]
    [(.mk Description.Thread.schnorr 0 [] [] [] [] [], [])] = false := by kernel_rfl

example : inHand Description.Thread.vocabulary Texts.threeMoves = some [true] := by kernel_rfl
example : inHand Description.Calls.words Texts.calling =
    some [true, true, true, true, true, true] := by kernel_rfl

-- A definition that is given has no code in the text, so what tells it is not in hand.
example : inHand Description.Sumcheck.vocabulary Texts.terminal = some [true, false] := by
  kernel_rfl

/-! ## What a role keeps of the rounds

`collect` takes what the rounds say, which everyone hears. What one role computes in a round, and
the results of a call in it, are kept by whoever holds them, in a sequence that grows by an item a
round. -/

example : inHand Description.Thread.vocabulary (characters% "module kept
protocol inner roles(P, public V)(x: field @P) -> (shown: field @all, own: field @P):
    a <- send x to V
    c <- draw field from V to P
    return (field::mul(a, c), x)

protocol kept<n: nat> roles(P, public V)(x: field @P) -> (
        shown: [field; n + 1] @all, nonces: [field; n + 1] @P):
    first <- send x to V
    mut shown = [first]
    mut nonces @P = [x]
    for i in 0..n carry (shown: [field; i + 1], nonces: [field; i + 1]):
        k @P <- sample field
        (s, own) <- inner(k)
        shown := sequence::append<i + 1, 1, field>(shown, [s])
        P:
            nonces := sequence::append<i + 1, 1, field>(nonces, [own])
    return (shown, nonces)") = some [true, true] := by kernel_rfl

/-! ## With other numbers of the slots -/

/-- An action with the slot that it calls renumbered. -/
def callAt (slot : Nat → Nat) : Action → Action
  | .call type at_ naturals arguments => .call type (slot at_) naturals arguments
  | other => other

mutual

/-- A step with the slots that it calls and tells renumbered. -/
def stepAt (slot : Nat → Nat) : Step → Step
  | .own role action => .own role (callAt slot action)
  | .shared action => .shared (callAt slot action)
  | .tell check naturals arguments => .tell (slot check) naturals arguments
  | .loop bound carried over (.mk steps results) =>
    .loop bound carried over (.mk (stepsAt slot steps) results)
  | other => other

/-- The same for steps in order. -/
def stepsAt (slot : Nat → Nat) : List Step → List Step
  | [] => []
  | first :: rest => stepAt slot first :: stepsAt slot rest

end

/-- The first two slots change their numbers. -/
def swapped : Nat → Nat
  | 0 => 1
  | 1 => 0
  | slot => slot

-- The text calls the fold before it tells the check.
example : descriptions Description.Folding.vocabulary Texts.foldingTest =
    some [{ Description.Folding.folding with
      slots := [Description.Folding.fold.signature, Description.Folding.check.signature]
      body := .mk (stepsAt swapped Description.Folding.steps) [0, 0, 0] }.least] := by kernel_rfl

-- The code of the two definitions is in the text, so the description is linked with it, and that
-- is what the check of a description in hand accepts.
example : (valueOf (·.protocols.map (·.linked))
      (elaborate Description.Folding.vocabulary Texts.foldingTest)) =
    (descriptions Description.Folding.vocabulary Texts.foldingTest).map (·.map fun found =>
      some (.mk found 0 [] [] [(.mk Description.Folding.fold.least 0 [] [] [] [], []),
        (.mk Description.Folding.check.least 0 [] [] [] [], [])] [] [])) := by kernel_rfl

example : inHand Description.Folding.vocabulary Texts.foldingTest = some [true] := by kernel_rfl

/-- The steps of a description. -/
def stepsOf (description : Description) : List Step :=
  match description.body with
  | .mk steps _ => steps

-- A role that only listens. The text yields one empty tuple that it makes last, and the description
-- by hand the empty results of the call and what the listener started with.
example : descriptions Description.Thread.vocabulary Texts.watched =
    some [Description.Thread.schnorr.least, { Description.Thread.watched with
      body := .mk (stepsOf Description.Thread.watched ++
        [Step.shared (.compute (.tuple []) (.tuple []))]) [0, 0, 0, 0] }.least] := by kernel_rfl

/-- The rounds of the sumcheck by hand, which return the reduced claim with the point, and the
rest of the table. The loop, and the call that takes the coins out of the transcripts of its
rounds, are two steps of the sumcheck by hand. The text calls the message before the check. -/
def sumcheckRounds : Description :=
  let field := Description.Sumcheck.field
  let n := Description.Sumcheck.n
  let reduced : Ty := .tuple [field, .sequence field n]
  let empty : Ty := .tuple []
  { Description.Sumcheck.sumcheck .any with
    families := []
    interfaces := []
    protocols := []
    slots := [Description.Sumcheck.message, Description.Sumcheck.checkRound,
      Description.Sumcheck.fold, Description.Sumcheck.challenges].map (·.signature)
    signature := {
      naturals := 2
      roles := [⟨false, Description.Sumcheck.table n, Description.Sumcheck.table (.literal 0),
        ⟨[], []⟩, [.fixed Core.send.key], []⟩, Description.Sumcheck.verifier]
      claim := field
      output := reduced
      transcript := .tuple [.sequence Description.Sumcheck.roundTy n]
      decisionInterface := ⟨[], []⟩ }
    body := .mk (stepsAt swapped
        (((stepsOf (Description.Sumcheck.sumcheck .any)).drop 3).take 2) ++ [
      .shared (.compute reduced (.tuple [3, 0])),
      .shared (.compute empty (.tuple []))]) [1, 4, 0] }

example : descriptions Description.Sumcheck.vocabulary Texts.sumcheckRounds =
    some [sumcheckRounds.least] := by kernel_rfl

/-! ## The head of a protocol is kept -/

example : valueOf (·.protocols.map fun found => (found.name, found.exported, found.naturals,
      found.roles, found.ports.map fun port => (port.name, port.who)))
    (elaborate Description.Sumcheck.vocabulary Texts.sumcheckRounds) =
    some [(key% "sumcheck", false, [key% "n", key% "q"], [key% "P", key% "V"],
      [(key% "claim", none), (key% "table", some 0)])] := by kernel_rfl

example : valueOf (·.protocols.map fun found =>
      (found.results.map fun result => (result.name, result.who),
        found.slots.map (·.name?), found.calls, found.linked.isSome))
    (elaborate Description.Sumcheck.vocabulary Texts.sumcheckRounds) =
    some [([(key% "reduced", none), (key% "rest", some 0)],
      [some key% "message", some key% "check_round", some key% "fold", none], [], false)] := by
  kernel_rfl

example : valueOf (·.protocols.map (·.exported))
    (elaborate Description.Thread.vocabulary Texts.threeMoves) = some [true] := by kernel_rfl

end QuodTests.Frontend.Protocols
