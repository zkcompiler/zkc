module

import DemonstrandumTests.Support.Unwritten
import Demonstrandum.Semantics.Spec.Run
import Demonstrandum.Semantics.Spec.Exits
import Demonstrandum.Bridge.Program.Reading
import Demonstrandum.Statement.Model
import DemonstrandumTests.Support.KernelRfl
import QuodTests.Description.Thread
import Quod.Datum.Check.Code
import Demonstrandum.Semantics.Types.Size

/-! The smallest protocol from its description to its run. Projection gives the description
of a three-move protocol a program for each role and a decision. The meaning of each, at an
interpretation of the vocabulary over any field and any group, is the process that a reader
would write by hand over the same operations; and the run of the two programs is the one
process of both roles, in which the verifier has heard what the prover said. Nothing here is
proved by reasoning about the protocol: each equation is computed, by the elaborator's
reflexivity for a meaning and by the kernel's for the run. Whether the check holds is computed
by no one at any field and group, so what a decision gives is computed from the check's answer,
and the check's equation, or its negation, is a hypothesis. -/

namespace DemonstrandumTests.Semantics.Thread

open Demonstrandum Quod.Datum
open QuodTests.Description.Thread (vocabulary function field group schnorr check iterate halve tables
  table verifierProgram schnorrDecision hearerProgram)

/-- A field and a group as a reader gives them: types and functions, with no law. -/
structure Setting where
  F : Type
  G : Type
  zero : F
  generator : G
  add : F → F → F
  mul : F → F → F
  power : G → F → G
  product : G → G → G
  fieldEqual : DecidableEq F
  groupEqual : DecidableEq G

/-- The carriers, by key. -/
def carrier (F G : Type) : Carriers := fun key =>
  if key = key% "field" then F else if key = key% "group" then G else Unit

/-- Equality of each carrier, decided as the setting decides it. -/
def equal (S : Setting) (key : Key) : DecidableEq (carrier S.F S.G key) := by
  unfold carrier
  split
  · exact S.fieldEqual
  · split
    · exact S.groupEqual
    · infer_instance

/-- The interpretation of the thread's vocabulary in a setting: a meaning for each of its
functions, in its order. -/
def interpretation (S : Setting) : Interpretation vocabulary where
  checked := rfl
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check rfl
  carrier := carrier S.F S.G
  equal := equal S
  inhabited := fun key => by
    unfold carrier
    split
    · exact ⟨S.zero⟩
    · split
      · exact ⟨S.generator⟩
      · exact ⟨()⟩
  functions :=
    ((.total fun _ (left, right, ()) => S.add left right :
        FunctionMeaning (carrier S.F S.G) (function key% "field.add" [field, field] field)),
     (.total fun _ (left, right, ()) => S.mul left right :
        FunctionMeaning (carrier S.F S.G) (function key% "field.mul" [field, field] field)),
     (.total fun _ (base, exponent, ()) => S.power base exponent :
        FunctionMeaning (carrier S.F S.G) (function key% "group.exp" [group, field] group)),
     (.total fun _ (left, right, ()) => S.product left right :
        FunctionMeaning (carrier S.F S.G) (function key% "group.mul" [group, group] group)),
     (.total fun _ () => S.generator :
        FunctionMeaning (carrier S.F S.G) (function key% "group.generator" [] group)), ())

variable (S : Setting)

local notation "I" => interpretation S

/-! ## The operations of the protocol -/

def fieldTy : GroundTy := .primitive key% "field"
def groupTy : GroundTy := .primitive key% "group"

def sample : Operation I := ⟨Core.sample, [], [fieldTy], rfl, ()⟩
def draw : Operation I := ⟨Core.coin, [], [fieldTy], rfl, ()⟩
def getCoin : Operation I := ⟨Core.getCoin, [], [fieldTy], rfl, ()⟩
def sayGroup (value : S.G) : Operation I := ⟨Core.send, [], [groupTy], rfl, (value, ())⟩
def sayField (value : S.F) : Operation I := ⟨Core.send, [], [fieldTy], rfl, (value, ())⟩
def hearGroup : Operation I := ⟨Core.receive, [], [groupTy], rfl, ()⟩
def hearField : Operation I := ⟨Core.receive, [], [fieldTy], rfl, ()⟩

/-- A group element and a field element as values. -/
def ofGroup (value : S.G) : Val (I).carrier := .primitive key% "group" value
def ofField (value : S.F) : Val (I).carrier := .primitive key% "field" value

/-- What the program of a role gives: the transcript, the empty output claim, and the empty
result of the role. -/
def outcome (commitment : S.G) (coin response : S.F) : Val (I).carrier :=
  .tuple [.tuple [ofGroup S commitment, ofField S coin, ofField S response], .tuple [],
    .tuple [.tuple []]]

/-! ## The processes, written by hand -/

/-- The prover, of the witness: a nonce, its commitment said, the coin, the response said. -/
def prover (witness : S.F) : Process I (Val (I).carrier) := do
  let nonce : S.F ← perform (sample S)
  let _ : Unit ← perform (sayGroup S (S.power S.generator nonce))
  let coin : S.F ← perform (getCoin S)
  let _ : Unit ← perform (sayField S (S.add nonce (S.mul coin witness)))
  pure (outcome S (S.power S.generator nonce) coin (S.add nonce (S.mul coin witness)))

/-- The verifier: it hears the commitment, draws the coin and hears the response. -/
def verifier : Process I (Val (I).carrier) := do
  let commitment : S.G ← perform (hearGroup S)
  let coin : S.F ← perform (draw S)
  let response : S.F ← perform (hearField S)
  pure (outcome S commitment coin response)

/-- The two together: each thing said is one operation, and both have the one transcript. -/
def joint (witness : S.F) : Process I (Val (I).carrier × Val (I).carrier) := do
  let nonce : S.F ← perform (sample S)
  let _ : Unit ← perform (sayGroup S (S.power S.generator nonce))
  let coin : S.F ← perform (draw S)
  let _ : Unit ← perform (sayField S (S.add nonce (S.mul coin witness)))
  pure (outcome S (S.power S.generator nonce) coin (S.add nonce (S.mul coin witness)),
    outcome S (S.power S.generator nonce) coin (S.add nonce (S.mul coin witness)))

/-! ## The meanings of what projection gives -/

/-- The check in hand: it has nothing to link. -/
def linkedCheck : Resolved := .mk check 0 [] [] [] []

/-- A program or a decision of the description in hand: its one slot is the check. -/
def linked (code : Def) : Resolved := .mk code 0 [] [] [(linkedCheck, [])] []

-- What is run here is checked code.
example : [QuodTests.Description.Thread.proverProgram, verifierProgram, schnorrDecision].all
    (linked · |>.checked vocabulary) = true := by
  decide +kernel

/-- The meaning of the program that projection gives a set of roles, with the prover at the
address 0 and the verifier at 1. -/
def programOf (roles : List Nat) (values : List (Val (I).carrier)) :
    Except ProjectError (Process I (Val (I).carrier)) :=
  (project schnorr roles).map fun program => meaning I (linked program) [0, 1] values

-- The prover's program, of the claim and the witness, is the prover.
example (claim : S.G) (witness : S.F) :
    programOf S [0] [ofGroup S claim, ofField S witness] = .ok (prover S witness) := by kernel_rfl

-- The verifier's program, of the claim and its empty witness, is the verifier.
example (claim : S.G) :
    programOf S [1] [ofGroup S claim, .tuple []] = .ok (verifier S) := by kernel_rfl

-- The run of the two programs, the prover's asking, is the joint process.
example (claim : S.G) (witness : S.F) :
    (do
      let first ← programOf S [0] [ofGroup S claim, ofField S witness]
      let second ← programOf S [1] [ofGroup S claim, .tuple []]
      pure (link [0] [1] first second)) = .ok (joint S witness) := by kernel_rfl

-- The check, of the claim, the commitment, the coin and the response: `g ^ z = a * h ^ c`.
example (claim commitment : S.G) (coin response : S.F) :
    meaning I linkedCheck []
        [ofGroup S claim, ofGroup S commitment, ofField S coin, ofField S response] =
      pure (.bool (@decide (S.power S.generator response =
        S.product commitment (S.power claim coin)) (S.groupEqual _ _))) := rfl

/-- The meaning of the decision that projection gives, of the claim and a transcript. -/
def decisionOf (claim commitment : S.G) (coin response : S.F) :
    Except ProjectError (Process I (Val (I).carrier)) :=
  (decision schnorr).map fun code => meaning I (linked code) []
    [ofGroup S claim, .tuple [ofGroup S commitment, ofField S coin, ofField S response]]

/-- A check in hand that gives one Boolean, whatever it is given. -/
def answering (told : Bool) : Resolved :=
  .mk { check with body := .mk [.compute .bool (.boolean told)] 0 } 0 [] [] [] []

/-- Whether the check holds of the claim and what a transcript holds: `g ^ z = a * h ^ c`, by the
setting's equality of group elements. -/
def holdsAt (claim commitment : S.G) (coin response : S.F) : Bool :=
  @decide (S.power S.generator response = S.product commitment (S.power claim coin))
    (S.groupEqual _ _)

variable {S} in
theorem holdsAt_true {claim commitment : S.G} {coin response : S.F}
    (holds : S.power S.generator response = S.product commitment (S.power claim coin)) :
    holdsAt S claim commitment coin response = true :=
  @decide_eq_true _ (S.groupEqual _ _) holds

variable {S} in
theorem holdsAt_false {claim commitment : S.G} {coin response : S.F}
    (fails : S.power S.generator response ≠ S.product commitment (S.power claim coin)) :
    holdsAt S claim commitment coin response = false :=
  @decide_eq_false _ (S.groupEqual _ _) fails

/-- The decision is one of what the check gives on what the transcript holds. -/
theorem decisionOf_answering (claim commitment : S.G) (coin response : S.F) :
    decisionOf S claim commitment coin response =
      (decision schnorr).map fun code =>
        meaning I (.mk code 0 [] [] [(answering (holdsAt S claim commitment coin response), [])] [])
          [] [ofGroup S claim,
            .tuple [ofGroup S commitment, ofField S coin, ofField S response]] := by
  kernel_rfl

-- Where the check is true the decision ends with no value to give, and where it is false with a
-- rejection.
example (claim commitment : S.G) (coin response : S.F)
    (holds : S.power S.generator response = S.product commitment (S.power claim coin)) :
    decisionOf S claim commitment coin response = .ok (pure (.tuple [])) := by
  rw [decisionOf_answering, holdsAt_true holds]
  kernel_rfl

example (claim commitment : S.G) (coin response : S.F)
    (fails : S.power S.generator response ≠ S.product commitment (S.power claim coin)) :
    (decisionOf S claim commitment coin response).map exitAt = .ok (some .reject) := by
  rw [decisionOf_answering, holdsAt_false fails]
  kernel_rfl

/-! ## The protocol as the theory's subject

The interaction at names of the hearer and the decision: what the theory's routes start
from. The protocol has no oracle message, so everything is heard in plain. -/

-- The public verifier of the description is its role 1, and its program is the program of
-- that role.
example : schnorr.signature.verifiers = [1] := rfl
example : project schnorr schnorr.signature.verifiers = .ok verifierProgram := by kernel_rfl

/-- What the verifier starts from: a claim that is a group element. -/
def start : Start := ⟨groupTy, rfl⟩

example : startOf schnorr.signature [] [] = some start := rfl

-- A description whose claim is an oracle message has no start: its interaction is among
-- messages that were sent before it.
example : (startOf { schnorr.signature with claim := .handle key% "word" [] [] } [] []).isNone =
    true := rfl

/-- The hearer in hand: its one slot is the verifier's program. -/
def linkedHearer : Resolved := .mk hearerProgram 0 [] [] [(linked verifierProgram, [])] []

-- The hearer is checked code.
example : linkedHearer.checked vocabulary = true := by decide +kernel

/-- The interaction of the protocol: its hearer and its decision. Its claims are the group
elements. -/
def protocol :=
  interactionOf I start (meaning I linkedHearer) (meaning I (linked schnorrDecision)) []

-- Along a path of a commitment heard, a coin of the field said and a response heard, the
-- hearing ends with the transcript.
example (claim commitment : S.G) (coin response : S.F) :
    ((protocol S).hearing claim).advance
        [.heard (.plain (ofGroup S commitment)), .coin ⟨fieldTy, rfl⟩ coin,
          .heard (.plain (ofField S response))] =
      some (.done (.tuple [ofGroup S commitment, ofField S coin, ofField S response])) := by
  kernel_rfl

/-- The interaction with a check that gives one Boolean. -/
def protocolAnswering (told : Bool) :=
  interactionOf I start (meaning I linkedHearer)
    (meaning I (.mk schnorrDecision 0 [] [] [(answering told, [])] [])) []

/-- The interaction's decision is one of what the check gives on what the transcript holds. -/
theorem protocol_answering (claim commitment : S.G) (coin response : S.F) :
    ((protocol S).decision claim
        (.tuple [ofGroup S commitment, ofField S coin, ofField S response])).run =
      ((protocolAnswering S (holdsAt S claim commitment coin response)).decision claim
        (.tuple [ofGroup S commitment, ofField S coin, ofField S response])).run := by
  kernel_rfl

-- The decision of that transcript asks nothing. Where the check is true its output is the
-- empty output claim; where it is false it fails.
example (claim commitment : S.G) (coin response : S.F)
    (holds : S.power S.generator response = S.product commitment (S.power claim coin)) :
    ((protocol S).decision claim
      (.tuple [ofGroup S commitment, ofField S coin, ofField S response])).run =
      pure (some (.tuple [])) := by
  rw [protocol_answering, holdsAt_true holds]
  kernel_rfl

example (claim commitment : S.G) (coin response : S.F)
    (fails : S.power S.generator response ≠ S.product commitment (S.power claim coin)) :
    ((protocol S).decision claim
      (.tuple [ofGroup S commitment, ofField S coin, ofField S response])).run = pure none := by
  rw [protocol_answering, holdsAt_false fails]
  kernel_rfl

/-! ## A verifier that stops

A program that stops has no transcript: the strict reading makes the stop a rejection, so no
statement reads it as anything else, and a verifier that stops is sound at that end by a
rejection that the code did not make. Where a statement needs that the hearer does not stop,
it says so of the program (`EndsByVerdict`). -/

section Stops

open OracleSpec OracleComp

/-- The interaction of a verifier that stops at once, over payloads that are their own
answers. -/
def stopped :=
  (interactionOf I start (fun _ _ => exit .stop) (meaning I (linked schnorrDecision)) []).ideal
    (fun _ => Unit) (Payload := fun label => PositionOf I label → AnswerOf I label)
      fun _ payload position => payload position.val

-- It rejects at once.
example (claim : S.G) : ((stopped S).hearing claim).advance [] = some .reject := rfl

end Stops

/-! ## A generic loop, linked

The loop that is written once, with its step a slot, linked at the step that halves a table.
The step's vocabulary has one function, at a static natural: the exponent of the table that
it gives, which is one less than the exponent of the table that it folds. -/

/-- The fold of a table, as the step's vocabulary declares it: from the table of
`2 ^ (m + 1)` items to the table of `2 ^ m`. -/
def fold : FunctionDecl :=
  ⟨key% "table.fold", ⟨1, []⟩, [table ((Size.parameter 0).add (.literal 1))],
    table (.parameter 0), false, false⟩

/-- A position of the table that the fold gives, doubled, and one more, are positions of the
table that it folds. -/
theorem fold_below (naturals : List Nat) (position : Nat)
    (below : position < (Size.two (.parameter 0)).eval naturals []) :
    2 * position + 1 < (Size.two ((Size.parameter 0).add (.literal 1))).eval naturals [] := by
  rw [Size.eval_two, Size.eval_parameter] at below
  rw [Size.eval_two, Size.eval_add, Size.eval_parameter, Size.eval_literal, Nat.pow_succ]
  omega

/-- The interpretation of the step's vocabulary: a table is folded by adding its items in
pairs. -/
def folding (S : Setting) : Interpretation halve.vocabulary where
  checked := rfl
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check rfl
  carrier := carrier S.F S.G
  equal := equal S
  inhabited := (interpretation S).inhabited
  functions :=
    ((.total fun statics (table, ()) => fun position =>
        have below := fold_below statics.values.naturals position.val position.isLt
        S.add (table ⟨2 * position.val, by omega⟩) (table ⟨2 * position.val + 1, below⟩) :
        FunctionMeaning (carrier S.F S.G) fold), ())

/-- The generic loop in hand: its family is the tables, and its step halves one. The step is
given the round's naturals: the rounds done and the rounds after. -/
def halving : Resolved := .mk iterate 0 [tables] [] [(.mk halve 0 [] [] [] [], [])] []

example : halving.checked halve.vocabulary = true := by decide +kernel

-- Two rounds from a table of four: the step is called at the rounds done and the rounds after
-- each round, and with `after` rounds after the round it folds the table of `2 ^ (after + 1)`
-- items to the table of `2 ^ after`.
example (a b c d : S.F) :
    meaning (folding S) halving [2]
        [.sequence #[.primitive key% "field" a, .primitive key% "field" b,
          .primitive key% "field" c, .primitive key% "field" d]] =
      pure (.sequence #[.primitive key% "field" (S.add (S.add a b) (S.add c d))]) := by
  kernel_rfl

-- A table that has not the size that the loop is run at is no value of the step's parameter
-- type: the step's function is given what does not read at its type, and the run ends with
-- a fault. The run was given a value that is not of the definition's parameter type.
example (a b : S.F) :
    exitAt (meaning (folding S) halving [2]
      [.sequence #[.primitive key% "field" a, .primitive key% "field" b]]) = some .fault := by
  kernel_rfl

/-! ## A run closed by the world of a model

The run of all the roles of an interaction still performs what they say in public, the
verifier's coins and each role's samples. The model's world answers all three, so the run of
the protocol is a closed computation of its outcome. -/

section Closed

open OracleSpec OracleComp

variable [SampleableType S.F]

/-- The draws of the setting: field elements are the one primitive coin type. -/
def sampling : Sampling (interpretation S) where
  primitive := fun key isCoin =>
    if field : key = key% "field" then by
      subst field
      exact (inferInstance : SampleableType S.F)
    else if group : key = key% "group" then by
      subst group
      exact absurd isCoin (by decide)
    else absurd isCoin (by
      simp [Vocabulary.coinType, Vocabulary.type?, vocabulary, List.find?,
        Ne.symm field, Ne.symm group])

/-- The model of the setting, with no ideal implementation and no problem. -/
def model : Model vocabulary :=
  ⟨interpretation S, sampling S, [], []⟩

-- What the model answers: what is said in public, the coins and the samples.
example : (model S).provides = [Core.send.key, Core.coin.key, Core.sample.key] := rfl

-- A field element is drawn by the setting's own draw.
example : (sampling S).draw fieldTy rfl = ($ᵗ S.F : ProbComp S.F) := by kernel_rfl

/-- A setting of bits, where every draw computes: the field and the group are the Booleans. -/
def bits : Setting :=
  ⟨Bool, Bool, false, true, xor, and, and, xor, inferInstance, inferInstance⟩

instance : SampleableType bits.F := inferInstanceAs (SampleableType Bool)

-- The run of the prover and the verifier, closed by the model's world: the nonce and the
-- coin are drawn, and the run ends with what each side gives. It is not a stop: every node
-- of the run has its answer.
example (witness : Bool) :
    Execution.observe (model bits).services (joint bits witness) = (do
      let nonce ← $ᵗ Bool
      let coin ← $ᵗ Bool
      pure (Except.ok (outcome bits (true && nonce) coin (xor nonce (coin && witness)),
        outcome bits (true && nonce) coin (xor nonce (coin && witness))))) := by
  kernel_rfl

/-- What the wire holds after a run: the state of the world of the wire. -/
def said {α : Type} (process : ProcessOver (interpretation S) [Core.send.key] α) :
    ProbComp (List (Val (interpretation S).carrier)) :=
  (fun ended => ended.2) <$>
    ((simulateQ (withExits (World.wire (interpretation S)).handler) process).run.run [])

-- The wire holds what was said, in order.
example (commitment : S.G) (response : S.F) :
    said S (confine (interpretation S) [Core.send.key] (do
      let _ : Unit ← perform (sayGroup S commitment)
      let _ : Unit ← perform (sayField S response)
      pure ())) = pure [ofGroup S commitment, ofField S response] := by
  kernel_rfl

-- Without the wire, the same run ends with a fault at the first thing said: the code
-- performs an operation outside the interface that it is kept to.
example (witness : Bool) :
    ((sampling bits).coins.or (sampling bits).samples).run
      (confine (interpretation bits) [Core.coin.key, Core.sample.key] (joint bits witness)) = (do
        let _ ← $ᵗ Bool
        pure (Except.error Ending.fault)) := by
  kernel_rfl

end Closed

end DemonstrandumTests.Semantics.Thread
