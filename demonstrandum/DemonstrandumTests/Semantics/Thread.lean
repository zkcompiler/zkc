module

import Demonstrandum.Semantics.Spec.Run
import Demonstrandum.Semantics.Spec.Exits
import Demonstrandum.Security.Spec.Verifier
import DemonstrandumTests.KernelRfl
import QuodTests.Datum.Thread

/-! The smallest protocol from its description to its run. Projection gives the description
of a three-move protocol a program for each role and a decision. The meaning of each, at an
interpretation of the vocabulary over any field and any group, is the process that a reader
would write by hand over the same operations; and the run of the two programs is the one
process of both roles, in which the verifier has heard what the prover said. Nothing here is
proved by reasoning about the protocol: each equation is computed, by the elaborator's
reflexivity for a meaning and by the kernel's for the run. -/

namespace DemonstrandumTests.Semantics.Thread

open Demonstrandum Quod.Datum
open QuodTests.Datum.Thread (vocabulary function field group schnorr check iterate halve tables
  verifierProgram schnorrDecision)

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
  same : G → G → Bool

/-- The carriers, by key. -/
def carrier (F G : Type) : Carriers := fun key =>
  if key = key% "field" then F else if key = key% "group" then G else Unit

/-- The interpretation of the thread's vocabulary in a setting: a meaning for each of its
functions, in its order. -/
def interpretation (S : Setting) : Interpretation vocabulary where
  carrier := carrier S.F S.G
  inhabited := fun key => by
    unfold carrier
    split
    · exact ⟨S.zero⟩
    · split
      · exact ⟨S.generator⟩
      · exact ⟨()⟩
  functions :=
    ((fun _ (left, right, ()) => S.add left right :
        FunctionMeaning (carrier S.F S.G) (function key% "field.add" [field, field] field)),
     (fun _ (left, right, ()) => S.mul left right :
        FunctionMeaning (carrier S.F S.G) (function key% "field.mul" [field, field] field)),
     (fun _ (left, right, ()) => S.same left right :
        FunctionMeaning (carrier S.F S.G) (function key% "group.eq" [group, group] .bool)),
     (fun _ (base, exponent, ()) => S.power base exponent :
        FunctionMeaning (carrier S.F S.G) (function key% "group.exp" [group, field] group)),
     (fun _ () => S.generator :
        FunctionMeaning (carrier S.F S.G) (function key% "group.generator" [] group)),
     (fun _ (left, right, ()) => S.product left right :
        FunctionMeaning (carrier S.F S.G) (function key% "group.mul" [group, group] group)), ())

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

/-- The meaning of the program that projection gives a set of roles, with the prover at the
address 0 and the verifier at 1. -/
def programOf (roles : List Nat) (values : List (Val (I).carrier)) :
    Except ProjectError (Process I (Val (I).carrier)) :=
  (project schnorr roles).map fun program => meaning I (linked program) [0, 1] values

-- The prover's program, of the claim and the witness, is the prover.
example (claim : S.G) (witness : S.F) :
    programOf S [0] [ofGroup S claim, ofField S witness] = .ok (prover S witness) := rfl

-- The verifier's program, of the claim and its empty witness, is the verifier.
example (claim : S.G) :
    programOf S [1] [ofGroup S claim, .tuple []] = .ok (verifier S) := rfl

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
      pure (.bool (S.same (S.power S.generator response)
        (S.product commitment (S.power claim coin)))) := rfl

/-- The meaning of the decision that projection gives, of the claim and a transcript. -/
def decisionOf (claim commitment : S.G) (coin response : S.F) :
    Except ProjectError (Process I (Val (I).carrier)) :=
  (decision schnorr).map fun code => meaning I (linked code) []
    [ofGroup S claim, .tuple [ofGroup S commitment, ofField S coin, ofField S response]]

-- The decision is the check on what the transcript holds: where the check is true the
-- decision ends with no value to give, and where it is false with a rejection.
example (S : Setting) (claim commitment : S.G) (coin response : S.F) :
    decisionOf { S with same := fun _ _ => true } claim commitment coin response =
      .ok (pure (.tuple [])) := rfl

example (S : Setting) (claim commitment : S.G) (coin response : S.F) :
    (decisionOf { S with same := fun _ _ => false } claim commitment coin response).map exitAt =
      .ok (some .reject) := rfl

/-! ## The protocol as the theory's subject

The interaction at names of the verifier's program and the decision: what the theory's
routes start from. The protocol has no oracle message, so everything is heard in plain. -/

/-- The interaction of the protocol, with the prover at the address 0 and the verifier at 1,
and the verifier's empty witness. -/
def protocol :=
  interactionOf I (meaning I (linked verifierProgram)) (meaning I (linked schnorrDecision))
    [] [0, 1] (.tuple [])

-- Along a path of a commitment heard, a coin of the field said and a response heard, the
-- hearing ends with what the verifier's program gives.
example (claim commitment : S.G) (coin response : S.F) :
    ((protocol S).hearing (ofGroup S claim)).advance
        [.heard (.plain (ofGroup S commitment)), .coin ⟨fieldTy, rfl⟩ coin,
          .heard (.plain (ofField S response))] =
      some (.done (some (outcome S commitment coin response))) := by kernel_rfl

-- The decision of that view asks nothing. Where the check is true its output is the empty
-- output claim; where it is false it rejects.
example (S : Setting) (claim commitment : S.G) (coin response : S.F) :
    ((protocol { S with same := fun _ _ => true }).decision (.primitive key% "group" claim)
      (some (.tuple [.tuple [.primitive key% "group" commitment, .primitive key% "field" coin,
        .primitive key% "field" response], .tuple [], .tuple [.tuple []]]))).run =
      pure (some (some (.tuple []))) := by kernel_rfl

example (S : Setting) (claim commitment : S.G) (coin response : S.F) :
    ((protocol { S with same := fun _ _ => false }).decision (.primitive key% "group" claim)
      (some (.tuple [.tuple [.primitive key% "group" commitment, .primitive key% "field" coin,
        .primitive key% "field" response], .tuple [], .tuple [.tuple []]]))).run =
      pure none := by kernel_rfl

-- A claim that holds a handle: the hearing ends with no view, and the decision of any view
-- has no output. A handle that comes with a claim is not carried.
example : (protocol S).hearing (.handle key% "word" [] [] 0) = .done none := rfl
example (view : Val (I).carrier) :
    ((protocol S).decision (.tuple [.handle key% "word" [] [] 0]) (some view)).run =
      pure (some none) := rfl

/-! ## A generic loop, linked

The loop that is written once, with its step a slot, linked at the step that halves a table.
The step's vocabulary has one function, at a static natural: the size of the table that it
folds. -/

/-- The fold of a table, as the step's vocabulary declares it. -/
def fold : FunctionDecl :=
  ⟨key% "table.fold", ⟨1, []⟩, [.sequence field (.parameter 0)],
    .sequence field (.div (.parameter 0) (.literal 2)), false, false⟩

/-- The interpretation of the step's vocabulary: a table is folded by adding its items in
pairs. -/
def folding (S : Setting) : Interpretation halve.vocabulary where
  carrier := carrier S.F S.G
  inhabited := (interpretation S).inhabited
  functions :=
    ((fun statics (table, ()) => fun position =>
        have below : position.val < statics.naturals.getD 0 0 / 2 := position.isLt
        S.add (table ⟨2 * position.val, show _ < statics.naturals.getD 0 0 by omega⟩)
          (table ⟨2 * position.val + 1, show _ < statics.naturals.getD 0 0 by omega⟩) :
        FunctionMeaning (carrier S.F S.G) fold), ())

/-- The generic loop in hand: its family is the tables, and its step halves one. The step is
given the loop's naturals: the size, and the round. -/
def halving : Resolved := .mk iterate 0 [tables] [] [(.mk halve 0 [] [] [] [], [])] []

-- Two rounds from a table of four: the step is called at the size and at each round, folds
-- at the size of the table of that round, and its result is recast to the type of the next.
example (a b c d : S.F) :
    meaning (folding S) halving [4, 2]
        [.sequence #[.primitive key% "field" a, .primitive key% "field" b,
          .primitive key% "field" c, .primitive key% "field" d]] =
      pure (.sequence #[.primitive key% "field" (S.add (S.add a b) (S.add c d))]) := by
  kernel_rfl

-- A table that has not the size that the loop is run at is no value of the step's parameter
-- type: the step's function has no value, and the run stops.
example (a b : S.F) :
    exitAt (meaning (folding S) halving [4, 2]
      [.sequence #[.primitive key% "field" a, .primitive key% "field" b]]) = some .stop := by
  kernel_rfl

end DemonstrandumTests.Semantics.Thread
