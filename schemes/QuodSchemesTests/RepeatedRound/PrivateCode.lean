module

import QuodSchemesTests.RepeatedRound.Programs
import QuodSchemesTests.Support.PrivateCode

/-! The published verifier of the repeated round over the line, and the private code of its prover
(`QuodSchemesTests.Unmoved`).

The scheme is changed below its protocol too. In the round that the protocol calls, the prover
computes the value in a step, in a branch of its own, or in a definition that the prover alone calls
and that comes before the check in the slots of the round. And the loop of the protocol carries the
value from round to round for the prover. The verifier is the published one of each. -/

namespace QuodSchemesTests.RepeatedRound.PrivateCode

open Quod.Datum Demonstrandum QuodSchemesTests.RepeatedRound.Programs QuodSchemes.RepeatedRound
open QuodSchemes.RepeatedRound.Protocol (challenge unit)

theorem unmoved : Unmoved (scheme 2 3) vocabulary assembly.deployments verifier prover := by
  decide +kernel

/-! ## In the round, and in the loop -/

/-- The scheme with another round: a body over definitions that fill its slots. -/
def withRound (fillers : List Resolved) (body : Protocol) : CheckedScheme :=
  let round := { Round.description with
    vocabulary := noted Round.description.vocabulary, slots := fillers.map (·.signature), body }
  { scheme 2 3 with stages := [.mk Repeated.description 0 [] [] [(holds.linked, [])] []
      [(.mk round 0 [] [] (fillers.map (·, [])) [] [], [])]] }

/-- A step of the round in which the prover computes the value. -/
def inStep : CheckedScheme :=
  withRound [passes.linked] <| .mk [.own 0 newNote, .send 0 (challenge 0) 2, .coin 1 (challenge 0),
    .shared (.call .bool 0 [.parameter 0] [5, 1, 0]), .shared (.compute unit (.tuple []))] [1, 0, 0]

/-- A branch of the prover in the round, each arm of which computes the value. -/
def inBranch : CheckedScheme :=
  let arm := Protocol.mk [.own 0 newNote] [0]
  withRound [passes.linked] <| .mk [.own 0 (.compute .bool (.boolean true)),
    .branch (.roles [0]) .boolean 0 [⟨.roles [0], .primitive noteType.key⟩] [arm, arm],
    .send 0 (challenge 0) 3, .coin 1 (challenge 0),
    .shared (.call .bool 0 [.parameter 0] [6, 1, 0]), .shared (.compute unit (.tuple []))] [1, 0, 0]

/-- A definition that computes the value. -/
def noting : Resolved :=
  .mk { vocabulary := noted ⟨[], [], [], []⟩
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [], .primitive noteType.key, ⟨[], []⟩⟩
        body := .mk [.compute (.primitive noteType.key) (.function note.key ⟨[], []⟩ [])] 0 }
    0 [] [] [] []

/-- The definition in the first slot of the round, before the check: the prover alone calls it. -/
def inSlot : CheckedScheme :=
  withRound [noting, passes.linked] <| .mk [.own 0 (.call (.primitive noteType.key) 0 [] []),
    .send 0 (challenge 0) 2, .coin 1 (challenge 0),
    .shared (.call .bool 1 [.parameter 0] [5, 1, 0]), .shared (.compute unit (.tuple []))] [1, 0, 0]

/-- The value computed before the loop, which carries it for the prover beside the claim. -/
def inLoop : CheckedScheme :=
  { scheme 2 3 with stages := [.mk { Repeated.description with
      vocabulary := noted Repeated.description.vocabulary
      body := .mk [
        .own 0 newNote,
        .loop (.parameter 0)
          [⟨.everyone, .bool, 3⟩, ⟨.roles [0], .primitive noteType.key, 0⟩] []
          (.mk [.invoke 0 [.parameter 1] [0, 1] 1 [4, 3] .bool [unit, unit]
            (.tuple [challenge 1, challenge 1])] [2, 4]),
        .tell 0 [] [2], .shared (.compute unit (.tuple []))] [0, 0, 0] }
      0 [] [] [(holds.linked, [])] [] [(Round.linked, [])]] }

theorem unmoved_below : ∀ mine ∈ [inStep, inBranch, inSlot, inLoop],
    OfProver mine (noted vocabulary) assembly.deployments verifier prover := by
  decide +kernel

end QuodSchemesTests.RepeatedRound.PrivateCode
