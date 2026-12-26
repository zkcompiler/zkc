module

import Demonstrandum.Bridge.Goal.Generated
import DemonstrandumTests.Support.Fixed
import DemonstrandumTests.Support.Sources
import Quod.Datum.Equality

/-!
# The generated programs of a scheme, from its stage and from types

**From types.** The calling conventions of the games follow from what the verifier, the prover and
the relation take and give (`CheckedScheme.GeneratedVerifier.of_types`,
`CheckedScheme.GeneratedVerifier.prover`). Where every premise holds, the two laws give the
conventions that the kernel computes. The reader of the tests (`fixedReader`) reads a deployment as
any two programs, so each premise about types fails alone here, at a scheme that has its verifier
and its prover, and a convention does not follow.

**From the stage.** The three programs that projection gives of a stage (`StagePrograms`) are those
of every scheme whose claim's stage it is. The claim's stage is the last: with another stage after
it a scheme has other programs.
-/

namespace DemonstrandumTests.Bridge.Goal.Generated

open Demonstrandum Quod.Datum
open DemonstrandumTests.Sources (vocabulary challengeLinked)

/-! ## The conventions from types -/

/-- The types of a scheme whose programs are written by hand: those that its verifier takes and
gives, those that its relation takes and gives, and those that its prover takes and gives. -/
structure Types where
  verifies : List Ty := [.bytes, .bool, .bytes]
  decides : Ty := .tuple []
  related : List Ty := [.bool, .nat]
  relates : Ty := .bool
  proves : List Ty := [.bytes, .bool, .nat]
  proof : Ty := .bytes

/-- Code that takes and gives these types: it rejects. -/
def rejecting (takes : List Ty) (gives : Ty) : Resolved :=
  .mk { vocabulary := ⟨[], [], [], []⟩, families := [], interfaces := []
        slots := [], packages := []
        signature := ⟨0, takes, gives, ⟨[], []⟩⟩
        body := .mk [.exit .reject, .branch gives .variant 0 []] 0 } 0 [] [] [] []

namespace Types

variable (types : Types)

/-- The scheme, of a Boolean claim. -/
def scheme : CheckedScheme :=
  fixedScheme vocabulary .bool (rejecting types.related types.relates) [] []

/-- The verifier. -/
def verifier : Resolved := rejecting types.verifies types.decides
/-- The prover. -/
def prover : Resolved := rejecting types.proves types.proof

/-- The registry that reads the deployment of the scheme into the two. -/
def registry : Deployments := fixedDeployments types.verifier types.prover

/-- What the law of the verifier asks of the types at a claim, a proof and a witness: its premises
`takes` and `gives`, the four fields of the relation, and its premises `data` and `valued`. -/
def verified (claim proof witness : GroundTy) : List Bool :=
  let relation := types.scheme.relation
  [decide (parametersAt types.verifier [] = [.bytes, claim, proof]),
    decide (types.verifier.signature.result.eval [] [] [] = .tuple []),
    decide (parametersAt relation [] = [claim, witness]),
    decide (relation.signature.result.eval [] [] [] = .bool),
    GroundTy.isDataAll [claim, witness], claim.hasValue, proof.isData, proof.hasValue]

/-- What the law of the prover asks besides: its premises `takes`, `gives` and `valued`. -/
def proved (claim proof witness : GroundTy) : List Bool :=
  [decide (parametersAt types.prover [] = [.bytes, claim, witness]),
    decide (types.prover.signature.result.eval [] [] [] = proof), witness.hasValue]

/-- Whether the scheme has its verifier and its prover, the convention of the games and that of the
prover. -/
def has : List Bool :=
  [(types.scheme.verifier vocabulary types.registry).isSome,
    (types.scheme.prover vocabulary types.registry).isSome,
    (types.scheme.inputs vocabulary types.registry).isSome,
    (types.scheme.proverInputs vocabulary types.registry).isSome]

end Types

/-- The scheme at the types that are given first. -/
def typed : Types := {}

theorem typed_verifier : typed.scheme.verifier vocabulary typed.registry = some typed.verifier :=
  fixedScheme_verifier vocabulary vocabulary .bool _ _ _ [] [] (by decide +kernel)
    (by decide +kernel)
theorem typed_prover : typed.scheme.prover vocabulary typed.registry = some typed.prover := by
  decide +kernel

/-- **The conventions from types**, at a scheme whose two programs are written by hand. -/
theorem typed_generated : typed.scheme.GeneratedProver vocabulary typed.registry typed.verifier
    typed.prover ⟨.bool, .bytes, .nat⟩ :=
  (CheckedScheme.GeneratedVerifier.of_types rfl typed_verifier rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl
    rfl).prover typed_prover (by decide +kernel) rfl rfl rfl

-- They are those that the kernel computes.
example : typed.scheme.proverInputs vocabulary typed.registry = some ⟨.bool, .bytes, .nat⟩ := by
  decide +kernel
example : (typed.verified .bool .bytes .nat, typed.proved .bool .bytes .nat, typed.has) =
    (List.replicate 8 true, List.replicate 3 true, List.replicate 4 true) := by decide +kernel

/-- A type with no value. -/
def empty : Ty := .bounded (.literal 0)
/-- A type that is no data. -/
def handle : Ty := .handle key% "message" [] []

/-- The types at which one premise of the verifier's law fails, for each in order, with the claim,
the proof and the witness. -/
def unverified : List (Types × GroundTy × GroundTy × GroundTy) := [
  ({ verifies := [.bool, .bytes] }, .bool, .bytes, .nat),
  ({ decides := .bool }, .bool, .bytes, .nat),
  ({ related := [.bool] }, .bool, .bytes, .nat),
  ({ relates := .tuple [] }, .bool, .bytes, .nat),
  ({ related := [.bool, handle] }, .bool, .bytes, .handle key% "message" [] []),
  ({ verifies := [.bytes, empty, .bytes], related := [empty, .nat] }, .bounded 0, .bytes, .nat),
  ({ verifies := [.bytes, .bool, handle] }, .bool, .handle key% "message" [] [], .nat),
  ({ verifies := [.bytes, .bool, empty] }, .bool, .bounded 0, .nat)]

/-- The types at which one premise of the prover's law fails and none of the verifier's. -/
def unproved : List (Types × GroundTy × GroundTy × GroundTy) := [
  ({ proves := [.bytes, .bool, .bool] }, .bool, .bytes, .nat),
  ({ proof := .nat }, .bool, .bytes, .nat),
  ({ related := [.bool, empty], proves := [.bytes, .bool, empty] }, .bool, .bytes, .bounded 0)]

-- Of the first types each lacks its own premise, and the scheme has its programs and no convention.
example : unverified.map (fun (types, asked) => types.verified asked.1 asked.2.1 asked.2.2) =
      (List.range 8).map (fun lacked => (List.range 8).map (· != lacked)) ∧
    unverified.map (·.1.has) = List.replicate 8 [true, true, false, false] := by decide +kernel
-- Of the others each has all those and lacks its own of the prover's, and has no convention of the
-- prover.
example : unproved.map (fun (types, asked) => types.verified asked.1 asked.2.1 asked.2.2) =
      List.replicate 3 (List.replicate 8 true) ∧
    unproved.map (fun (types, asked) => types.proved asked.1 asked.2.1 asked.2.2) =
      (List.range 3).map (fun lacked => (List.range 3).map (· != lacked)) ∧
    unproved.map (·.1.has) = List.replicate 3 [true, true, true, false] := by decide +kernel

/-! ## The programs of a stage -/

/-- The three programs that projection gives of the challenge. -/
def hearer : Resolved := (challengeLinked.hearer? vocabulary).get (by decide +kernel)
@[inherit_doc hearer]
def decision : Resolved := (challengeLinked.roleProgram? vocabulary .decide).get (by decide +kernel)
@[inherit_doc hearer]
def speaker : Resolved :=
  (challengeLinked.roleProgram? vocabulary (.live [0])).get (by decide +kernel)

theorem stagePrograms : StagePrograms vocabulary challengeLinked hearer decision speaker :=
  ⟨(Option.some_get _).symm, (Option.some_get _).symm, (Option.some_get _).symm⟩

/-- A scheme with these stages. -/
def staged (stages : List ResolvedDescription) : CheckedScheme := { typed.scheme with stages }

-- They are the programs of a scheme whose claim's stage is the challenge, alone or after another.
example (stages : List ResolvedDescription)
    (last : (staged stages).claimStage = some challengeLinked) :
    (staged stages).hearer vocabulary = some hearer ∧
      (staged stages).decision vocabulary = some decision ∧
      (staged stages).speaker vocabulary = some speaker :=
  ⟨stagePrograms.scheme_hearer last, stagePrograms.scheme_decision last,
    stagePrograms.scheme_speaker last⟩
example : [[challengeLinked], [silentStage vocabulary 0 .bool, challengeLinked]].map
    (fun stages => (staged stages).speaker vocabulary) = [some speaker, some speaker] := by
  decide +kernel
-- The control: with a stage after it, the programs are those of that one.
example : let after := staged [challengeLinked, silentStage vocabulary 0 .bool]
    after.hearer vocabulary ≠ some hearer ∧ after.decision vocabulary ≠ some decision ∧
      after.speaker vocabulary ≠ some speaker := by
  decide +kernel

end DemonstrandumTests.Bridge.Goal.Generated
