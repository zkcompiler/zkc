module

public import Demonstrandum.Statement.Scheme

/-!
# A scheme of code written by hand

The tests of statements over code written by hand state their goals at a checked scheme whose one
stage is a protocol of the public verifier alone, which says nothing and decides nothing, and at a
deployment that makes the verifier and the prover written by hand, whatever the stage's programs are
(`fixedDeployment`). It draws no coin and commits to nothing. Such a deployment wraps nothing, and
every statement made at it names it: a scheme of a release is stated at a deployment that wraps the
programs of its stage.
-/

namespace DemonstrandumTests

open Demonstrandum Quod.Datum

@[expose] public section

/-- The deployment of the tests: it makes the verifier and the prover written by hand, of any
programs and at every context, and draws no coin. -/
def fixedDeployment (verify prove : Resolved) : Deployment where
  verifier _ _ := some verify
  prover _ _ _ _ := some prove
  capacity := some 0
  decodes _ _ := false

/-- A protocol of the public verifier alone, at `naturals` naturals and a claim: it says
nothing, and its output, its transcript and its result are the empty tuple. -/
def silent (vocabulary : Vocabulary) (naturals : Nat) (claim : Ty) : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  protocols := []
  signature := ⟨naturals, [⟨true, .tuple [], .tuple [], ⟨[], []⟩, [], []⟩], claim, .tuple [],
    .tuple [], ⟨[], []⟩⟩
  body := .mk [.shared (.compute (.tuple []) (.tuple []))] [0, 0]

/-- The silent protocol, linked. -/
def silentStage (vocabulary : Vocabulary) (naturals : Nat) (claim : Ty) : ResolvedDescription :=
  .mk (silent vocabulary naturals claim) 0 [] [] [] [] []

/-- A scheme of code written by hand: the silent stage at the claim, the relation, the naturals and
the goals. Its verifier and prover are those of the deployment of the tests (`fixedDeployment`). -/
def fixedScheme (vocabulary : Vocabulary) (claim : Ty) (relation : Resolved)
    (naturals : List Nat) (goals : List (Goal Resolved)) : CheckedScheme :=
  ⟨[silentStage vocabulary naturals.length claim], relation, naturals, goals⟩

/-- The verifier of a scheme of code written by hand, at the deployment of the tests, is the
verifier written by hand, where projection gives the silent stage a hearer and a decision. The
equation is by unfolding, so that no equation of two pieces of code is computed. -/
theorem fixedScheme_verifier (v vocabulary : Vocabulary) (claim : Ty)
    (verify prove relation : Resolved) (naturals : List Nat) (goals : List (Goal Resolved))
    (heard : ((fixedScheme vocabulary claim relation naturals goals).hearer v).isSome = true)
    (decided : ((fixedScheme vocabulary claim relation naturals goals).decision
      v).isSome = true) :
    (fixedScheme vocabulary claim relation naturals goals).verifier v
      (fixedDeployment verify prove) = some verify := by
  obtain ⟨hearer, heard⟩ := Option.isSome_iff_exists.mp heard
  obtain ⟨decision, decided⟩ := Option.isSome_iff_exists.mp decided
  unfold CheckedScheme.verifier
  rw [heard, decided]
  rfl

end

end DemonstrandumTests
