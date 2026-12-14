module

public import Demonstrandum.Statement.Scheme

/-!
# A scheme of code written by hand

The tests of statements over code written by hand state their goals at a checked scheme whose
one stage is a protocol of the public verifier alone, which says nothing and decides nothing,
and whose deployment gives the verifier and the prover written by hand whatever the stage's
programs are. Such a deployment wraps nothing: a scheme of a release is deployed by one that
does (the direct deployment, the line's).
-/

namespace DemonstrandumTests

open Demonstrandum Quod.Datum

@[expose] public section

/-- A deployment that gives the verifier and the prover written by hand. -/
def fixedDeployment (verify prove : Resolved) : Deployment where
  verifier := fun _ _ _ _ => some verify
  prover := fun _ _ _ => some prove
  kinds := []
  decodes := fun _ => false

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

/-- A scheme of code written by hand: the silent stage at the claim, the relation, the
verifier and the prover written by hand, the naturals and the goals. -/
def fixedScheme (vocabulary : Vocabulary) (claim : Ty) (verify prove relation : Resolved)
    (naturals : List Nat) (goals : List (Goal Resolved)) : CheckedScheme :=
  ⟨[silentStage vocabulary naturals.length claim], relation, fixedDeployment verify prove,
    naturals, goals⟩

/-- The verifier of a scheme of code written by hand is the verifier written by hand, where
projection gives the silent stage a hearer and a decision. The equation is by unfolding, so
that no equation of two pieces of code is computed. -/
theorem fixedScheme_verifier (v vocabulary : Vocabulary) (claim : Ty)
    (verify prove relation : Resolved) (naturals : List Nat) (goals : List (Goal Resolved))
    (heard : ((fixedScheme vocabulary claim verify prove relation naturals goals).hearer
      v).isSome = true)
    (decided : ((fixedScheme vocabulary claim verify prove relation naturals goals).decision
      v).isSome = true) :
    (fixedScheme vocabulary claim verify prove relation naturals goals).verifier v =
      some verify := by
  obtain ⟨hearer, heard⟩ := Option.isSome_iff_exists.mp heard
  obtain ⟨decision, decided⟩ := Option.isSome_iff_exists.mp decided
  unfold CheckedScheme.verifier
  rw [heard, decided]
  rfl

end

end DemonstrandumTests
