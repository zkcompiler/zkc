module

public import Demonstrandum.Statement.Scheme
public import Demonstrandum.Statement.Ownership

/-!
# A scheme of code written by hand

The tests of statements over code written by hand state their goals at a checked scheme whose
one stage is a protocol of the public verifier alone, which says nothing and decides nothing,
deployed by the deployment of the tests, and at the registry of an assembly whose units supply
the reader of the tests (the unit of the tests, `fixedUnit`, which declares nothing), which
reads that deployment into the verifier and the prover written by hand whatever the stage's
programs are. The deployment of the tests is the line at the purpose of the tests with seeds of
no slot: the stage draws no coin, so the line gives it none, and the purpose is what tells the
deployment apart from every other deployment of a verifier. The statement layer's readers,
which are first in every assembly's registry, do not read the line, and the reader of the line
that the line's unit supplies reads a line only at the width and the capacity of the unit's own
seed, which in no library of the tests is a seed of no slot of no byte. Such a reader wraps
nothing, and it is named in every statement made at it: a scheme of a release is stated at a
registry whose readers do (the statement layer's, the line's unit's).
-/

namespace DemonstrandumTests

open Demonstrandum Quod.Datum

@[expose] public section

/-- The purpose of the deployment of the tests: the bytes of `fixed`. -/
def fixedPurpose : List UInt8 := [0x66, 0x69, 0x78, 0x65, 0x64]

/-- The deployment of the tests: the line at the purpose of the tests, with seeds of no slot of
no byte, so that no coin is drawn; no provider. -/
def fixedDeployment : Deployment := { coins := .line fixedPurpose ⟨0, 0, 0⟩ }

/-- The reader of the tests: it reads the deployment of the tests into the verifier and the prover
written by hand, at every context, and decodes no coin. -/
def fixedReader (verify prove : Resolved) : DeploymentReader where
  reads := (· == fixedDeployment)
  verifier := fun _ _ _ _ _ _ => some verify
  prover := fun _ _ _ _ _ _ => some prove
  decodes := fun _ _ _ => false

/-- The name of the unit of the tests. -/
def fixedUnitName : UnitName := ⟨key% "fixed", 1⟩

/-- The unit of the tests: it declares nothing and supplies the reader of the tests. -/
def fixedUnit (carrier : Carriers) (verify prove : Resolved) : UnitSpec carrier where
  declarations := ⟨fixedUnitName, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩
  functions := ()
  deploymentReaders := [fixedReader verify prove]

/-- The registry of an assembly whose units supply the reader of the tests and no other: the
statement layer's readers and the reader of the tests. -/
def fixedDeployments (verify prove : Resolved) : Deployments :=
  .ofReaders [fixedReader verify prove]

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
deployment of the tests, the naturals and the goals. Its verifier and prover written by hand
are those of the reader of the tests (`fixedReader`). -/
def fixedScheme (vocabulary : Vocabulary) (claim : Ty) (relation : Resolved)
    (naturals : List Nat) (goals : List (Goal Resolved)) : CheckedScheme :=
  ⟨[silentStage vocabulary naturals.length claim], relation, fixedDeployment, naturals, goals⟩

/-- The verifier of a scheme of code written by hand, at the registry of the tests, is the
verifier written by hand, where projection gives the silent stage a hearer and a decision. The
equation is by unfolding, so that no equation of two pieces of code is computed. -/
theorem fixedScheme_verifier (v vocabulary : Vocabulary) (claim : Ty)
    (verify prove relation : Resolved) (naturals : List Nat) (goals : List (Goal Resolved))
    (heard : ((fixedScheme vocabulary claim relation naturals goals).hearer v).isSome = true)
    (decided : ((fixedScheme vocabulary claim relation naturals goals).decision
      v).isSome = true) :
    (fixedScheme vocabulary claim relation naturals goals).verifier v
      (fixedDeployments verify prove) = some verify := by
  obtain ⟨hearer, heard⟩ := Option.isSome_iff_exists.mp heard
  obtain ⟨decision, decided⟩ := Option.isSome_iff_exists.mp decided
  unfold CheckedScheme.verifier
  rw [heard, decided]
  rfl

end

end DemonstrandumTests
