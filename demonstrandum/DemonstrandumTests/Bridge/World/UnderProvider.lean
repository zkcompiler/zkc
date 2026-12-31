module

public import Demonstrandum.Bridge.World.Safety
import Demonstrandum.Bridge.World.Total
import Demonstrandum.Bridge.World.Coverage
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Kinds
import QuodTests.Datum.Check.Provider

/-!
# A verifier under a provider, covered by a model

A verifier of a tag, a claim and a proof runs a stage under the provider of
`QuodTests.Datum.Check.Provider`: it receives two handles that the provider makes, asks the
second through the provider, and accepts where the answer is true. It makes handles, so the
law of a handle's origin does not reach it; its operations hold no query of a kind, so it asks
the world's table at no name, and it reads the table rightly (`Execution.readsRightly`). A model
whose world answers no operation of its own runs it, and no run of it at any state of the
world ends with a fault, so its typed run is its run; it cannot stop, so it is total at the
model.

The control is code under the same provider that asks the world's table, through a query of
the kind among its operations, at a handle that the provider made. It is code that the model
runs, but it makes handles and its operations hold a query of a kind, so it does not read the
table rightly, and from the empty table its run ends with a fault.
-/

namespace DemonstrandumTests.Bridge.World.UnderProvider

open Demonstrandum Quod.Datum OracleComp
open DemonstrandumTests.Kinds QuodTests.Datum.Check.Provider

/-- The stage under the provider, from the count 0 and the table that holds false at 0 and true
at 1: the two handles that it received, the answer at the second, and the provider's last
state. -/
def stage : List Statement := [
  .compute .nat (.natural (.literal 0)),
  .compute .bool (.boolean false),
  .compute .bool (.boolean true),
  .compute table (.tuple [1, 0]),
  .compute counterState (.tuple [3, 0]),
  .run received receiveTwice 0 [] [] 0,
  .compute (.tuple [flagHandle, flagHandle, .bool]) (.project 0 0)]

/-- A verifier of a tag, a claim and a proof that runs the stage under the provider and accepts
where the answer at the second handle is true. -/
def checking : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := [counter.signature]
  signature := ⟨0, [.bytes, .bool, .bool], .tuple [], ⟨[], []⟩⟩
  body := .mk (stage ++ [
    .compute .bool (.project 0 2),
    .branch (.tuple []) .boolean 0 [
      .mk [.exit .reject, .compute (.tuple []) (.tuple [])] 0,
      .mk [.compute (.tuple []) (.tuple [])] 0]]) 0

/-- Code under the provider that asks the world's table at the second handle that the provider
made. -/
def leaking : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := [counter.signature]
  signature := ⟨0, [], .bool, ⟨[.ofKind flag.key .query], []⟩⟩
  body := .mk (stage ++ [
    .compute flagHandle (.project 0 1),
    .compute (.tuple []) (.tuple []),
    .op .bool (.ofKind flag.key .query) noStatics [1, 0]]) 0

def checkingInHand : Resolved := .mk checking 0 [] [] [] [(counterInHand, [])]

/-- The control in hand: it asks the world's table at a name that it made. -/
public def leakingInHand : Resolved := .mk leaking 0 [] [] [] [(counterInHand, [])]

/-- The vocabulary has no primitive type, so nothing is drawn. -/
noncomputable def sampling : Sampling counting where
  primitive := fun _ isCoin => absurd isCoin (by
    simp [Vocabulary.coinType, Vocabulary.type?, vocabulary])

/-- The model: no ideal implementation of its own and no problem. -/
noncomputable def model : Model vocabulary := ⟨counting, sampling, [], []⟩

/-! ## The verifier -/

-- It makes handles, and its operations hold no query of a kind: it reads the table rightly.
example : checkingInHand.makesNoHandle = false := by decide +kernel
example : Execution.readsRightly checkingInHand = true := by decide +kernel

-- It is code that the model runs, and the check of totality admits it.
example : model.runsCode false [] checkingInHand = true := by decide +kernel
example : checkingInHand.stopFree = true := by decide +kernel

/-- The values of a tag, a claim and a proof. -/
def given (tag : ByteArray) (claim proof : Bool) : List (Val carrier) :=
  encodeAll carrier [.bytes, .bool, .bool] (tag, claim, proof, ())

-- From the start of the world, it accepts.
example (tag : ByteArray) (claim proof : Bool) :
    (model.runs checkingInHand [] (given tag claim proof)).run' model.world.initial =
      pure (.ok (.tuple [])) := by
  kernel_rfl

/-- **The verifier under the provider does not fault**: at the values of a tag, a claim and a
proof, from any state of the world. -/
theorem checking_safe (tag : ByteArray) (claim proof : Bool) (initial final : model.world.State) :
    (.error .fault, final) ∉ support ((model.runs checkingInHand [] (given tag claim proof)).run
      initial) :=
  model.runs_no_fault initial false checkingInHand (by decide +kernel) (by decide +kernel) [] _ rfl
    (readsAll_encodeAll _ _ _) (anyHoldsHandle_encodeAll _ _ rfl _) (by decide +kernel) final

-- Every game reads what code gives at its type. At the verifier's type its typed run is its run,
-- from any state of the world. At another type its value does not read, and the run ends with a
-- fault.
example (tag : ByteArray) (claim proof : Bool) :
    Except.map (encode carrier (.tuple [])) <$>
        model.runsAt checkingInHand [] (given tag claim proof) (.tuple []) =
      model.runs checkingInHand [] (given tag claim proof) :=
  model.runsAt_of_runsCode (statement := false) (by decide +kernel) (by decide +kernel) _
    (readsAll_encodeAll _ _ _) (anyHoldsHandle_encodeAll _ _ rfl _)
example (tag : ByteArray) (claim proof : Bool) :
    (model.runsAt checkingInHand [] (given tag claim proof) .bool).run' model.world.initial =
      pure (.error .fault) := by
  kernel_rfl

/-- **The verifier under the provider is total** at the model. -/
theorem checking_total : model.total checkingInHand [] .bool .bool :=
  model.total_of_stopFree checkingInHand [] .bool .bool (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl rfl rfl (by decide +kernel)

/-! ## The control -/

-- It makes handles and its operations hold a query of a kind, and it is code that the model runs.
example : leakingInHand.makesNoHandle = false := by decide +kernel
example : model.runsCode false [] leakingInHand = true := by decide +kernel

/-- **The control does not read the world's table rightly.** -/
public theorem leaking_reads : Execution.readsRightly leakingInHand = false := by decide +kernel

-- Code that makes no handle reads the table rightly, whatever its operations: the code under
-- the relay asks a query of the kind outward.
example : askerInHand.makesNoHandle = true ∧ Execution.readsRightly askerInHand = true := by
  decide +kernel

/-- From the empty table, the query at the handle that the provider made has no message to read:
the run ends with a fault. -/
theorem leaking_faults :
    (model.runs leakingInHand [] []).run' model.world.initial = pure (.error .fault) := by
  kernel_rfl

end DemonstrandumTests.Bridge.World.UnderProvider
