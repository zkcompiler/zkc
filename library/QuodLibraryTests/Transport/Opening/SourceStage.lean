module

public import QuodLibraryTests.Transport.Opening.Bounds
public import DemonstrandumTests.Support.KernelRfl

/-! A checked source of one stage of the kind of vectors. In `protocol`, the speaker sends a vector
of three as an oracle message of the kind (`speaker`), the public verifier draws a position below
three (`receiver`), and the check `twice` is told the handle and the position; `twice` asks the
kind's `query` twice at them. The linked description `linked` checks (`checked`), its decision is
the one that projection gives (`decision`, `projected`), and at the price of one at each `query`
its decision costs more than one query (`two_are_needed`). The reader of heard values at the
profile 0 is `reader`. -/

@[expose] public section

/-! ## A checked source with one vector, one draw and two queries -/

namespace QuodLibraryTests.Commitment.Premises.SourceStage

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibraryTests.VectorStage (vectorHandle vectorAt transcriptAt)

/-- A value of the stage's interpretation. -/
abbrev V := Val J.carrier
/-- The type of a position: a natural below three. -/
abbrev position : Ty := .bounded (.literal 3)
/-- The key of the `query` of the stage's kind. -/
abbrev query : OperationKey := .ofKind Tag .query
/-- The role that speaks: not of the public verifier, it starts with a vector of three, ends with
the empty tuple, has no operation of its own, announces the `send` of the kind and tells no role. -/
def speaker : Role :=
  ⟨false, vectorAt 3, Core.unit, ⟨[], []⟩, [.fixed (.ofKind Tag .send)], []⟩

/-- The role of the public verifier: it starts and ends with the empty tuple, has no operation of
its own, announces the coin and tells no role. -/
def receiver : Role := ⟨true, Core.unit, Core.unit, ⟨[], []⟩, [Core.coin.key], []⟩

/-- The check: at a handle of the kind and a position, it asks the kind's `query` twice at them
and gives whether the second answer equals itself. -/
def twice : Def where
  vocabulary := jointAt 3
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [vectorHandle,position], .bool, ⟨[query], []⟩⟩
  body := .mk [
    .op .nat query ⟨[], []⟩ [1,0],
    .op .nat query ⟨[], []⟩ [2,1],
    .compute .bool (.function Core.dataEq.key ⟨[], [.nat]⟩ [0,0])] 0

/-- The description of the stage: the speaker sends its vector as an oracle message of the kind,
the public verifier draws a position, and the check `twice` is told the handle and the position.
The claim and the output are the empty tuple, the transcript is the handle and the position, and
the decision may ask the kind's `query`. -/
def protocol : Description where
  vocabulary := jointAt 3
  families := []
  interfaces := []
  slots := [twice.signature]
  packages := []
  protocols := []
  signature := { naturals := 0, roles := [speaker, receiver], claim := Core.unit,
                 output := Core.unit,
                 transcript := transcriptAt 3, decisionInterface := ⟨[query], []⟩ }
  body := .mk [
    .sendOracle 0 Tag ⟨[], []⟩ 1,
    .coin 1 position,
    .tell 0 [] [1,0],
    .shared (.compute Core.unit (.tuple []))] [0,0,0]

/-- The linked description of `protocol`, with `twice` in its one slot. -/
def linked : ResolvedDescription := .mk protocol 0 [] [] [(.mk twice 0 [] [] [] [], [])] [] []

/-- The linked description checks at the vocabulary of the stage. -/
theorem checked : linked.checked (jointAt 3) = true := by decide +kernel
/-- The decision of the linked description, as projection gives it. -/
def decision := (linked.program? (jointAt 3) .decide).get (by decide +kernel)
/-- The projection of the linked description's decision is `decision`. -/
theorem projected : linked.program? (jointAt 3) .decide = some decision := by kernel_rfl

/-- The reader of heard values at the profile 0. -/
abbrev reader := heardChunk J 0
/-- At the price of one `query` at every operation, the cost of `decision` in queries is more than
one. -/
theorem two_are_needed :
    let price : Performing := fun _ _ => Cost.one (.operation query)
    ¬costIn decision price [] (.operation query) ≤ 1 := by decide +kernel

end QuodLibraryTests.Commitment.Premises.SourceStage

end
