module

public import QuodLibraryTests.Transport.Opening.Typed
public import QuodLibraryTests.Transport.Opening.Stage
public import QuodLibraryTests.Transport.Opening.SourceStage
public import DemonstrandumTests.Support.KernelRfl

/-! The schemes of the one stage of the tests, what their verifiers are given, and the caches at
which a run of one is computed. At every submission, `ok` holds exactly where a witness is related
to the claim by `relation` (`related`), and the relation gives false at the vector of zeros
(`other_witness`). The schemes `usingTree` and `usingClear` are of the one stage and this relation,
with soundness at the error at the tree (`treeError`) and at zero. A proof is submitted with the
empty tag (`give`). The cache `fixedLine` holds every cell of the line's hash, and the cache
`hashes` every query of the tree's hashes, so a run from the two draws nothing. -/

@[expose] public section

/-! ## The one-stage schemes -/

namespace QuodLibraryTests.Commitment.Premises.Finite

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibraryTests.VectorStage (vectorAt)

/-- The relation: of the empty tuple and a vector of three, whether the vector is 5, 9, 4. -/
def relation : Resolved :=
  .mk { vocabulary := jointAt 3
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit, vectorAt 3], .bool, ⟨[], []⟩⟩
        body := .mk [
          .compute .nat (.natural (.literal 5)),
          .compute .nat (.natural (.literal 9)),
          .compute .nat (.natural (.literal 4)),
          .compute (vectorAt 3) (.sequence [2,1,0]),
          .compute .bool (.function Core.dataEq.key ⟨[], [vectorAt 3]⟩ [4,0])] 0 }
    0 [] [] [] []

/-- What the verifier is given: the bytes of a tag, a claim of the stage and the bytes of a
proof. -/
abbrev Submitted := ElAll J.carrier [.bytes, claim, .bytes]

/-- At every submission, `ok` holds of the tagged claim read from it exactly where a witness is
related to its claim by `relation`. -/
theorem related (submitted : Submitted) :
    ok (read submitted).1 ↔ ∃ w : El J.carrier witness, relates J relation []
      [encode J.carrier claim submitted.2.1, encode J.carrier witness w] := by
  refine ⟨fun _ => ⟨known, ?_⟩, fun _ => trivial⟩
  unfold relates
  kernel_rfl

/-- The relation gives false at the claim and the vector of zeros. -/
theorem other_witness :
    meaning J relation [] [stated, encode J.carrier witness (show Vector from fun _ => 0)] =
      pure (.bool false) := by kernel_rfl

/-- The constant error `n`: the ratio of `n` to one. -/
def constant (n : Nat) : Quod.Datum.Error := .ratio (.literal n) (.literal 1)

/-- The error at the tree: `paid * (3 * paid + noted) / 256`, where `paid` is the count of
`chargeTree` plus 6 and `noted` is the count of `chargeLine` times 3, plus 2. -/
def treeError : Quod.Datum.Error :=
  let paid := Quod.Datum.Error.add (.count chargeTree) (constant 6)
  let noted := Quod.Datum.Error.add (.mul (.count chargeLine) (constant 3)) (constant 2)
  .mul (.mul paid (.add (.mul (constant 3) paid) noted)) (.ratio (.literal 1) (.literal 256))

/-- The scheme of the one stage `SourceStage.linked`, the relation `relation` and no naturals, with
the goal of soundness at an error, with no construction and no reduction. -/
def scheme (error : Quod.Datum.Error) : CheckedScheme :=
  ⟨[SourceStage.linked], relation, [], [⟨Property.soundness, none, [], error⟩]⟩

/-- The scheme at the error at the tree. -/
abbrev usingTree := scheme treeError
/-- The scheme at the error at the payload in the clear, zero. -/
abbrev usingClear := scheme (constant 0)

end QuodLibraryTests.Commitment.Premises.Finite

/-! ## The caches at which a run is computed -/

namespace QuodLibraryTests.Commitment.Premises.Finite

open Demonstrandum.Opening OracleSpec OracleComp
open scoped Classical

/-- A cache of the line's random oracle, from byte arrays to the seeds of `drawing`. -/
abbrev LC := (ByteArray →ₒ drawing.Seed).QueryCache

/-- The submission of the empty tag, the claim of the stage and the bytes `proof`. -/
def give (proof : List UInt8) : Submitted := (⟨#[]⟩, (), ⟨proof.toArray⟩, ())

/-- The cache of the line's hash that holds at every key the seed `seed` of the key. -/
def fixedLine : LC := ⟨fun key => some (seed key)⟩

/-- The cache of the tree's primitive that holds at every query of the tree's hashes the answer of
the test functions `Tree.functions`. -/
def hashes : Tree.services.prim.QueryCache := ⟨fun
  | .inl q => some (Tree.functions q)
  | .inr p => nomatch p⟩

end QuodLibraryTests.Commitment.Premises.Finite

end
