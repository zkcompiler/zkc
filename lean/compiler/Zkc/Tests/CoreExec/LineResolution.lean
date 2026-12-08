import Zkc.Tests.CoreExec.LineCommits
import Zkc.Core.Program.OccurrenceLemmas

/-!
Native regression suite for `Declaration.resolve`, preserving the compile-time exhaustiveness
theorem `every_check_has_a_row_or_a_reason` (proved purely over the static `RefusalSpec` table in
0ms without admitting or resolving in the kernel) while executing all 95 refusal rows, what
`Declaration.asks` answers for the 85 of them that are declarations (ten are records made by
hand) and for the fixtures, the plan of a draw, positive
controls, non-top slot carried/recovered rows, table coverage checks, and line-slot separation
checks natively.
-/

namespace Zkc.Core.Tests.CoreExec

open Zkc.Core
open Zkc.Core.Tests.Deployment

/-! ## Additional negative-control protocols for resolution checks -/

private def toNobodyProto : Definition deployVocab :=
  .protocol ⟨306⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] ([.op ⟨1500⟩ [40] (.compute [0] (.row .base)) [0],
      .op ⟨1501⟩ [41] (.event (.flow .message 0 []) dPoint) [40]] ++ schnorrRound 1510 60) [])

private def verifierMessageProto : Definition deployVocab :=
  .protocol ⟨309⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] ([.op ⟨1801⟩ [41] (.event (.flow .message 1 [0]) dPoint) [1]] ++
      schnorrRound 1810 60) [])

private def proverPublicProto : Definition deployVocab :=
  .protocol ⟨307⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] ([.op ⟨1600⟩ [40] (.event (.given (.coin .scalar) 0 [1]) dScalar) []] ++
      schnorrRound 1610 60) [])

private def heardRequestProto : Definition deployVocab :=
  .protocol ⟨310⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] ([.op ⟨1900⟩ [40] (.event (.given (.request ⟨77⟩) 1 [0]) dPoint) [1]] ++
      schnorrRound 1910 60) [])

private def thirdGetsProto : Definition deployVocab :=
  .protocol ⟨312⟩ 3 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1, 2]⟩] []
    (.mk [0, 1] [
      .op ⟨2101⟩ [2] (.compute [0] (.row .base)) [0],
      .op ⟨2102⟩ [3] (.event (.flow .message 0 [1, 2]) dPoint) [2],
      .op ⟨2103⟩ [4] (.event (.given (.coin .scalar) 1 [0]) dScalar) [],
      .op ⟨2104⟩ [5] (.compute [1] (.row .same)) [3, 1],
      .guard ⟨2105⟩ [1] 5 .reject] [])

private def singleApplyProto : Definition deployVocab :=
  .protocol ⟨313⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [.op ⟨2200⟩ [] (.apply ⟨205⟩ [0, 1]) [0, 1]] [])

private def toThirdProto : Definition deployVocab :=
  .protocol ⟨317⟩ 3 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1, 2]⟩] []
    (.mk [0, 1] [
      .op ⟨2601⟩ [2] (.compute [0] (.row .base)) [0],
      .op ⟨2602⟩ [3] (.event (.flow .message 0 [1]) dPoint) [2],
      .op ⟨2603⟩ [4] (.event (.flow .message 0 [2]) dPoint) [2]] [])

private def requestOnlyProto : Definition deployVocab :=
  .protocol ⟨318⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨2701⟩ [2] (.compute [0] (.row .base)) [0],
      .op ⟨2702⟩ [3] (.event (.flow .message 0 [1]) dPoint) [2],
      .op ⟨2703⟩ [4] (.event (.given (.request ⟨77⟩) 1 [0]) dPoint) [1]] [])

private def thirdHearsProto : Definition deployVocab :=
  .protocol ⟨319⟩ 3 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1, 2]⟩] []
    (.mk [0, 1] ([.op ⟨2800⟩ [40] (.event (.given (.coin .scalar) 0 [2]) dScalar) []] ++
      schnorrRound 2810 60) [])

private def noResponseProto : Definition deployVocab :=
  .protocol ⟨320⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨2901⟩ [2] (.event (.given (.coin .scalar) 0 []) dScalar) [],
      .op ⟨2902⟩ [3] (.compute [0] (.row .base)) [2],
      .op ⟨2903⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
      .op ⟨2904⟩ [5] (.event (.given (.coin .scalar) 1 [0]) dScalar) []] [])

private def verifierOnlyProto : Definition deployVocab :=
  .protocol ⟨321⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [1]⟩] []
    (.mk [0, 1] (schnorrRound 3010 60) [])

private def verifierAbortsProto : Definition deployVocab :=
  .protocol ⟨322⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .attempt ⟨3109⟩ [1] [] (.mk [50] [
        .op ⟨3110⟩ [2] (.event (.given (.coin .scalar) 0 []) dScalar) [],
        .op ⟨3111⟩ [3] (.compute [0] (.row .base)) [2],
        .op ⟨3112⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
        .op ⟨3113⟩ [5] (.event (.given (.coin .scalar) 1 [0]) dScalar) [],
        .op ⟨3118⟩ [6] (.compute [0] (.row .mul)) [5, 0],
        .op ⟨3119⟩ [7] (.compute [0] (.row .add)) [2, 6],
        .op ⟨3120⟩ [8] (.event (.flow .message 0 [1]) dScalar) [7],
        .op ⟨3121⟩ [9] (.compute [1] (.row .base)) [8],
        .op ⟨3122⟩ [10] (.compute [1] (.row .scale)) [5, 1],
        .op ⟨3123⟩ [11] (.compute [1] (.row .plus)) [4, 10],
        .op ⟨3124⟩ [12] (.compute [1] (.row .same)) [9, 11],
        .guard ⟨3125⟩ [1] 12 .abort] [])] [])

private def thirdAuthoredProto : Definition deployVocab :=
  .protocol ⟨324⟩ 3 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1, 2]⟩] []
    (.mk [0, 1] [
      .op ⟨3301⟩ [2] (.compute [0] (.row .base)) [0],
      .op ⟨3302⟩ [3] (.event (.flow .message 0 [1, 2]) dPoint) [2],
      .op ⟨3303⟩ [5] (.compute [1] (.row .same)) [3, 1],
      .guard ⟨3304⟩ [1] 5 .reject] [])

private def twoAuthoredProto : Definition deployVocab :=
  .protocol ⟨325⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨3401⟩ [2] (.compute [0] (.row .base)) [0],
      .op ⟨3402⟩ [3] (.event (.flow .message 0 [1]) dPoint) [2],
      .op ⟨3403⟩ [5] (.compute [1] (.row .same)) [3, 1],
      .guard ⟨3404⟩ [1] 5 .reject] [])

private def authoredToNobodyProto : Definition deployVocab :=
  .protocol ⟨329⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨3801⟩ [2] (.compute [0] (.row .base)) [0],
      .op ⟨3802⟩ [4] (.event (.flow .message 0 []) dPoint) [2],
      .op ⟨3803⟩ [3] (.event (.flow .message 0 [1]) dPoint) [2],
      .op ⟨3804⟩ [5] (.compute [1] (.row .same)) [3, 1],
      .guard ⟨3805⟩ [1] 5 .reject] [])

private def abortOnProverProto : Definition deployVocab :=
  .protocol ⟨327⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [.attempt ⟨3609⟩ [0] [] (.mk [50]
      (schnorrRound 3610 60 ++ [.op ⟨3600⟩ [] (.apply ⟨326⟩ [1, 0]) []]) [])] [])

/-- Two private coins of the prover before the Schnorr exchange: a pair, read from one byte for
each component, and two bytes. Each coin's reach is two. -/
private def privateCoinsProto : Definition deployVocab :=
  .protocol ⟨333⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] ([
      .op ⟨3330⟩ [40] (.event (.given (.coin .pair) 0 []) dPair) [],
      .op ⟨3331⟩ [41] (.event (.given (.coin .units) 0 []) dTwoBytes) []] ++
      schnorrRound 3340 60) [])

private def refusalProgram : NamedProgram deployVocab where
  definitions := suiteAndLayoutDefs ++ [toNobodyProto, verifierMessageProto, proverPublicProto,
    heardRequestProto, thirdGetsProto, subRoundProto, singleApplyProto, toThirdProto,
    requestOnlyProto, thirdHearsProto, noResponseProto, verifierOnlyProto, verifierAbortsProto,
    thirdAuthoredProto, twoAuthoredProto, literalAbortProto, abortOnProverProto,
    authoredToNobodyProto, privateCoinsProto]

private def dLinear : Ty DeployType := .record ⟨77⟩ true .nil

private def abortingFn : Definition deployVocab :=
  .fn ⟨390⟩ [.bool] [] true Summary.empty (.mk [0] [.guard ⟨1⟩ () 0 .abort] [])

private def linearWitnessProto : Definition deployVocab :=
  .protocol ⟨391⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩, ⟨dLinear, [0]⟩] [⟨dLinear, [0]⟩]
    (.mk [0, 1, 2] (schnorrRound 4010 60) [2])

private def linearStatementProto : Definition deployVocab :=
  .protocol ⟨392⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩, ⟨dLinear, [0, 1]⟩] [⟨dLinear, [0, 1]⟩]
    (.mk [0, 1, 2] (schnorrRound 4110 60) [2])

private def linearUnitFn : Definition deployVocab :=
  .fn ⟨393⟩ [.seq dLinear none] [.seq dLinear none] false Summary.empty (.mk [0] [] [0])

private def linearProgram : NamedProgram deployVocab where
  definitions := suiteAndLayoutDefs ++ [linearUnitFn, schnorrProto, linearWitnessProto,
    linearStatementProto]

private def abortingProgram : NamedProgram deployVocab where
  definitions := suiteAndLayoutDefs ++ [abortingFn, schnorrProto]

/-! ## Pure static refusal specification table + compile-time exhaustiveness proof -/

private structure ResolutionEnv where
  suite : SuiteEnv
  admittedRefusals : Admitted deployVocab
  admittedLinear : Admitted deployVocab
  admittedAborting : Admitted deployVocab
  admittedCommits : Admitted deployVocab

private def refusalOf {α : Type} :
    Except Resolution.Refusal α → Option (Resolution.Check × Option Site)
  | .error refusal => some (refusal.check, refusal.site)
  | .ok _ => none

private structure RefusalRow where
  check : Resolution.Check
  site : Option Site
  answered : Option (Resolution.Check × Option Site)

private def RefusalRow.holds (row : RefusalRow) : Bool :=
  decide (row.answered = some (row.check, row.site))

/-- Static refusal specification separating the compile-time `Resolution.Check` tag from the
runtime evaluation thunk, allowing `every_check_has_a_row_or_a_reason` to be decided at compile
time in 0ms without kernel admission. -/
private structure RefusalSpec where
  label : String
  check : Resolution.Check
  run : ResolutionEnv → RefusalRow
  /-- For a row of a declaration: what `Declaration.asks` answers for it. -/
  asked : Option (ResolutionEnv → Option (Resolution.Check × Option Site)) := none

private def specDeploy (label : String) (pick : ResolutionEnv → Admitted deployVocab)
    (declaration : Declaration) (check : Resolution.Check) (site : Option Site := none) :
    RefusalSpec where
  label := label
  check := check
  run env := ⟨check, site, refusalOf (declaration.resolve deployEncoder (pick env))⟩
  asked := some fun env => refusalOf (declaration.asks (pick env))

private def specTwoLaw (label : String) (declaration : Declaration) (check : Resolution.Check)
    (site : Option Site := none) : RefusalSpec where
  label := label
  check := check
  run env :=
    ⟨check, site, refusalOf (declaration.resolve twoLawEncoder env.suite.admittedTwoLaw)⟩
  asked := some fun env => refusalOf (declaration.asks env.suite.admittedTwoLaw)

/-- A record's data with its transcript's part changed, where it has one: who takes part in an
event was decided for a scheme with a transcript or for one without, which the change keeps. -/
private def withDerived (D : Lines.Data deployVocab) (change : D.DerivedPart → D.DerivedPart) :
    Lines.Data deployVocab :=
  { D with
    derived := D.derived.map change
    parties := by rw [Option.isSome_map]; exact D.parties }

private def specByHand (label : String) (mkData : ResolutionEnv → Option (Lines.Data deployVocab))
    (check : Resolution.Check) : RefusalSpec where
  label := label
  check := check
  run env :=
    ⟨check, none, (mkData env).bind fun D => refusalOf D.checked⟩

private def top (key : Nat) : Option Site := some ⟨[], ⟨key⟩⟩
private def thirdOffline : List RoleKind := [.online, .online, .offline]

/-- The fixtures' suite without the members of the given definitions. -/
private def toySuiteWithout (keys : List Nat) : ModuleRef where
  members := toySuite.members.filter fun member => !keys.contains member.2.number

/-- No leaf of a point in the suite's unit layout. -/
private def noPointSuite : ModuleRef := toySuiteWithout [103, 106]
/-- No leaf of a scalar in it. -/
private def noScalarSuite : ModuleRef := toySuiteWithout [102, 105]
/-- No leaf of `fin (2^64)`, which the length of a label is read at. -/
private def noLengthSuite : ModuleRef := toySuiteWithout [115, 116]
/-- No decoder of a scalar. -/
private def noDecoderSuite : ModuleRef := toySuiteWithout [119]
/-- No decoder of the index `fin 2`, which a Boolean is drawn as. -/
private def noBitDecoderSuite : ModuleRef := toySuiteWithout [120]
/-- No `squeeze` at the count `1`. -/
private def noSqueezeOneSuite : ModuleRef := toySuiteWithout [104]
/-- No `squeeze` at the count `2`. -/
private def noSqueezeTwoSuite : ModuleRef := toySuiteWithout [121]
/-- No absorption. -/
private def noAbsorbSuite : ModuleRef := toySuiteWithout [101]

private def noScalarReadLayout : ModuleRef where
  members := [(LayoutSlot.write, ⟨102⟩), (LayoutSlot.write, ⟨103⟩), (LayoutSlot.read, ⟨106⟩),
    (LayoutSlot.equal, ⟨107⟩)]
private def noEqualLayout : ModuleRef where
  members := [(LayoutSlot.write, ⟨102⟩), (LayoutSlot.write, ⟨103⟩), (LayoutSlot.read, ⟨105⟩),
    (LayoutSlot.read, ⟨106⟩)]
private def linearUnitLayout : ModuleRef where
  members := [(LayoutSlot.write, ⟨393⟩)]

private def twoLawSuiteBoundAndFree : ModuleRef where
  members := twoLawSuite.members ++ [(SuiteSlot.decode, ⟨104⟩)]
  lawMembers := twoLawSuite.lawMembers

private def twoLawSuiteMisbound : ModuleRef where
  members := twoLawSuite.members ++ [(SuiteSlot.decode, ⟨104⟩)]
  lawMembers := [
    (SuiteSlot.decode, twoLawEncoder.lawKey .uniform, ⟨102⟩),
    (SuiteSlot.decode, twoLawEncoder.lawKey .nonzero, ⟨105⟩)]

private def suiteA (env : ResolutionEnv) : Admitted deployVocab := env.suite.admittedSuite
private def refusalsA (env : ResolutionEnv) : Admitted deployVocab := env.admittedRefusals
private def linearA (env : ResolutionEnv) : Admitted deployVocab := env.admittedLinear
private def abortingA (env : ResolutionEnv) : Admitted deployVocab := env.admittedAborting
private def commitsA (env : ResolutionEnv) : Admitted deployVocab := env.admittedCommits

private def declarationSpecs : List RefusalSpec := [
  specDeploy "decl.entry" suiteA { schnorrDecl with entry := ⟨999⟩ } .entry,
  specDeploy "decl.interactive_layout" suiteA
    { interactiveDecl with layout := some ⟨toyLayoutModule, [], []⟩ } .interactiveFields,
  specDeploy "decl.interactive_retry" suiteA
    { interactiveDecl with retry := some (2, ⟨[], ⟨409⟩⟩) } .interactiveScope,
  specDeploy "decl.authored_sampler" suiteA
    { authoredDecl with samples := [⟨109⟩] } .authoredSampler,
  specDeploy "decl.authored_roles" suiteA
    { authoredDecl with kinds := [.online, .offline] } .roles,
  specDeploy "decl.authored_retry_zero" suiteA
    { authoredDecl with retry := some (0, ⟨[], ⟨409⟩⟩) } .scope,
  specDeploy "decl.authored_no_layout" suiteA
    { authoredDecl with layout := none } .layout,
  specDeploy "decl.derived_roles" suiteA
    { schnorrDecl with kinds := [.online, .offline] } .roles,
  specDeploy "decl.derived_no_layout" suiteA
    { schnorrDecl with layout := none } .layout,
  specDeploy "decl.derived_retry_zero" suiteA
    { retrySchnorrDecl with retry := some (0, ⟨[], ⟨409⟩⟩) } .scope,
  specDeploy "decl.empty_sessionTag" suiteA
    { schnorrDecl with construction := .derived toySuite (some []) } .sessionTag,
  specDeploy "decl.nonbyte_sessionTag" suiteA
    { schnorrDecl with construction := .derived toySuite (some [300]) } .sessionBytes]

private def roleSpecs : List RefusalSpec := [
  specDeploy "role.verifier_message" refusalsA { schnorrDecl with entry := ⟨309⟩ } .roles,
  specDeploy "role.prover_public_coin" refusalsA { schnorrDecl with entry := ⟨307⟩ } .roles,
  specDeploy "role.authored_verifier_message" refusalsA { authoredDecl with entry := ⟨309⟩ } .roles]

private def suiteSpecs : List RefusalSpec := [
  specDeploy "suite.no_start" suiteA
    { schnorrDecl with construction := .derived toyIdealOnlySuite none } .suiteStart,
  specDeploy "suite.no_absorb" suiteA
    { schnorrDecl with construction := .derived noAbsorbSuite none } .suiteAbsorb,
  specDeploy "suite.no_point_unit_leaf" suiteA
    { schnorrDecl with construction := .derived noPointSuite none } .statementUnits,
  specDeploy "suite.no_length_unit_leaf" suiteA
    { schnorrDecl with construction := .derived noLengthSuite none } .statementUnits,
  specDeploy "suite.no_scalar_unit_leaf" suiteA
    { loopSchnorrDecl with construction := .derived noScalarSuite none } .messageUnits (top 816),
  specDeploy "suite.no_squeeze" suiteA
    { schnorrDecl with construction := .derived noSqueezeOneSuite none } .suiteSqueeze (top 13),
  specDeploy "suite.no_squeeze_of_two" suiteA
    { compositeDecl with construction := .derived noSqueezeTwoSuite none } .suiteSqueeze (top 13),
  specDeploy "suite.no_decoder" suiteA
    { schnorrDecl with construction := .derived noDecoderSuite none } .lawMember (top 13),
  specDeploy "suite.no_decoder_of_a_part" suiteA
    { compositeDecl with construction := .derived noBitDecoderSuite none } .lawMember (top 13),
  specDeploy "suite.decoder_bound_zero" suiteA
    { schnorrDecl with construction := .derived toySuite none [(⟨119⟩, 0)] } .drawBounds,
  specDeploy "suite.bound_of_no_decoder" suiteA
    { schnorrDecl with construction := .derived toySuite none [(⟨9999⟩, 3)] } .drawBounds,
  specDeploy "suite.bound_of_another_member" suiteA
    { schnorrDecl with construction := .derived toySuite none [(⟨101⟩, 3)] } .drawBounds,
  specDeploy "suite.bound_twice" suiteA
    { schnorrDecl with construction := .derived toySuite none [(⟨119⟩, 2), (⟨119⟩, 3)] }
    .drawBounds,
  specDeploy "suite.sampler_sig" suiteA
    { schnorrDecl with samples := [⟨102⟩] } .samplerSignature (top 10),
  specDeploy "suite.sampler_lacks_a_count" refusalsA
    { schnorrDecl with entry := ⟨333⟩, samples := [⟨109⟩] } .samplerSignature (top 3330),
  specDeploy "suite.sample_without_decoder" refusalsA
    { schnorrDecl with
      entry := ⟨333⟩, construction := .derived noBitDecoderSuite none, samples := [⟨109⟩] }
    .samplerLaw (top 3330),
  specDeploy "suite.sampler_is_protocol" suiteA
    { schnorrDecl with samples := [⟨200⟩] } .sampler,
  specDeploy "suite.sampler_missing" suiteA
    { schnorrDecl with samples := [⟨9999⟩] } .sampler,
  specDeploy "suite.sampler_linear_inputs" linearA
    { schnorrDecl with entry := ⟨391⟩, samples := [⟨109⟩] } .samplerInputs,
  specTwoLaw "suite.twoLaw_incomplete"
    { twoLawDecl with construction := .derived twoLawSuiteIncomplete none } .lawMember (top 12)]

private def layoutSpecs : List RefusalSpec := [
  specDeploy "layout.linear_unit" linearA
    { schnorrDecl with layout := some ⟨linearUnitLayout, [], []⟩ } .layoutUnit,
  specDeploy "layout.no_scalar_read_streaming" suiteA
    { schnorrDecl with layout := some ⟨noScalarReadLayout, [], []⟩ } .written (top 16),
  specDeploy "layout.no_scalar_read_compact" suiteA
    { schnorrDecl with
      layout := some ⟨noScalarReadLayout, [⟨[], ⟨13⟩⟩], [(⟨[], ⟨12⟩⟩, ⟨108⟩)]⟩ }
    .written (top 13),
  -- The fixtures' layout has no leaf of the index `fin 2`, which the flag of a pair needs.
  specDeploy "layout.no_bit_leaf_pair" suiteA
    { pairDecl with layout := some ⟨toyLayoutModule, [], []⟩ } .written (top 18),
  specDeploy "layout.no_equal_carried" suiteA
    { schnorrDecl with layout := some ⟨noEqualLayout, [⟨[], ⟨13⟩⟩], []⟩ } .compared (top 13),
  specDeploy "layout.no_equal_compact" suiteA
    { schnorrDecl with
      layout := some ⟨noEqualLayout, [⟨[], ⟨13⟩⟩], [(⟨[], ⟨12⟩⟩, ⟨108⟩)]⟩ } .compared (top 13),
  specDeploy "layout.no_scalar_read_carried_no_response" refusalsA
    { schnorrDecl with entry := ⟨320⟩, layout := some ⟨noScalarReadLayout, [⟨[], ⟨2904⟩⟩], []⟩ }
    .written (top 2904),
  specDeploy "layout.recovery_linear_inputs" linearA
    { schnorrDecl with
      entry := ⟨392⟩,
      layout := some ⟨toyLayoutModule, [⟨[], ⟨4113⟩⟩], [(⟨[], ⟨4112⟩⟩, ⟨108⟩)]⟩ }
    .recoveryInputs,
  specDeploy "layout.recovery_bad_sig" suiteA
    { schnorrDecl with layout := some ⟨toyLayoutModule, [⟨[], ⟨13⟩⟩], [(⟨[], ⟨12⟩⟩, ⟨102⟩)]⟩ }
    .recovery (top 12)]

private def eventSpecs : List RefusalSpec := [
  specDeploy "event.derived_message_to_nobody" refusalsA
    { schnorrDecl with entry := ⟨306⟩ } .message (top 1501),
  specDeploy "event.derived_coin_third_hears" refusalsA
    { schnorrDecl with entry := ⟨319⟩, kinds := thirdOffline } .coin (top 2800),
  specDeploy "event.derived_heard_request" refusalsA
    { schnorrDecl with entry := ⟨310⟩ } .request (top 1900),
  specDeploy "event.authored_message_to_third" refusalsA
    { authoredDecl with entry := ⟨317⟩, kinds := thirdOffline } .message (top 2603),
  specDeploy "event.authored_message_to_nobody" refusalsA
    { authoredDecl with entry := ⟨329⟩ } .message (top 3802),
  specDeploy "event.authored_heard_coin" suiteA
    { authoredDecl with entry := ⟨200⟩ } .coin (top 13),
  specDeploy "event.authored_heard_request" refusalsA
    { authoredDecl with entry := ⟨318⟩ } .request (top 2703)]

private def scopeAndSiteSpecs : List RefusalSpec := [
  specDeploy "scope.kinds_short" suiteA { schnorrDecl with kinds := [.online] } .fields,
  specDeploy "scope.grinds" suiteA { schnorrDecl with grinds := [⟨8, []⟩] } .fields,
  specDeploy "scope.commit_key_site" suiteA
    { schnorrDecl with commits := [{ oracleLine with verifierKey := some ⟨[], ⟨1⟩⟩ }] } .commitLines,
  specDeploy "scope.commit_same_name" suiteA
    { schnorrDecl with commits := [oracleLine, oracleLineAt 60 84] } .commitLines,
  specDeploy "scope.commit_same_key" suiteA
    { schnorrDecl with commits := [oracleLine, oracleLineAt 61 83] } .commitLines,
  specDeploy "scope.pins" suiteA
    { schnorrDecl with pins := [⟨⟨[], ⟨12⟩⟩, ⟨1⟩, [0]⟩] } .fields,
  specDeploy "scope.interactive_samples" suiteA
    { interactiveDecl with samples := [⟨109⟩] } .interactiveFields,
  specDeploy "scope.interactive_offline" suiteA
    { interactiveDecl with kinds := [.online, .offline] } .interactiveFields,
  specDeploy "scope.interactive_prover" suiteA
    { interactiveDecl with prover := some 7 } .interactiveFields,
  specDeploy "scope.retry_verifier_attempt" suiteA
    { schnorrDecl with entry := ⟨208⟩, retry := some (4, ⟨[], ⟨909⟩⟩) } .scope,
  specDeploy "scope.retry_abort_outside" suiteA
    { schnorrDecl with entry := ⟨209⟩, retry := some (4, ⟨[], ⟨940⟩⟩) } .scope,
  specDeploy "scope.carry_unknown" suiteA
    { schnorrDecl with layout := some ⟨toyLayoutModule, [⟨[], ⟨999⟩⟩], []⟩ } .layoutSites,
  specDeploy "scope.carry_duplicate" suiteA
    { schnorrDecl with layout := some ⟨toyLayoutModule, [⟨[], ⟨13⟩⟩, ⟨[], ⟨13⟩⟩], []⟩ } .layoutSites,
  specDeploy "scope.carry_message" suiteA
    { schnorrDecl with layout := some ⟨toyLayoutModule, [⟨[], ⟨12⟩⟩], []⟩ } .layoutSites,
  specDeploy "scope.recover_unknown" suiteA
    { schnorrDecl with layout := some ⟨toyLayoutModule, [⟨[], ⟨13⟩⟩], [(⟨[], ⟨999⟩⟩, ⟨108⟩)]⟩ }
    .layoutSites,
  specDeploy "scope.recover_duplicate" suiteA
    { schnorrDecl with
      layout := some ⟨toyLayoutModule, [⟨[], ⟨13⟩⟩], [(⟨[], ⟨12⟩⟩, ⟨108⟩), (⟨[], ⟨12⟩⟩, ⟨108⟩)]⟩ }
    .layoutSites,
  specDeploy "scope.recover_coin" suiteA
    { schnorrDecl with layout := some ⟨toyLayoutModule, [], [(⟨[], ⟨13⟩⟩, ⟨108⟩)]⟩ } .layoutSites,
  specDeploy "scope.recover_branching" suiteA
    { branchingStreamingDecl with
      layout := some ⟨toyLayoutModule, [⟨[], ⟨513⟩⟩], [(⟨[], ⟨512⟩⟩, ⟨108⟩)]⟩ } .layoutSites]

private def closedSpecs : List RefusalSpec := [
  specDeploy "closed.derived_third_offline" refusalsA
    { schnorrDecl with entry := ⟨312⟩, kinds := thirdOffline } .online,
  specDeploy "closed.authored_third_offline" refusalsA
    { authoredDecl with entry := ⟨324⟩, kinds := thirdOffline } .online,
  specDeploy "closed.verifier_aborts" refusalsA
    { schnorrDecl with entry := ⟨322⟩ } .abortOwner,
  specDeploy "closed.aborting_fn" abortingA
    schnorrDecl .functions,
  specDeploy "closed.verifier_only_stmt" refusalsA
    { schnorrDecl with entry := ⟨321⟩ } .bound,
  specTwoLaw "closed.twoLaw_misbound"
    { twoLawDecl with construction := .derived twoLawSuiteMisbound none } .lawMember (top 11)]

private def handSpecs : List RefusalSpec := [
  specByHand "hand.covered" (fun env =>
    (env.suite.linesOf schnorrCompactDecl).map fun L => { L.toData with written := L.written.drop 1 })
    .covered,
  -- a second coin at the first one's site, of another law
  specByHand "hand.coin_two_laws" (fun env =>
    (env.suite.linesOf schnorrDecl).map fun L => withDerived L.toData fun d =>
      { d with derived := d.derived ++ d.derived.map fun coin =>
          (coin.1, ⟨coin.2.1, (DeployLaw.pair, coin.2.2.2)⟩) })
    .covered,
  -- a second coin at the first one's site, of another type with the same reach
  specByHand "hand.coin_two_types" (fun env =>
    (env.suite.linesOf schnorrDecl).map fun L => withDerived L.toData fun d =>
      { d with derived := d.derived ++ d.derived.map fun coin =>
          (coin.1, ⟨.seq d.unitTy (some 1), (coin.2.2.1, .units 1)⟩) })
    .covered,
  specByHand "hand.online" (fun env =>
    (env.suite.linesOf schnorrDecl).map fun L =>
      { L.toData with declaration := { L.declaration with kinds := [.online, .offline] } })
    .online,
  specByHand "hand.scope" (fun env =>
    (env.suite.linesOf schnorrDecl).map fun L =>
      { L.toData with declaration := { L.declaration with retry := some (0, ⟨[], ⟨409⟩⟩) } })
    .scope,
  specByHand "hand.layoutSites" (fun env =>
    (env.suite.linesOf schnorrDecl).map fun L =>
      { L.toData with layout := ⟨toyLayoutModule, [⟨[], ⟨999⟩⟩], []⟩ })
    .layoutSites,
  specByHand "hand.members_read" (fun env =>
    (env.suite.linesOf schnorrDecl).map fun L =>
      { L.toData with layout := ⟨noScalarReadLayout, [], []⟩ })
    .members,
  specByHand "hand.members_equal" (fun env =>
    (env.suite.linesOf schnorrCarriedDecl).map fun L =>
      { L.toData with layout := ⟨noEqualLayout, L.layout.carry, []⟩ })
    .members]

/-- The refusals of a scheme with a commit line: a `check` with a reply that the verifier
reads, another request beside the lines', a request of a line that a third role hears, a line
whose requests are of two instances of its module (refused at the first request that is not
within the instance that the requests before it give), a verifier that commits, a kind's `answer` that is no function or is at other types than a
request (in one line, and with the `answer`s of two lines exchanged), a module with no member
at a request's types; an interactive scheme with a commit line; and a record whose table lacks
a request or holds an entry under another line. -/
private def commitSpecs : List RefusalSpec := [
  specDeploy "commit.interactive" suiteA
    { interactiveDecl with commits := [oracleLine] } .interactiveFields,
  specDeploy "commit.check_replies" commitsA
    { oracleDecl with entry := ⟨342⟩ } .commitRequest (top 3317),
  specDeploy "commit.other_request" commitsA
    { oracleDecl with entry := ⟨343⟩ } .commitRequest (top 3450),
  specDeploy "commit.other_line_name" commitsA
    { oracleDecl with commits := [oracleLineAt 61 81] } .commitRequest (top 3002),
  specDeploy "commit.two_instances" commitsA
    { oracleDecl with entry := ⟨345⟩ } .commitRequest (top 3609),
  specDeploy "commit.heard_by_third" commitsA
    { oracleDecl with entry := ⟨346⟩, kinds := thirdOffline } .commitRequest (top 3709),
  specDeploy "commit.reader_commits" commitsA
    { oracleDecl with entry := ⟨344⟩ } .commitOwner (top 3502),
  specDeploy "commit.answer_no_function" commitsA
    { oracleDecl with commits := [{ oracleLine with answer := ⟨999⟩ }] } .commitAnswer,
  specDeploy "commit.answer_other_types" commitsA
    { oracleDecl with commits := [{ oracleLine with answer := ⟨107⟩ }] } .commitAnswer (top 3009),
  specDeploy "commit.answers_exchanged" commitsA
    { oracleRoundsDecl with commits :=
        [{ oracleLine with answer := ⟨169⟩ }, { pointLine with answer := ⟨163⟩ }] }
    .commitAnswer (top 3102),
  specDeploy "commit.no_member" commitsA
    { oracleDecl with commits := [{ oracleLine with scheme := oracleModuleNoOpening }] }
    .commitMember (top 3009),
  specByHand "hand.served" (fun env =>
    ((oracleDecl.resolve deployEncoder env.admittedCommits).toOption.join).map fun L =>
      { L.toData with requests := L.requests.drop 1 })
    .served,
  -- an entry under another line of the declaration than its key and its member are of
  specByHand "hand.served_other_line" (fun env =>
    ((oracleRoundsDecl.resolve deployEncoder env.admittedCommits).toOption.join).map fun L =>
      { L.toData with requests := L.requests.map fun r => { r with line := pointLine } })
    .served]

private def refusalSpecs : List RefusalSpec :=
  declarationSpecs ++ roleSpecs ++ suiteSpecs ++ layoutSpecs ++ eventSpecs ++
    scopeAndSiteSpecs ++ closedSpecs ++ handSpecs ++ commitSpecs

/-- The checks that have no row: `.law` and `.lawType` (expected from coin typing) and
`.lawOperands` (no test vocabulary has a law with operands). -/
def checksWithoutARow : List Resolution.Check := [.law, .lawType, .lawOperands]

/-- **Compile-time exhaustiveness guarantee**: every check in `Resolution.Check.all` (45 checks)
either has at least one row in `refusalSpecs` (96 rows across 42 checks) or is listed in
`checksWithoutARow` (3 checks), and never both. Verified statically by `decide` in 0ms. -/
theorem every_check_has_a_row_or_a_reason :
    Resolution.Check.all.all (fun check =>
      refusalSpecs.any (·.check == check) != checksWithoutARow.contains check) = true ∧
    Resolution.Check.all.length = 45 ∧ refusalSpecs.length = 96 := by
  decide

/-! ## What a declaration asks -/

/-- The checks of the resolution that look no member up in a declaration's modules: those of
`Declaration.made`, of `asksProved` (with the form and the owner of a commit line's request)
and of `closing`, the session's tag, the linear inputs of
a recovery and of a sampler, and the law of a derived coin. `Declaration.asks` refuses by
these and by no other. -/
def checksThatReadNoMember : List Resolution.Check :=
  [.entry, .fields, .commitLines, .interactiveFields, .interactiveScope, .authoredSampler,
    .roles, .message, .coin, .request, .commitRequest, .commitOwner, .layout, .sessionTag, .sessionBytes, .recoveryInputs, .samplerInputs, .law,
    .lawType, .lawOperands, .scope, .layoutSites, .online, .abortOwner, .functions, .bound]

/-- A declaration with no member named in its suite and in its layout. -/
private def unnamed (declaration : Declaration) : Declaration :=
  { declaration with
    construction := match declaration.construction with
      | .derived _ tag _ => .derived { members := [] } tag
      | other => other
    layout := declaration.layout.map fun layout => { layout with module := { members := [] } } }

/-- What a declaration asks, as values that are compared: who proves and verifies, what the
proof holds, the statement, what is absorbed, and the types of the coins that are derived and
sampled, each with its site. -/
private def askedOf (a : Admitted deployVocab) (declaration : Declaration) :
    Option (Role × Role × List (Site × Ty DeployType) × List (Ty DeployType) ×
      List (Site × Ty DeployType) × List (Site × Ty DeployType) × List (Site × Ty DeployType)) :=
  ((declaration.asks a).toOption.join).map fun asked =>
    (asked.prover, asked.verifier, asked.held, asked.statement,
      asked.absorbed.map fun message => (message.1, message.2.1),
      asked.derived.map fun coin => (coin.1, coin.2.2),
      asked.sampled.map fun coin => (coin.1, coin.2.2))

/-- The decoder types of the plan of a type, and the units that it takes as they are (its
reach where a decoder reads none), under a unit of bytes. -/
private def planOf (τ : Ty DeployType) : List (Ty DeployType) × Nat :=
  let plan := DrawPlan.of (V := deployVocab) (.fin 256) τ
  (plan.decoderTypes, plan.reachBy fun _ _ => 0)

/-! ## Non-top-slot declarations and native helpers -/

private def loopCarriedDecl : Declaration :=
  { loopSchnorrDecl with key := ⟨80⟩, layout := some ⟨toyLayoutModule, [⟨[], ⟨813⟩⟩], []⟩ }
private def applyCarriedDecl : Declaration :=
  { doubleApplyDecl with key := ⟨81⟩, layout := some ⟨toyLayoutModule, [⟨[⟨740⟩], ⟨713⟩⟩], []⟩ }
private def secondCarriedDecl : Declaration :=
  { multiDrawDecl with key := ⟨82⟩, layout := some ⟨toyLayoutModule, [⟨[], ⟨314⟩⟩], []⟩ }
private def choiceCarriedDecl : Declaration :=
  { branchingStreamingDecl with
    key := ⟨83⟩, layout := some ⟨toyLayoutModule, [⟨[], ⟨513⟩⟩], []⟩ }
private def applyRecoveredDecl : Declaration :=
  { schnorrDecl with
    key := ⟨85⟩, entry := ⟨313⟩,
    layout := some ⟨toyLayoutModule, [⟨[⟨2200⟩], ⟨713⟩⟩], [(⟨[⟨2200⟩], ⟨712⟩⟩, ⟨108⟩)]⟩ }

private def resolves (a : Admitted deployVocab) (declaration : Declaration) : Bool :=
  ((declaration.resolve deployEncoder a).toOption.join).isSome

private def readsAt (env : SuiteEnv) (declaration : Declaration) (proof : List Nat)
    (at_ : Occurrence) : Option (Nat ⊕ Stop) :=
  (env.linesOf declaration).bind fun L =>
    (asUnits deployModel L proof).bind fun units =>
      match (L.transport deployModel []).opened units with
      | .error _ => none
      | .ok r =>
          match (L.transport deployModel []).read r at_ dScalar with
          | .ok out => some (.inl (out.1 : Nat))
          | .error why => some (.inr why)

private def absorbsAt (env : SuiteEnv) (declaration : Declaration) (at_ : Occurrence) : Option Bool :=
  (env.linesOf declaration).bind fun L =>
    L.derived.map fun d => (d.telling deployModel L).absorbs at_.slot .message dPoint

/-! ## Who owns the retried attempt -/

/-- The retried Schnorr protocol applied at its own roles. -/
private def appliedRetryProto : Definition deployVocab :=
  .protocol ⟨331⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [.op ⟨600⟩ [] (.apply ⟨202⟩ [0, 1]) [0, 1]] [])

/-- The retried Schnorr protocol applied with its roles exchanged: the caller's role `1` plays
the callee's prover and owns its attempt. -/
private def exchangedRetryProto : Definition deployVocab :=
  .protocol ⟨332⟩ 2 [⟨dScalar, [1]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [.op ⟨600⟩ [] (.apply ⟨202⟩ [1, 0]) [0, 1]] [])

private def ownershipProgram : NamedProgram deployVocab where
  definitions := suiteAndLayoutDefs ++
    [retrySchnorrProto, appliedRetryProto, exchangedRetryProto]

private def appliedRetryDecl : Declaration :=
  { retryPlainDecl with key := ⟨86⟩, entry := ⟨331⟩, retry := some (4, ⟨[⟨600⟩], ⟨409⟩⟩) }
private def exchangedRetryDecl : Declaration :=
  { retryPlainDecl with key := ⟨87⟩, entry := ⟨332⟩, retry := some (4, ⟨[⟨600⟩], ⟨409⟩⟩) }

def runLineResolutionSuite (suite : SuiteEnv) : Nat × Array String := runChecks do
  -- The retried attempt is the prover's alone, through an application by its role map
  match admit ownershipProgram noAssociation with
  | .ok admittedOwnership =>
      expect "retry_through_an_application" <|
        toyRow admittedOwnership appliedRetryDecl
      expectEq "retry_through_an_exchange_of_roles"
        ((exchangedRetryDecl.resolve deployEncoder admittedOwnership).toOption.join.map fun L =>
          (L.prover, L.verifier))
        (some (1, 0))
  | .error _ =>
      expect "admit_ownershipProgram" false "ownershipProgram failed to admit"

  match admit refusalProgram noAssociation, admit linearProgram noAssociation,
      admit abortingProgram noAssociation, admit commitProgram noAssociation with
  | .ok admittedRefusals, .ok admittedLinear, .ok admittedAborting, .ok admittedCommits =>
      let env : ResolutionEnv :=
        { suite, admittedRefusals, admittedLinear, admittedAborting, admittedCommits }

      -- Execute all 95 refusal specifications
      for spec in refusalSpecs do
        let row := spec.run env
        expect s!"refusal:{spec.label}" row.holds

      -- What a declaration asks refuses by the checks that read no member, at the same site,
      -- and by no other check: a declaration that the resolution refuses for a member is
      -- asked without a refusal for it
      for spec in refusalSpecs do
        if let some asked := spec.asked then
          let answered := asked env
          expect s!"asks:{spec.label}" <|
            if checksThatReadNoMember.contains spec.check then
              decide (answered = some (spec.check, (spec.run env).site))
            else answered.all fun found => checksThatReadNoMember.contains found.1

      -- What it answers besides the layout, which it copies from the declaration, is read
      -- from no member: the same with no member named
      for (label, declaration) in [("schnorr", schnorrDecl), ("multi_draw", multiDrawDecl),
          ("carried", schnorrCarriedDecl), ("retry", retrySchnorrDecl), ("authored", authoredDecl)] do
        expect s!"asks_reads_no_member:{label}" <|
          (askedOf suite.admittedSuite declaration).isSome &&
            askedOf suite.admittedSuite declaration ==
              askedOf suite.admittedSuite (unnamed declaration)
      expectEq "asks_interactive_nothing"
        ((interactiveDecl.asks suite.admittedSuite).toOption.map Option.isNone) (some true)
      -- The Schnorr fixture: the prover and the verifier, the commitment and the response that
      -- the proof holds, the statement, the commitment absorbed (the response is after the
      -- last challenge), the one challenge derived, no sample
      expect "asks_schnorr"
        (askedOf suite.admittedSuite schnorrDecl ==
          some (0, 1, [(⟨[], ⟨12⟩⟩, dPoint), (⟨[], ⟨16⟩⟩, dScalar)], [dPoint],
            [(⟨[], ⟨12⟩⟩, dPoint)], [(⟨[], ⟨13⟩⟩, dScalar)], []))
        (match askedOf suite.admittedSuite schnorrDecl with
          | some (p, v, held, statement, absorbed, derived, sampled) =>
            let show_ (list : List (Site × Ty DeployType)) :=
              list.map fun (site, τ) => (reprStr site, decide (τ = dPoint), decide (τ = dScalar))
            s!"{p} {v} held {show_ held} statement {statement.map fun τ => decide (τ = dPoint)} absorbed {show_ absorbed} derived {show_ derived} sampled {show_ sampled}"
          | none => "nothing asked")

      -- The plan of a type: where a decoder reads, and the units taken as they are
      expect "plan_unit" (planOf (.fin 256) == ([], 1))
      expect "plan_units" (planOf (.seq (.fin 256) (some 4)) == ([], 4))
      expect "plan_bool" (planOf .bool == ([.fin 2], 0))
      expect "plan_tuple" <|
        planOf (.tuple (.cons dScalar (.cons (.fin 5) .nil))) == ([dScalar, .fin 5], 0)
      expect "plan_each" (planOf (.seq dScalar (some 3)) == ([dScalar], 0))
      expect "plan_empty" (planOf (.seq dScalar (some 0)) == ([], 0))
      expect "plan_nested" <|
        planOf (.tuple (.cons (.seq (.fin 256) (some 2)) (.cons (.seq .bool (some 2)) .nil))) ==
          ([.fin 2], 2)

      -- Positive controls beside the refused rows
      expect "resolution_accepts_refusal_controls" <|
        resolves admittedRefusals
          { schnorrDecl with entry := ⟨320⟩, layout := some ⟨toyLayoutModule, [⟨[], ⟨2904⟩⟩], []⟩ } &&
        resolves admittedRefusals { authoredDecl with entry := ⟨325⟩ } &&
        resolves admittedRefusals { schnorrDecl with entry := ⟨327⟩ }

      expect "resolution_accepts_suite_and_linear_controls" <|
        resolves suite.admittedSuite retrySchnorrDecl &&
        resolves suite.admittedSuite schnorrDecl &&
        resolves admittedLinear schnorrDecl &&
        resolves admittedLinear { schnorrDecl with entry := ⟨391⟩ } &&
        (suite.linesOf schnorrDecl).map (fun L => L.toData.checked.toOption.isSome) == some true

      expect "resolution_accepts_two_law_control" <|
        ((Declaration.resolve twoLawEncoder suite.admittedTwoLaw
          { twoLawDecl with construction := .derived twoLawSuiteBoundAndFree none }).toOption.join
          ).isSome

      -- Non-top-slot carried and recovered rows
      expect "lines_slots_loop_carried" <|
        toyRow suite.admittedSuite loopCarriedDecl
      expect "lines_slots_apply_carried" <|
        toyRow suite.admittedSuite applyCarriedDecl
      -- At the witness `3` and the statement `8` the scheme derives its two challenges equal
      -- (by the schedule written out both are `1`: the first drawn after the commitment at the
      -- site `312` and the label of the site `313`, the second after the label of `314`), which
      -- the protocol's last guard refuses; the row is at the witness `7`.
      expect "lines_slots_second_carried" <|
        toyRowAt suite.admittedSuite secondCarriedDecl 7 13
      expectEq "lines_slots_second_carried_equal_challenges"
        ((suite.linesOf secondCarriedDecl).bind fun L =>
          (linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) L 3 8).map fun proof =>
            (proof, linedStop L 8 proof))
        (some ([9, 1, 0], some (.declared .reject ⟨[], ⟨326⟩⟩)))
      expectEq "lines_slots_second_carried_challenges_by_the_schedule"
        ((suite.linesOf secondCarriedDecl).bind fun L => (sessionOf L).map fun session =>
          let first := scheduleDraws (· % 256)
            (scheduleCoin labelBytes
              (scheduleMessage labelBytes (scheduleStart labelBytes session [[8]]) ⟨[], ⟨312⟩⟩
                [9]) ⟨[], ⟨313⟩⟩) 1
          let second := scheduleDraws (· % 256) (scheduleCoin labelBytes first.2 ⟨[], ⟨314⟩⟩) 1
          (first.1 ++ second.1).map (· % 11))
        (some [1, 1])
      expect "lines_slots_choice_carried" <|
        toyRow suite.admittedSuite choiceCarriedDecl
      expect "lines_slots_apply_recovered" <|
        toyRow admittedRefusals applyRecoveredDecl
      expect "lines_slots_apply_recovered_alt" <|
        toyRowAt admittedRefusals applyRecoveredDecl 2 4

      -- Table shapes and coverage failure controls
      expect "resolution_tables" <|
        (suite.linesOf schnorrCompactDecl).map (fun L =>
          (L.written.length, L.compared.length, L.recovered.length,
            L.wire.map fun entry => entry.1.site.key.number)) == some (2, 1, 1, [13, 16]) &&
        (suite.linesOf schnorrCompactDecl).map (fun L =>
          (L.toData.covers,
            ({ L.toData with written := L.written.drop 1 } : Lines.Data deployVocab).covers)) ==
          some (true, false) &&
        (suite.linesOf schnorrSamplesDecl).map (fun L =>
          (L.derived.map (·.sampled.length), L.derived.map (·.samplers.length),
            (withDerived L.toData fun d => { d with sampled := [] }).covers,
            (withDerived L.toData fun d => { d with samplers := [] }).covers)) ==
          some (some 1, some 1, false, false) &&
        -- The leaves of the suite's unit layout: the length and the bytes of a label, and a point
        (suite.linesOf schnorrDecl).map (fun L =>
          L.derived.map fun d =>
            (d.units.map (·.1), d.absorbed.length, d.derived.length,
              d.squeezes.map (·.1))) ==
          some (some ([.fin Format.naturalBound, .fin 256, dPoint], 1, 1, [1])) &&
        -- A coin of a pair reads a scalar and an index below two, one byte each, and a coin of
        -- two bytes reads them as they are: each has the reach `2`, and the record has the
        -- suite's `squeeze` at that reach alone
        (suite.linesOf compositeDecl).map (fun L =>
          L.derived.map fun d =>
            (d.derived.map fun coin => Draw.reach coin.2.2.2, d.squeezes.map (·.1))) ==
          some (some ([2, 2], [2]))

      expect "resolution_covers_each_table" <|
        (suite.linesOf schnorrCompactDecl).map (fun L =>
          let D := L.toData
          [(withDerived D fun d => { d with absorbed := [] }).covers,
            (withDerived D fun d => { d with derived := [] }).covers,
            (withDerived D fun d => { d with units := [] }).covers,
            (withDerived D fun d => { d with squeezes := [] }).covers,
            ({ D with compared := [] } : Lines.Data deployVocab).covers,
            ({ D with recovered := [] } : Lines.Data deployVocab).covers,
            ({ D with leaves := [] } : Lines.Data deployVocab).covers]) ==
          some [false, false, false, false, false, false, false] &&
        (suite.linesOf schnorrDecl).map (fun L =>
          (L.toData.covers,
            ({ L.toData with wire := [(Slot.ofSite ⟨[], ⟨1⟩⟩, dScalar)], recovered := [] } :
              Lines.Data deployVocab).covers)) == some (true, false)

      -- At a coin's slot a table has no equality where the layout does not carry the coin's
      -- site: the record that carries the challenge, with a layout that carries nothing and
      -- the wire of that layout, keeps the challenge's equality, and its cover is refused;
      -- with the equality dropped it holds.
      expect "resolution_covers_no_entry_without_a_site" <|
        (suite.linesOf schnorrCarriedDecl).map (fun L =>
          let bare : Layout := ⟨L.layout.module, [], []⟩
          let kept : Lines.Data deployVocab :=
            { L.toData with
              layout := bare
              wire := wireOf L.entry L.prover L.verifier bare
              recovered := [] }
          (L.toData.covers, L.compared.length, kept.covers,
            ({ kept with compared := [] } : Lines.Data deployVocab).covers)) ==
          some (true, 1, false, true)

      expect "line_slot_is_no_program_slot" <|
        readsAt suite schnorrCarriedDecl [9, 10, 3] ((⟨[], ⟨16⟩⟩ : Occurrence).under (.line ⟨7⟩)) ==
          some (.inr .undefined) &&
        readsAt suite schnorrCompactDecl [10, 3] ⟨[], ⟨16⟩⟩ == some (.inl 3) &&
        readsAt suite schnorrCompactDecl [10, 3] ((⟨[], ⟨16⟩⟩ : Occurrence).under (.line ⟨7⟩)) ==
          some (.inr .undefined) &&
        readsAt suite schnorrCompactDecl [10, 3] ((⟨[], ⟨13⟩⟩ : Occurrence).under (.line ⟨7⟩)) ==
          some (.inr .undefined) &&
        absorbsAt suite schnorrDecl ⟨[], ⟨12⟩⟩ == some true &&
        absorbsAt suite schnorrDecl ⟨[], ⟨16⟩⟩ == some false &&
        absorbsAt suite schnorrDecl ((⟨[], ⟨12⟩⟩ : Occurrence).under (.line ⟨7⟩)) == some false

      expect "bound_only_where_derived" <|
        (admittedRefusals.program.findProtocol ⟨321⟩).map (fun found =>
          (runsAndBinds admittedRefusals.program found.1 schnorrDecl 0 1 true,
            runsAndBinds admittedRefusals.program found.1 schnorrDecl 0 1 false)) ==
          some (some .bound, none)
  | _, _, _, _ =>
      expect "admit_resolution_programs" false "failed to admit refusal/linear/aborting program"

end Zkc.Core.Tests.CoreExec
