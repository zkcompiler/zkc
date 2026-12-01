import Zkc.Tests.Core.Deployment.LineHelpers

/-!
The resolution of a declaration into data (`Declaration.resolve`), which is what gives a scheme
its lines.

A refusal of the resolution names its check and, for a check of one event, the event's site,
and a row holds both: the declaration is refused for that check at that site. A row also
holds what the deployment's layers (`deploy`) answer to the same declaration: a refusal with
the rule under which the check is reported, or, where the row says so, no refusal. The rows
are data (`RefusalRow`), so that every check has a row or is named among those that have none
is a theorem about the rows themselves (`every_check_has_a_row_or_a_reason`).

Three checks have no row. That a coin's law has a signature, and that its output is the coin's
type, are given by the typing of the coin (`GivenKind.Typed`), which a shape does not carry: no
admitted program is expected to fail them, which is argued and not proved. That the law has no
operand is failed by a law with one, and no vocabulary of the tests has one. One check has a
row of another kind: that the tables cover the events is failed by no declaration of the tests,
and its row is a record altered by hand (`handRows`).

Beside the rows: the tables of a record cover the entry's events, and do not with an entry
removed; and an occurrence that a line added is at a slot of no table, so it is not absorbed
and not read as the program's value at that site.
-/

namespace Zkc.Core.Tests.Deployment

open Zkc.Core

/-- The Schnorr exchange at keys from `k` and names from `v`. -/
def schnorrRound (k v : Nat) : List (Instruction (ProtocolRaw deployVocab) (List Role)) := [
  .op ⟨k⟩ [v] (.event (.given (.coin ()) 0 []) dScalar) [],
  .op ⟨k + 1⟩ [v + 1] (.compute [0] (.row .base)) [v],
  .op ⟨k + 2⟩ [v + 2] (.event (.flow .message 0 [1]) dPoint) [v + 1],
  .op ⟨k + 3⟩ [v + 3] (.event (.given (.coin ()) 1 [0]) dScalar) [],
  .op ⟨k + 4⟩ [v + 4] (.compute [0] (.row .mul)) [v + 3, 0],
  .op ⟨k + 5⟩ [v + 5] (.compute [0] (.row .add)) [v, v + 4],
  .op ⟨k + 6⟩ [v + 6] (.event (.flow .message 0 [1]) dScalar) [v + 5],
  .op ⟨k + 7⟩ [v + 7] (.compute [1] (.row .base)) [v + 6],
  .op ⟨k + 8⟩ [v + 8] (.compute [1] (.row .scale)) [v + 3, 1],
  .op ⟨k + 9⟩ [v + 9] (.compute [1] (.row .plus)) [v + 2, v + 8],
  .op ⟨k + 10⟩ [v + 10] (.compute [1] (.row .same)) [v + 7, v + 9],
  .guard ⟨k + 11⟩ [1] (v + 10) .reject]

/-- The exchange after a message of the prover to nobody. -/
def toNobodyProto : Definition deployVocab :=
  .protocol ⟨306⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] ([.op ⟨1500⟩ [40] (.compute [0] (.row .base)) [0],
      .op ⟨1501⟩ [41] (.event (.flow .message 0 []) dPoint) [40]] ++ schnorrRound 1510 60) [])

/-- The exchange after a message of the verifier to the prover. -/
def verifierMessageProto : Definition deployVocab :=
  .protocol ⟨309⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] ([.op ⟨1801⟩ [41] (.event (.flow .message 1 [0]) dPoint) [1]] ++
      schnorrRound 1810 60) [])

/-- The exchange after a coin of the prover that the verifier hears. -/
def proverPublicProto : Definition deployVocab :=
  .protocol ⟨307⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] ([.op ⟨1600⟩ [40] (.event (.given (.coin ()) 0 [1]) dScalar) []] ++
      schnorrRound 1610 60) [])

/-- The exchange after a request of the verifier that the prover hears. -/
def heardRequestProto : Definition deployVocab :=
  .protocol ⟨310⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] ([.op ⟨1900⟩ [40] (.event (.given (.request ⟨77⟩) 1 [0]) dPoint) [1]] ++
      schnorrRound 1910 60) [])

/-- Three roles: a message of the prover to the verifier and to a third role, a coin of the
verifier, and the verifier's check. -/
def thirdGetsProto : Definition deployVocab :=
  .protocol ⟨312⟩ 3 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1, 2]⟩] []
    (.mk [0, 1] [
      .op ⟨2101⟩ [2] (.compute [0] (.row .base)) [0],
      .op ⟨2102⟩ [3] (.event (.flow .message 0 [1, 2]) dPoint) [2],
      .op ⟨2103⟩ [4] (.event (.given (.coin ()) 1 [0]) dScalar) [],
      .op ⟨2104⟩ [5] (.compute [1] (.row .same)) [3, 1],
      .guard ⟨2105⟩ [1] 5 .reject] [])

/-- One application of the fixtures' round. -/
def singleApplyProto : Definition deployVocab :=
  .protocol ⟨313⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [.op ⟨2200⟩ [] (.apply ⟨205⟩ [0, 1]) [0, 1]] [])

/-- Three roles: the prover's commitment to the verifier, and to the third role alone. -/
def toThirdProto : Definition deployVocab :=
  .protocol ⟨317⟩ 3 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1, 2]⟩] []
    (.mk [0, 1] [
      .op ⟨2601⟩ [2] (.compute [0] (.row .base)) [0],
      .op ⟨2602⟩ [3] (.event (.flow .message 0 [1]) dPoint) [2],
      .op ⟨2603⟩ [4] (.event (.flow .message 0 [2]) dPoint) [2]] [])

/-- The prover's commitment, then a request of the verifier that the prover hears; no coin. -/
def requestOnlyProto : Definition deployVocab :=
  .protocol ⟨318⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨2701⟩ [2] (.compute [0] (.row .base)) [0],
      .op ⟨2702⟩ [3] (.event (.flow .message 0 [1]) dPoint) [2],
      .op ⟨2703⟩ [4] (.event (.given (.request ⟨77⟩) 1 [0]) dPoint) [1]] [])

/-- Three roles: a coin of the prover that the third role hears, then the exchange. -/
def thirdHearsProto : Definition deployVocab :=
  .protocol ⟨319⟩ 3 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1, 2]⟩] []
    (.mk [0, 1] ([.op ⟨2800⟩ [40] (.event (.given (.coin ()) 0 [2]) dScalar) []] ++
      schnorrRound 2810 60) [])

/-- The exchange without its response: the commitment and the challenge. -/
def noResponseProto : Definition deployVocab :=
  .protocol ⟨320⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨2901⟩ [2] (.event (.given (.coin ()) 0 []) dScalar) [],
      .op ⟨2902⟩ [3] (.compute [0] (.row .base)) [2],
      .op ⟨2903⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
      .op ⟨2904⟩ [5] (.event (.given (.coin ()) 1 [0]) dScalar) []] [])

/-- The exchange with its statement held by the verifier alone. -/
def verifierOnlyProto : Definition deployVocab :=
  .protocol ⟨321⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [1]⟩] []
    (.mk [0, 1] (schnorrRound 3010 60) [])

/-- The exchange in an attempt of the verifier, the verifier's check a guard of the reason
`abort`. -/
def verifierAbortsProto : Definition deployVocab :=
  .protocol ⟨322⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .attempt ⟨3109⟩ [1] [] (.mk [50] [
        .op ⟨3110⟩ [2] (.event (.given (.coin ()) 0 []) dScalar) [],
        .op ⟨3111⟩ [3] (.compute [0] (.row .base)) [2],
        .op ⟨3112⟩ [4] (.event (.flow .message 0 [1]) dPoint) [3],
        .op ⟨3113⟩ [5] (.event (.given (.coin ()) 1 [0]) dScalar) [],
        .op ⟨3118⟩ [6] (.compute [0] (.row .mul)) [5, 0],
        .op ⟨3119⟩ [7] (.compute [0] (.row .add)) [2, 6],
        .op ⟨3120⟩ [8] (.event (.flow .message 0 [1]) dScalar) [7],
        .op ⟨3121⟩ [9] (.compute [1] (.row .base)) [8],
        .op ⟨3122⟩ [10] (.compute [1] (.row .scale)) [5, 1],
        .op ⟨3123⟩ [11] (.compute [1] (.row .plus)) [4, 10],
        .op ⟨3124⟩ [12] (.compute [1] (.row .same)) [9, 11],
        .guard ⟨3125⟩ [1] 12 .abort] [])] [])

/-- Three roles and no coin: the prover's commitment to the verifier and to the third role,
and the verifier's check. -/
def thirdAuthoredProto : Definition deployVocab :=
  .protocol ⟨324⟩ 3 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1, 2]⟩] []
    (.mk [0, 1] [
      .op ⟨3301⟩ [2] (.compute [0] (.row .base)) [0],
      .op ⟨3302⟩ [3] (.event (.flow .message 0 [1, 2]) dPoint) [2],
      .op ⟨3303⟩ [5] (.compute [1] (.row .same)) [3, 1],
      .guard ⟨3304⟩ [1] 5 .reject] [])

/-- The same with two roles. -/
def twoAuthoredProto : Definition deployVocab :=
  .protocol ⟨325⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨3401⟩ [2] (.compute [0] (.row .base)) [0],
      .op ⟨3402⟩ [3] (.event (.flow .message 0 [1]) dPoint) [2],
      .op ⟨3403⟩ [5] (.compute [1] (.row .same)) [3, 1],
      .guard ⟨3404⟩ [1] 5 .reject] [])

/-- Two roles and no coin: the prover's commitment to nobody, then to the verifier, and the
verifier's check. -/
def authoredToNobodyProto : Definition deployVocab :=
  .protocol ⟨329⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨3801⟩ [2] (.compute [0] (.row .base)) [0],
      .op ⟨3802⟩ [4] (.event (.flow .message 0 []) dPoint) [2],
      .op ⟨3803⟩ [3] (.event (.flow .message 0 [1]) dPoint) [2],
      .op ⟨3804⟩ [5] (.compute [1] (.row .same)) [3, 1],
      .guard ⟨3805⟩ [1] 5 .reject] [])

/-- Two roles and no input: the second holds a guard of the reason `abort` on a literal. -/
def literalAbortProto : Definition deployVocab :=
  .protocol ⟨326⟩ 2 [] []
    (.mk [] [.op ⟨3501⟩ [0] (.compute [1] (.literal .bool [1])) [],
      .guard ⟨3502⟩ [1] 0 .abort] [])

/-- An attempt of the prover: the exchange, then that protocol applied with its second role the
prover. -/
def abortOnProverProto : Definition deployVocab :=
  .protocol ⟨327⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [.attempt ⟨3609⟩ [0] [] (.mk [50]
      (schnorrRound 3610 60 ++ [.op ⟨3600⟩ [] (.apply ⟨326⟩ [1, 0]) []]) [])] [])

def refusalProgram : NamedProgram deployVocab where
  definitions := suiteAndLayoutDefs ++ [toNobodyProto, verifierMessageProto, proverPublicProto,
    heardRequestProto, thirdGetsProto, subRoundProto, singleApplyProto, toThirdProto,
    requestOnlyProto, thirdHearsProto, noResponseProto, verifierOnlyProto, verifierAbortsProto,
    thirdAuthoredProto, twoAuthoredProto, literalAbortProto, abortOnProverProto,
    authoredToNobodyProto]

def admittedRefusals : Admitted deployVocab :=
  (admit refusalProgram noAssociation).toOption.get (by decide +kernel)

/-- A record type that is linear. -/
def dLinear : Ty DeployType := .record ⟨77⟩ true .nil

/-- A function with a guard of the reason `abort`. -/
def abortingFn : Definition deployVocab :=
  .fn ⟨390⟩ [.bool] [] true Summary.empty (.mk [0] [.guard ⟨1⟩ () 0 .abort] [])

/-- The exchange with a linear input of the prover, which it returns. -/
def linearWitnessProto : Definition deployVocab :=
  .protocol ⟨391⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩, ⟨dLinear, [0]⟩] [⟨dLinear, [0]⟩]
    (.mk [0, 1, 2] (schnorrRound 4010 60) [2])

/-- The exchange with a linear input that both hold, which is returned. -/
def linearStatementProto : Definition deployVocab :=
  .protocol ⟨392⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩, ⟨dLinear, [0, 1]⟩] [⟨dLinear, [0, 1]⟩]
    (.mk [0, 1, 2] (schnorrRound 4110 60) [2])

/-- A function to a sequence of linear records: a layout's write whose unit is linear. -/
def linearUnitFn : Definition deployVocab :=
  .fn ⟨393⟩ [.seq dLinear none] [.seq dLinear none] false Summary.empty (.mk [0] [] [0])

/-- The fixtures' functions with the exchange and with what has a linear type. -/
def admittedLinear : Admitted deployVocab :=
  (admit ⟨suiteAndLayoutDefs ++ [linearUnitFn, schnorrProto, linearWitnessProto,
    linearStatementProto]⟩ noAssociation).toOption.get (by decide +kernel)

/-- The fixtures' functions with the exchange and a function that aborts. -/
def admittedAborting : Admitted deployVocab :=
  (admit ⟨suiteAndLayoutDefs ++ [abortingFn, schnorrProto]⟩ noAssociation).toOption.get
    (by decide +kernel)

/-- The rule of a refusal of the deployment's layers. -/
def ruleOf {V : Vocabulary} {α : Type} : Except (List (ProgramRefusal V)) α → Option Rule
  | .error (refusal :: _) => some refusal.rule
  | _ => none

/-- The check of a refusal of the resolution, with its site. -/
def refusalOf {α : Type} :
    Except Resolution.Refusal α → Option (Resolution.Check × Option Site)
  | .error refusal => some (refusal.check, refusal.site)
  | .ok _ => none

/-- **A row of the resolution's refusals**: the check that a declaration is refused for, with
the site of the event where the check is of one event; what the resolution answered; and what
the deployment's layers answered to the same declaration, with whether they refuse it. -/
structure RefusalRow where
  check : Resolution.Check
  site : Option Site
  answered : Option (Resolution.Check × Option Site)
  layersRefuse : Bool
  layers : Option Rule

/-- The row holds: the resolution refuses for the check at the site, and the layers refuse
with the rule under which the check is reported, or accept where the row says that they do. -/
def RefusalRow.holds (row : RefusalRow) : Bool :=
  decide (row.answered = some (row.check, row.site)) &&
    decide (row.layers = if row.layersRefuse then some row.check.rule else none)

/-- The row of a declaration over the fixtures' vocabulary. -/
def refused (a : Admitted deployVocab) (declaration : Declaration) (check : Resolution.Check)
    (site : Option Site := none) (layersRefuse : Bool := true) : RefusalRow :=
  ⟨check, site, refusalOf (declaration.resolve deployEncoder a), layersRefuse,
    ruleOf (deploy deployEncoder a declaration)⟩

/-- The row of a declaration over the vocabulary with two laws. -/
def refusedTwoLaw (declaration : Declaration) (check : Resolution.Check)
    (site : Option Site := none) (layersRefuse : Bool := true) : RefusalRow :=
  ⟨check, site, refusalOf (declaration.resolve twoLawEncoder admittedTwoLaw), layersRefuse,
    ruleOf (deploy twoLawEncoder admittedTwoLaw declaration)⟩

/-- The row of a record made by hand, given the check that gives a record its propositions.
The layers are not asked. -/
def refusedByHand (data : Option (Lines.Data deployVocab)) (check : Resolution.Check) :
    RefusalRow :=
  ⟨check, none, data.bind fun D => refusalOf D.checked, false, none⟩

/-- A site of the entry itself, under no application. -/
def top (key : Nat) : Option Site := some ⟨[], ⟨key⟩⟩

/-- The resolution gives the declaration its lines. -/
def resolves (a : Admitted deployVocab) (declaration : Declaration) : Bool :=
  ((declaration.resolve deployEncoder a).toOption.join).isSome

/-- The kinds of three roles, the third offline. -/
def thirdOffline : List RoleKind := [.online, .online, .offline]

/-- The fixtures' suite without one of its members. -/
def noPointSuite : ModuleRef where
  members := [(SuiteSlot.start, ⟨100⟩), (SuiteSlot.absorb, ⟨101⟩), (SuiteSlot.encode, ⟨102⟩),
    (SuiteSlot.derive, ⟨104⟩)]
def noScalarSuite : ModuleRef where
  members := [(SuiteSlot.start, ⟨100⟩), (SuiteSlot.absorb, ⟨101⟩), (SuiteSlot.encode, ⟨103⟩),
    (SuiteSlot.derive, ⟨104⟩)]
def noDeriveSuite : ModuleRef where
  members := [(SuiteSlot.start, ⟨100⟩), (SuiteSlot.absorb, ⟨101⟩), (SuiteSlot.encode, ⟨102⟩),
    (SuiteSlot.encode, ⟨103⟩)]
def noAbsorbSuite : ModuleRef where
  members := [(SuiteSlot.start, ⟨100⟩), (SuiteSlot.encode, ⟨102⟩), (SuiteSlot.encode, ⟨103⟩),
    (SuiteSlot.derive, ⟨104⟩)]

/-- The fixtures' layout without its read of a scalar, and without its equality. -/
def noScalarReadLayout : ModuleRef where
  members := [(LayoutSlot.write, ⟨102⟩), (LayoutSlot.write, ⟨103⟩), (LayoutSlot.read, ⟨106⟩),
    (LayoutSlot.equal, ⟨107⟩)]
def noEqualLayout : ModuleRef where
  members := [(LayoutSlot.write, ⟨102⟩), (LayoutSlot.write, ⟨103⟩), (LayoutSlot.read, ⟨105⟩),
    (LayoutSlot.read, ⟨106⟩)]

/-- A layout whose write gives a sequence of linear records. -/
def linearUnitLayout : ModuleRef where
  members := [(LayoutSlot.write, ⟨393⟩)]

/-- The second vocabulary's suite with a member for a coin bound to no law, beside the members
of its two laws. -/
def twoLawSuiteBoundAndFree : ModuleRef where
  members := twoLawSuite.members ++ [(SuiteSlot.derive, ⟨104⟩)]
  lawMembers := twoLawSuite.lawMembers

/-- The same with the law `uniform` bound to the suite's encoder, a definition of another
signature. -/
def twoLawSuiteMisbound : ModuleRef where
  members := twoLawSuite.members ++ [(SuiteSlot.derive, ⟨104⟩)]
  lawMembers := [
    (SuiteSlot.derive, twoLawEncoder.lawKey .uniform, ⟨102⟩),
    (SuiteSlot.derive, twoLawEncoder.lawKey .nonzero, ⟨105⟩)]

/-- **The declaration's fields, the roles, the scope and the session**: an entry that is no
protocol; a context; an interactive scheme with a layout, and with a retry; an authored scheme
with a sampler, with one online role, with a retry of bound zero, without a layout; a derived
scheme with one online role, without a layout, with a retry of bound zero; a session's tag
that is empty, and one with a number that is no byte. -/
def declarationRows : List RefusalRow := [
  refused admittedSuite { schnorrDecl with entry := ⟨999⟩ } .entry,
  refused admittedSuite { schnorrDecl with context := [⟨99⟩] } .fields,
  refused admittedSuite { interactiveDecl with layout := some ⟨toyLayoutModule, [], []⟩ }
    .interactiveFields,
  refused admittedSuite { interactiveDecl with retry := some (2, ⟨[], ⟨409⟩⟩) } .interactiveScope,
  refused admittedSuite { authoredDecl with samples := some ⟨109⟩ } .authoredSampler,
  refused admittedSuite { authoredDecl with kinds := [.online, .offline] } .roles,
  refused admittedSuite { authoredDecl with retry := some (0, ⟨[], ⟨409⟩⟩) } .scope,
  refused admittedSuite { authoredDecl with layout := none } .layout,
  refused admittedSuite { schnorrDecl with kinds := [.online, .offline] } .roles,
  refused admittedSuite { schnorrDecl with layout := none } .layout,
  refused admittedSuite { retrySchnorrDecl with retry := some (0, ⟨[], ⟨409⟩⟩) } .scope,
  refused admittedSuite { schnorrDecl with construction := .derived toySuite (some []) }
    .sessionTag,
  refused admittedSuite { schnorrDecl with construction := .derived toySuite (some [300]) }
    .sessionBytes]

theorem resolution_refuses_declarations : declarationRows.all (·.holds) = true := by
  decide +kernel

/-- **The roles are not chosen**: a message of the verifier to the prover, and a coin of the
prover that the verifier hears, leave no role that alone gives or alone is heard, for a derived
scheme and for an authored one. -/
def roleRows : List RefusalRow := [
  refused admittedRefusals { schnorrDecl with entry := ⟨309⟩ } .roles,
  refused admittedRefusals { schnorrDecl with entry := ⟨307⟩ } .roles,
  refused admittedRefusals { authoredDecl with entry := ⟨309⟩ } .roles]

theorem resolution_refuses_unchosen_roles : roleRows.all (·.holds) = true := by
  decide +kernel

/-- **The suite's members and the sampler**: no start; no absorption; no encoder for the
statement's point; no encoder for a message that is absorbed (the looped scheme's response, a
scalar, at its site); no member for the law of the challenge, at the challenge's site; a
sampler of another signature than the nonce's, at the nonce's site; a sampler that is a
protocol, and one that is no definition; a sampler where the prover holds a linear input. In
the vocabulary with two laws: a suite without the member of one law, at that law's coin. -/
def suiteRows : List RefusalRow := [
  refused admittedSuite { schnorrDecl with construction := .derived toyIdealOnlySuite none }
    .suiteStart,
  refused admittedSuite { schnorrDecl with construction := .derived noAbsorbSuite none }
    .suiteAbsorb,
  refused admittedSuite { schnorrDecl with construction := .derived noPointSuite none }
    .statementEncoder,
  refused admittedSuite { loopSchnorrDecl with construction := .derived noScalarSuite none }
    .messageEncoder (top 816),
  refused admittedSuite { schnorrDecl with construction := .derived noDeriveSuite none }
    .lawMember (top 13),
  refused admittedSuite { schnorrDecl with samples := some ⟨102⟩ } .samplerSignature (top 10),
  refused admittedSuite { schnorrDecl with samples := some ⟨200⟩ } .sampler,
  refused admittedSuite { schnorrDecl with samples := some ⟨9999⟩ } .sampler,
  refused admittedLinear { schnorrDecl with entry := ⟨391⟩, samples := some ⟨109⟩ }
    .samplerInputs,
  refusedTwoLaw { twoLawDecl with construction := .derived twoLawSuiteIncomplete none }
    .lawMember (top 12)]

theorem resolution_refuses_suites : suiteRows.all (·.holds) = true := by
  decide +kernel

/-- **The layout**: a unit that is linear; no read for a scalar, refused at the first value of
that type that the proof holds: the response where the layout is read as it comes, and the
carried challenge, which is before it, where the commitment is recovered; no equality for a
carried coin, read either way; no read for a carried coin where no message lacks one (the
exchange without its response); a statement with a linear type under a recovery; a definition
that recovers of another signature. -/
def layoutRows : List RefusalRow := [
  refused admittedLinear { schnorrDecl with layout := some ⟨linearUnitLayout, [], []⟩ }
    .layoutUnit,
  refused admittedSuite { schnorrDecl with layout := some ⟨noScalarReadLayout, [], []⟩ }
    .written (top 16),
  refused admittedSuite
    { schnorrDecl with
      layout := some ⟨noScalarReadLayout, [⟨[], ⟨13⟩⟩], [(⟨[], ⟨12⟩⟩, ⟨108⟩)]⟩ }
    .written (top 13),
  refused admittedSuite { schnorrDecl with layout := some ⟨noEqualLayout, [⟨[], ⟨13⟩⟩], []⟩ }
    .compared (top 13),
  refused admittedSuite
    { schnorrDecl with layout := some ⟨noEqualLayout, [⟨[], ⟨13⟩⟩], [(⟨[], ⟨12⟩⟩, ⟨108⟩)]⟩ }
    .compared (top 13),
  refused admittedRefusals
    { schnorrDecl with entry := ⟨320⟩, layout := some ⟨noScalarReadLayout, [⟨[], ⟨2904⟩⟩], []⟩ }
    .written (top 2904),
  refused admittedLinear
    { schnorrDecl with
      entry := ⟨392⟩,
      layout := some ⟨toyLayoutModule, [⟨[], ⟨4113⟩⟩], [(⟨[], ⟨4112⟩⟩, ⟨108⟩)]⟩ }
    .recoveryInputs,
  refused admittedSuite
    { schnorrDecl with layout := some ⟨toyLayoutModule, [⟨[], ⟨13⟩⟩], [(⟨[], ⟨12⟩⟩, ⟨102⟩)]⟩ }
    .recovery (top 12)]

theorem resolution_refuses_layouts : layoutRows.all (·.holds) = true := by
  decide +kernel

/-- **Who takes part in an event**, each at the event's site. For a derived scheme: a message
of the prover to nobody, a coin of the prover that a third role hears, a request of the
verifier that the prover hears. For an authored scheme: a message of the prover to a third
role alone, and to nobody; a coin that a role hears (the challenge of the derived exchange);
and a request that a role hears and does not own. -/
def eventRows : List RefusalRow := [
  refused admittedRefusals { schnorrDecl with entry := ⟨306⟩ } .message (top 1501),
  refused admittedRefusals { schnorrDecl with entry := ⟨319⟩, kinds := thirdOffline }
    .coin (top 2800),
  refused admittedRefusals { schnorrDecl with entry := ⟨310⟩ } .request (top 1900),
  refused admittedRefusals { authoredDecl with entry := ⟨317⟩, kinds := thirdOffline }
    .message (top 2603),
  refused admittedRefusals { authoredDecl with entry := ⟨329⟩ } .message (top 3802),
  refused admittedSuite { authoredDecl with entry := ⟨200⟩ } .coin (top 13),
  refused admittedRefusals { authoredDecl with entry := ⟨318⟩ } .request (top 2703)]

theorem resolution_refuses_events : eventRows.all (·.holds) = true := by
  decide +kernel

/-- **The scope and the layout's sites** (the declarations that the layers' own tests refuse,
`Tests/Core/Deployment/Refusals.lean`, with the fields): a role's kind missing; a grind, a
commitment, a pin; an interactive scheme with a sampler, with one online role, with a prover
that is no role; a retry of an attempt that the verifier owns, and with a guard of the reason
`abort` outside it; a carried site that is no event's, one twice, and one that is a message's;
a recovered site that is no event's, one twice, and one that is a coin's; a recovery under a
shape with a choice. -/
def scopeAndSiteRows : List RefusalRow := [
  refused admittedSuite { schnorrDecl with kinds := [.online] } .fields,
  refused admittedSuite { schnorrDecl with grinds := [⟨8, []⟩] } .fields,
  refused admittedSuite { schnorrDecl with commits := [⟨⟨1⟩, ⟨[], []⟩, none, none⟩] } .fields,
  refused admittedSuite { schnorrDecl with pins := [⟨⟨[], ⟨12⟩⟩, ⟨1⟩, [0]⟩] } .fields,
  refused admittedSuite { interactiveDecl with samples := some ⟨109⟩ } .interactiveFields,
  refused admittedSuite { interactiveDecl with kinds := [.online, .offline] }
    .interactiveFields,
  refused admittedSuite { interactiveDecl with prover := some 7 } .interactiveFields,
  refused admittedSuite { schnorrDecl with entry := ⟨208⟩, retry := some (4, ⟨[], ⟨909⟩⟩) }
    .scope,
  refused admittedSuite { schnorrDecl with entry := ⟨209⟩, retry := some (4, ⟨[], ⟨940⟩⟩) }
    .scope,
  refused admittedSuite
    { schnorrDecl with layout := some ⟨toyLayoutModule, [⟨[], ⟨999⟩⟩], []⟩ } .layoutSites,
  refused admittedSuite
    { schnorrDecl with layout := some ⟨toyLayoutModule, [⟨[], ⟨13⟩⟩, ⟨[], ⟨13⟩⟩], []⟩ }
    .layoutSites,
  refused admittedSuite
    { schnorrDecl with layout := some ⟨toyLayoutModule, [⟨[], ⟨12⟩⟩], []⟩ } .layoutSites,
  refused admittedSuite
    { schnorrDecl with
      layout := some ⟨toyLayoutModule, [⟨[], ⟨13⟩⟩], [(⟨[], ⟨999⟩⟩, ⟨108⟩)]⟩ }
    .layoutSites,
  refused admittedSuite
    { schnorrDecl with
      layout := some ⟨toyLayoutModule, [⟨[], ⟨13⟩⟩],
        [(⟨[], ⟨12⟩⟩, ⟨108⟩), (⟨[], ⟨12⟩⟩, ⟨108⟩)]⟩ }
    .layoutSites,
  refused admittedSuite
    { schnorrDecl with layout := some ⟨toyLayoutModule, [], [(⟨[], ⟨13⟩⟩, ⟨108⟩)]⟩ }
    .layoutSites,
  refused admittedSuite
    { branchingStreamingDecl with
      layout := some ⟨toyLayoutModule, [⟨[], ⟨513⟩⟩], [(⟨[], ⟨512⟩⟩, ⟨108⟩)]⟩ }
    .layoutSites]

theorem resolution_refuses_scopes_and_sites : scopeAndSiteRows.all (·.holds) = true := by
  decide +kernel

/-- **What the resolution refuses and the layers accept.** A third role that is offline, in a
derived scheme and in an authored one: it gets the prover's message under the layers, and no
role of the scheme would run its part. The exchange in an attempt of the verifier, with the
verifier's check a guard of the reason `abort`: a typed protocol has such a guard inside an
attempt only of the attempt's owner (`Shape.attemptsOwned`), so what is left for a scheme with
a proof is whose attempt it is. The exchange in a program with a function that has a guard of
that reason, which no role calls. The exchange with its statement held by the verifier alone,
in a derived scheme: the transcript absorbs what both hold, so that statement would decide the
verdict and bind no challenge. And, in the vocabulary with two laws, the law `uniform` bound
to the suite's encoder, a definition of another signature: the layers take the member bound to
no law in its place. -/
def closedRows : List RefusalRow := [
  refused admittedRefusals { schnorrDecl with entry := ⟨312⟩, kinds := thirdOffline } .online
    none false,
  refused admittedRefusals { authoredDecl with entry := ⟨324⟩, kinds := thirdOffline } .online
    none false,
  refused admittedRefusals { schnorrDecl with entry := ⟨322⟩ } .abortOwner none false,
  refused admittedAborting schnorrDecl .functions none false,
  refused admittedRefusals { schnorrDecl with entry := ⟨321⟩ } .bound none false,
  refusedTwoLaw { twoLawDecl with construction := .derived twoLawSuiteMisbound none }
    .lawMember (top 11) false]

theorem resolution_refuses_what_the_layers_accept : closedRows.all (·.holds) = true := by
  decide +kernel

/-- **A record made by hand is checked.** The data of the scheme with its commitment recovered,
with a written entry removed, does not cover its events; the data of the Schnorr scheme with a
role's kind changed has a role that is not online, with a retry of bound zero is out of scope,
and with a carried site that is no event's has a site that the layout cannot carry. -/
def handRows : List RefusalRow := [
  refusedByHand ((linesOf schnorrCompactDecl).map fun L =>
    { L.toData with written := L.written.drop 1 }) .covered,
  refusedByHand ((linesOf schnorrDecl).map fun L =>
    { L.toData with declaration := { L.declaration with kinds := [.online, .offline] } })
    .online,
  refusedByHand ((linesOf schnorrDecl).map fun L =>
    { L.toData with declaration := { L.declaration with retry := some (0, ⟨[], ⟨409⟩⟩) } })
    .scope,
  refusedByHand ((linesOf schnorrDecl).map fun L =>
    { L.toData with layout := ⟨toyLayoutModule, [⟨[], ⟨999⟩⟩], []⟩ }) .layoutSites]

theorem a_record_by_hand_is_checked : handRows.all (·.holds) = true := by
  decide +kernel

/-- **The declarations beside the rows resolve**, each differing from a refused one in the one
respect: the exchange without its response under the fixtures' layout with its coin carried;
the authored protocol with two roles; the retried fixture, whose attempt and guard are the
prover's, and the exchange followed by a callee whose second role holds a guard of the reason
`abort`, applied with that role the prover; the Schnorr scheme, and the same program's linear
fixtures with no sampler and no recovery; the data of a resolved scheme, unchanged; and, in the
vocabulary with two laws, a suite with a member for each law and one bound to no law. -/
theorem resolution_accepts_the_controls :
    resolves admittedRefusals
      { schnorrDecl with entry := ⟨320⟩, layout := some ⟨toyLayoutModule, [⟨[], ⟨2904⟩⟩], []⟩ }
      = true ∧
    resolves admittedRefusals { authoredDecl with entry := ⟨325⟩ } = true ∧
    resolves admittedSuite retrySchnorrDecl = true ∧
    resolves admittedRefusals { schnorrDecl with entry := ⟨327⟩ } = true ∧
    resolves admittedSuite schnorrDecl = true ∧
    resolves admittedLinear schnorrDecl = true ∧
    resolves admittedLinear { schnorrDecl with entry := ⟨391⟩ } = true ∧
    (linesOf schnorrDecl).map (fun L => L.toData.checked.toOption.isSome) = some true ∧
    ((Declaration.resolve twoLawEncoder admittedTwoLaw
      { twoLawDecl with construction := .derived twoLawSuiteBoundAndFree none }).toOption.join
      ).isSome = true := by
  decide +kernel

/-- Every row. -/
def refusalRows : List RefusalRow :=
  declarationRows ++ roleRows ++ suiteRows ++ layoutRows ++ eventRows ++ scopeAndSiteRows ++
    closedRows ++ handRows

/-- The checks that have no row: that a coin's law has a signature and that its output is the
coin's type, which the coin's typing is expected to give (`GivenKind.Typed`; not proved); and
that the law has no operand, which a law with one fails, and no vocabulary of the tests has
one. -/
def checksWithoutARow : List Resolution.Check := [.law, .lawType, .lawOperands]

/-- **Every check of the resolution has a row or is named among those that have none**, and no
check is both: of the 35 checks, the 67 rows are of 32. -/
theorem every_check_has_a_row_or_a_reason :
    Resolution.Check.all.all (fun check =>
      refusalRows.any (·.check == check) != checksWithoutARow.contains check) = true ∧
    Resolution.Check.all.length = 35 ∧ refusalRows.length = 67 := by
  decide +kernel

/-- **The rule under which each check is reported**, for the checks of one kind each: a member
that is missing, a participant, a scope, a linear type, a session's tag, and a law. -/
theorem checks_are_reported_under_the_cores_rules :
    [Resolution.Check.written, .message, .scope, .layoutUnit, .sessionTag, .law,
      .lawOperands].map (·.rule) =
      [.callee, .protocol, .attempt, .linear, .literal, .row, .operands] := by
  decide

/-- A carried coin in a loop, under an application made twice, the second of two coins in a
row, and in an arm of a choice. -/
def loopCarriedDecl : Declaration :=
  { loopSchnorrDecl with key := ⟨80⟩, layout := some ⟨toyLayoutModule, [⟨[], ⟨813⟩⟩], []⟩ }
def applyCarriedDecl : Declaration :=
  { doubleApplyDecl with key := ⟨81⟩, layout := some ⟨toyLayoutModule, [⟨[⟨740⟩], ⟨713⟩⟩], []⟩ }
def secondCarriedDecl : Declaration :=
  { multiDrawDecl with key := ⟨82⟩, layout := some ⟨toyLayoutModule, [⟨[], ⟨314⟩⟩], []⟩ }
def choiceCarriedDecl : Declaration :=
  { branchingStreamingDecl with
    key := ⟨83⟩, layout := some ⟨toyLayoutModule, [⟨[], ⟨513⟩⟩], []⟩ }

/-- One application of the round, its coin carried and its commitment recovered. -/
def applyRecoveredDecl : Declaration :=
  { schnorrDecl with
    key := ⟨85⟩, entry := ⟨313⟩,
    layout := some ⟨toyLayoutModule, [⟨[⟨2200⟩], ⟨713⟩⟩], [(⟨[⟨2200⟩], ⟨712⟩⟩, ⟨108⟩)]⟩ }

def loopCarriedDeployed : Deployed deployVocab :=
  (deploy deployEncoder admittedSuite loopCarriedDecl).toOption.get (by decide +kernel)
def applyCarriedDeployed : Deployed deployVocab :=
  (deploy deployEncoder admittedSuite applyCarriedDecl).toOption.get (by decide +kernel)
def secondCarriedDeployed : Deployed deployVocab :=
  (deploy deployEncoder admittedSuite secondCarriedDecl).toOption.get (by decide +kernel)
def choiceCarriedDeployed : Deployed deployVocab :=
  (deploy deployEncoder admittedSuite choiceCarriedDecl).toOption.get (by decide +kernel)
def applyRecoveredDeployed : Deployed deployVocab :=
  (deploy deployEncoder admittedRefusals applyRecoveredDecl).toOption.get (by decide +kernel)

/-- **Where a slot is not a site at the top.** The tables are by slot, and a told value is
looked up at the slot of its coin: a carried coin in a loop, under an application made twice,
the second of two coins in a row, and in an arm of a choice; and a message recovered under an
application, with the coin of that application carried, at two witnesses. Each deploys, and
the proof and the verdicts are the layers'. -/
theorem lines_slots_below_the_top :
    toyRow admittedSuite loopCarriedDecl loopCarriedDeployed = true ∧
    toyRow admittedSuite applyCarriedDecl applyCarriedDeployed = true ∧
    toyRow admittedSuite secondCarriedDecl secondCarriedDeployed = true ∧
    toyRow admittedSuite choiceCarriedDecl choiceCarriedDeployed = true ∧
    toyRow admittedRefusals applyRecoveredDecl applyRecoveredDeployed = true ∧
    toyRowAt admittedRefusals applyRecoveredDecl applyRecoveredDeployed 2 4 = true := by
  decide +kernel

/-- **What the tables hold, and that the proposition can fail.** The scheme with its commitment
recovered: two written entries (the carried challenge and the response), one compared, one
recovered, and the proof read in the order of the sites `13`, `16`. The data covers the
entry's events, and does not with a written entry removed; the data of the scheme that derives
its samples does not with its sampled entry removed. -/
theorem resolution_tables :
    (linesOf schnorrCompactDecl).map (fun L =>
      (L.written.length, L.compared.length, L.recovered.length,
        L.wire.map fun entry => entry.1.site.key.number)) = some (2, 1, 1, [13, 16]) ∧
    (linesOf schnorrCompactDecl).map (fun L =>
      (L.toData.covers,
        ({ L.toData with written := L.written.drop 1 } : Lines.Data deployVocab).covers)) =
      some (true, false) ∧
    (linesOf schnorrSamplesDecl).map (fun L =>
      (L.sampled.length, ({ L.toData with sampled := [] } : Lines.Data deployVocab).covers)) =
      some (1, false) ∧
    (linesOf schnorrDecl).map (fun L =>
      L.derived.map fun d => (d.statement.length, d.absorbed.length, d.derived.length)) =
      some (some (1, 1, 1)) := by
  decide +kernel

/-- **Each part of the proposition can fail**: the data of the scheme with its commitment
recovered does not cover its events with the absorbed entry removed, with the derived one, with
the statement's encoder, with the compared entry, or with the recovered one; and the data of
the Schnorr scheme does not with another read order. -/
theorem resolution_covers_each_table :
    (linesOf schnorrCompactDecl).map (fun L =>
      let D := L.toData
      [({ D with derived := D.derived.map fun d => { d with absorbed := [] } } :
          Lines.Data deployVocab).covers,
        ({ D with derived := D.derived.map fun d => { d with derived := [] } } :
          Lines.Data deployVocab).covers,
        ({ D with derived := D.derived.map fun d => { d with statement := [] } } :
          Lines.Data deployVocab).covers,
        ({ D with compared := [] } : Lines.Data deployVocab).covers,
        ({ D with recovered := [] } : Lines.Data deployVocab).covers]) =
      some [false, false, false, false, false] ∧
    (linesOf schnorrDecl).map (fun L =>
      (L.toData.covers,
        ({ L.toData with wire := [(Slot.ofSite ⟨[], ⟨1⟩⟩, dScalar)], recovered := [] } :
          Lines.Data deployVocab).covers)) = some (true, false) := by
  decide +kernel

/-- What the transport of a scheme reads at an occurrence, from a proof opened: the value as a
number, or the stop. -/
def readsAt (declaration : Declaration) (proof : List Nat) (at_ : Occurrence) :
    Option (Nat ⊕ Stop) :=
  (linesOf declaration).bind fun L =>
    (asUnits deployModel L proof).bind fun units =>
      match (L.transport deployModel []).opened units with
      | .error _ => none
      | .ok r =>
          match (L.transport deployModel []).read r at_ dScalar with
          | .ok out => some (.inl (out.1 : Nat))
          | .error why => some (.inr why)

/-- Whether the telling line of a scheme absorbs a message of a point at an occurrence. -/
def absorbsAt (declaration : Declaration) (at_ : Occurrence) : Option Bool :=
  (linesOf declaration).bind fun L =>
    L.derived.map fun d => (d.telling deployModel L).absorbs at_.slot .message dPoint

/-- **What a line adds is not the program's event at that site.** The response of the Schnorr
scheme is at the site `16`: read whole, the transport gives the value read for it, `3`; at the
same site under the frame of a line, and at the carried coin's site under one, there is no
entry and the read stops `undefined`, where a table by site would give the response and the
carried challenge. Read as it comes it stops alike: the layout's member for a message is the
resolution's entry at its slot, and a line's message has none until its line gives one. The
transcript absorbs the commitment at its site and not what a line adds there. -/
theorem line_slot_is_no_program_slot :
    readsAt schnorrCarriedDecl [9, 10, 3] ((⟨[], ⟨16⟩⟩ : Occurrence).under (.line ⟨7⟩)) =
      some (.inr .undefined) ∧
    readsAt schnorrCompactDecl [10, 3] ⟨[], ⟨16⟩⟩ = some (.inl 3) ∧
    readsAt schnorrCompactDecl [10, 3] ((⟨[], ⟨16⟩⟩ : Occurrence).under (.line ⟨7⟩)) =
      some (.inr .undefined) ∧
    readsAt schnorrCompactDecl [10, 3] ((⟨[], ⟨13⟩⟩ : Occurrence).under (.line ⟨7⟩)) =
      some (.inr .undefined) ∧
    absorbsAt schnorrDecl ⟨[], ⟨12⟩⟩ = some true ∧
    absorbsAt schnorrDecl ((⟨[], ⟨12⟩⟩ : Occurrence).under (.line ⟨7⟩)) = some false := by
  decide +kernel

/-!
The places where the resolution refuses that no declaration above reaches, each with why:

- a linear type among the prover's held inputs with derived samples, among what a layout that
  is read whole reads, or as the layout's unit (four places, the unit's twice): no vocabulary
  of the tests has a linear type.
- a coin whose law has no signature, has operands (two places), or gives another type than the
  coin's: the tests' laws have a signature with no operand, and a typed program gives a coin
  the type of its law.
- the prover and the verifier the same role (two places): the choice of the roles gives two
  different online roles.
- the scope of the retry and the layout's sites, where the record is given its propositions
  (two places): both were checked before the tables were made, and the record is made of what
  passed.
- the proposition that the tables cover the entry's events, there (one place): the resolution
  adds an entry for every event that the proposition asks one for. This is not proved; the
  proposition is seen to fail on a record with an entry removed (`resolution_tables`,
  `resolution_covers_each_table`).

And one place that a row reaches without holding it: a coin that a role other than the prover
hears, in a derived scheme. With two roles such a coin leaves the roles unchosen, and with
three the scheme has a role that is not online, which is refused afterwards with the same
rule; so the row for it would not notice the place gone.
-/

end Zkc.Core.Tests.Deployment
