import Zkc.Tests.Core.Deployment.LineHelpers

/-!
The resolution of a declaration into data (`Declaration.resolve`), against the deployment's
layers (`deploy`).

The resolution makes the checks of `deploy` itself and `Declaration.lines` keeps `deploy` in
front of it while the layers exist. These tests are what the removal of that guard rests on:
for each place where `deploy` refuses, a declaration that differs from one that deploys in the
one respect that the place checks, refused by `deploy` and by the resolution alone, with one
rule; the places that no declaration over the tests' vocabularies reaches are named at the end.
A row with the rule `callee` for a member that a module lacks does not tell which of two things
refused: the lookup, or the proposition that the tables cover the shape's events, which
refuses with the same rule where a lookup is skipped (seen once, with the lookup of the
layout's members made to skip a miss); the proposition has controls of its own
(`resolution_tables`).
Beside them: the fixtures resolve; a guard held by a third role is refused by the resolution
and accepted by `deploy`; the tables of a record cover the entry's events, and do not with an
entry removed; and an occurrence that a line added is at a slot of no table, so it is not
absorbed and not read as the program's value at that site.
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

/-- Three roles: a message of the prover to the verifier and to a third role; the verifier
checks it, and the third role holds a guard that always rejects. -/
def thirdGuardProto : Definition deployVocab :=
  .protocol ⟨311⟩ 3 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1, 2]⟩] []
    (.mk [0, 1] [
      .op ⟨2001⟩ [2] (.compute [0] (.row .base)) [0],
      .op ⟨2002⟩ [3] (.event (.flow .message 0 [1, 2]) dPoint) [2],
      .op ⟨2003⟩ [4] (.event (.given (.coin ()) 1 [0]) dScalar) [],
      .op ⟨2004⟩ [5] (.compute [1] (.row .same)) [3, 1],
      .guard ⟨2005⟩ [1] 5 .reject,
      .op ⟨2006⟩ [6] (.compute [2] (.literal .bool [0])) [],
      .guard ⟨2007⟩ [2] 6 .reject] [])

/-- The same without the third role's guard. -/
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

/-- Two roles and no input: the second holds a guard on a literal. -/
def literalGuardProto : Definition deployVocab :=
  .protocol ⟨314⟩ 2 [] []
    (.mk [] [.op ⟨2301⟩ [0] (.compute [1] (.literal .bool [1])) [],
      .guard ⟨2302⟩ [1] 0 .reject] [])

/-- Three roles: the exchange, then the guarded protocol applied with its second role the
verifier. -/
def guardOnVerifierProto : Definition deployVocab :=
  .protocol ⟨315⟩ 3 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] (schnorrRound 2410 60 ++ [.op ⟨2400⟩ [] (.apply ⟨314⟩ [0, 1]) []]) [])

/-- The same with its second role the third role. -/
def guardOnThirdProto : Definition deployVocab :=
  .protocol ⟨316⟩ 3 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] (schnorrRound 2510 60 ++ [.op ⟨2500⟩ [] (.apply ⟨314⟩ [0, 2]) []]) [])

def refusalProgram : NamedProgram deployVocab where
  definitions := suiteAndLayoutDefs ++ [toNobodyProto, verifierMessageProto, proverPublicProto,
    heardRequestProto, thirdGuardProto, thirdGetsProto, subRoundProto, singleApplyProto,
    literalGuardProto, guardOnVerifierProto, guardOnThirdProto]

def admittedRefusals : Admitted deployVocab :=
  (admit refusalProgram noAssociation).toOption.get (by decide +kernel)

/-- The rule of a refusal. -/
def ruleOf {V : Vocabulary} {α : Type} : Except (List (ProgramRefusal V)) α → Option Rule
  | .error (refusal :: _) => some refusal.rule
  | _ => none

/-- `deploy` and the resolution alone both refuse the declaration, with the rule. -/
def bothRefuse (a : Admitted deployVocab) (declaration : Declaration) (rule : Rule) : Bool :=
  ruleOf (deploy deployEncoder a declaration) == some rule &&
    ruleOf (declaration.resolve deployEncoder a) == some rule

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

/-- **The checks of a declaration's fields, of the roles, of the scope and of the session**: the
entry, the fields that no line takes, the fields of an interactive scheme and its scope, an
authored scheme with samples, with one online role, out of scope, without a layout; a derived
scheme with one online role, without a layout, out of scope; a session tag that is empty or
holds a number that is no byte. -/
theorem resolution_refuses_declarations :
    bothRefuse admittedSuite { schnorrDecl with entry := ⟨999⟩ } .callee = true ∧
    bothRefuse admittedSuite { schnorrDecl with context := [⟨99⟩] } .protocol = true ∧
    bothRefuse admittedSuite { interactiveDecl with layout := some ⟨toyLayoutModule, [], []⟩ }
      .protocol = true ∧
    bothRefuse admittedSuite { interactiveDecl with retry := some (2, ⟨[], ⟨409⟩⟩) }
      .attempt = true ∧
    bothRefuse admittedSuite { authoredDecl with samples := some ⟨109⟩ } .protocol = true ∧
    bothRefuse admittedSuite { authoredDecl with kinds := [.online, .offline] } .protocol = true ∧
    bothRefuse admittedSuite { authoredDecl with retry := some (0, ⟨[], ⟨409⟩⟩) } .attempt = true ∧
    bothRefuse admittedSuite { authoredDecl with layout := none } .callee = true ∧
    bothRefuse admittedSuite { schnorrDecl with kinds := [.online, .offline] } .protocol = true ∧
    bothRefuse admittedSuite { schnorrDecl with layout := none } .callee = true ∧
    bothRefuse admittedSuite { retrySchnorrDecl with retry := some (0, ⟨[], ⟨409⟩⟩) }
      .attempt = true ∧
    bothRefuse admittedSuite { schnorrDecl with construction := .derived toySuite (some []) }
      .literal = true ∧
    bothRefuse admittedSuite { schnorrDecl with construction := .derived toySuite (some [300]) }
      .literal = true := by
  decide +kernel

/-- **The suite's members**: no start, no absorption, no encoder for an input of the statement
(a point), no encoder for a message that is absorbed (the looped scheme's response, a scalar),
no member for the coin's law; and the definition that derives the samples: of another
signature, no function, not there. -/
theorem resolution_refuses_suites :
    bothRefuse admittedSuite { schnorrDecl with construction := .derived toyIdealOnlySuite none }
      .callee = true ∧
    bothRefuse admittedSuite { schnorrDecl with construction := .derived noAbsorbSuite none }
      .callee = true ∧
    bothRefuse admittedSuite { schnorrDecl with construction := .derived noPointSuite none }
      .callee = true ∧
    bothRefuse admittedSuite { loopSchnorrDecl with construction := .derived noScalarSuite none }
      .callee = true ∧
    bothRefuse admittedSuite { schnorrDecl with construction := .derived noDeriveSuite none }
      .callee = true ∧
    bothRefuse admittedSuite { schnorrDecl with samples := some ⟨102⟩ } .callee = true ∧
    bothRefuse admittedSuite { schnorrDecl with samples := some ⟨200⟩ } .callee = true ∧
    bothRefuse admittedSuite { schnorrDecl with samples := some ⟨9999⟩ } .callee = true := by
  decide +kernel

/-- **The layout's sites and members**: a carried site that is no coin's; no read for a message
(read as it comes, and read whole, where the carried coin lacks it too); no equality for a
carried coin (both ways); a definition that recovers of another signature. -/
theorem resolution_refuses_layouts :
    bothRefuse admittedSuite
      { schnorrDecl with layout := some ⟨toyLayoutModule, [⟨[], ⟨999⟩⟩], []⟩ } .protocol = true ∧
    bothRefuse admittedSuite
      { schnorrDecl with layout := some ⟨noScalarReadLayout, [], []⟩ } .callee = true ∧
    bothRefuse admittedSuite
      { schnorrDecl with layout := some ⟨noEqualLayout, [⟨[], ⟨13⟩⟩], []⟩ } .callee = true ∧
    bothRefuse admittedSuite
      { schnorrDecl with
        layout := some ⟨noScalarReadLayout, [⟨[], ⟨13⟩⟩], [(⟨[], ⟨12⟩⟩, ⟨108⟩)]⟩ } .callee = true ∧
    bothRefuse admittedSuite
      { schnorrDecl with
        layout := some ⟨noEqualLayout, [⟨[], ⟨13⟩⟩], [(⟨[], ⟨12⟩⟩, ⟨108⟩)]⟩ } .callee = true ∧
    bothRefuse admittedSuite
      { schnorrDecl with
        layout := some ⟨toyLayoutModule, [⟨[], ⟨13⟩⟩], [(⟨[], ⟨12⟩⟩, ⟨102⟩)]⟩ } .callee = true := by
  decide +kernel

/-- **The events of the entry**: a message of the prover to nobody, a message of the verifier
to the prover, a coin of the prover that the verifier hears, a request of the verifier that the
prover hears; and for an authored scheme a message of the verifier, a coin that a role hears
(the derived Schnorr exchange) and a heard request. -/
theorem resolution_refuses_events :
    bothRefuse admittedRefusals { schnorrDecl with entry := ⟨306⟩ } .protocol = true ∧
    bothRefuse admittedRefusals { schnorrDecl with entry := ⟨309⟩ } .protocol = true ∧
    bothRefuse admittedRefusals { schnorrDecl with entry := ⟨307⟩ } .protocol = true ∧
    bothRefuse admittedRefusals { schnorrDecl with entry := ⟨310⟩ } .protocol = true ∧
    bothRefuse admittedRefusals { authoredDecl with entry := ⟨309⟩ } .protocol = true ∧
    bothRefuse admittedSuite { authoredDecl with entry := ⟨200⟩ } .protocol = true ∧
    bothRefuse admittedRefusals { authoredDecl with entry := ⟨310⟩ } .protocol = true := by
  decide +kernel

/-- **A guard of a third role.** The deployment's layers accept a scheme whose third role holds
a guard, which no role of the scheme runs; the resolution refuses it. Without that guard both
accept the same protocol, the third role still getting the prover's message. So
`Declaration.lines`, which asks both, gives no lines for the first. -/
theorem resolution_refuses_third_guard :
    (deploy deployEncoder admittedRefusals
      { schnorrDecl with entry := ⟨311⟩, kinds := [.online, .online, .offline] }).toOption.isSome
      = true ∧
    ruleOf (Declaration.resolve deployEncoder admittedRefusals
      { schnorrDecl with entry := ⟨311⟩, kinds := [.online, .online, .offline] })
      = some .protocol ∧
    (deploy deployEncoder admittedRefusals
      { schnorrDecl with entry := ⟨312⟩, kinds := [.online, .online, .offline] }).toOption.isSome
      = true ∧
    ((Declaration.resolve deployEncoder admittedRefusals
      { schnorrDecl with entry := ⟨312⟩, kinds := [.online, .online, .offline] }).toOption.join
      ).isSome = true := by
  decide +kernel

/-- **A guard reached through an application is read with the application's roles.** A callee
whose second role holds a guard: applied with that role the verifier, both accept; applied with
that role the third role, `deploy` accepts and the resolution refuses. -/
theorem resolution_refuses_third_guard_applied :
    (deploy deployEncoder admittedRefusals
      { schnorrDecl with entry := ⟨315⟩, kinds := [.online, .online, .offline] }).toOption.isSome
      = true ∧
    ((Declaration.resolve deployEncoder admittedRefusals
      { schnorrDecl with entry := ⟨315⟩, kinds := [.online, .online, .offline] }).toOption.join
      ).isSome = true ∧
    (deploy deployEncoder admittedRefusals
      { schnorrDecl with entry := ⟨316⟩, kinds := [.online, .online, .offline] }).toOption.isSome
      = true ∧
    ruleOf (Declaration.resolve deployEncoder admittedRefusals
      { schnorrDecl with entry := ⟨316⟩, kinds := [.online, .online, .offline] })
      = some .protocol := by
  decide +kernel

/-- **The declarations that the layers' own tests refuse** (`Tests/Core/Deployment/
Refusals.lean`), beyond those above: a role's kind missing; a grind, a commitment, a pin; an
interactive scheme with samples, with one online role, with a prover that is no role; a retry
of an attempt that the verifier owns, and with a guard of the reason `abort` outside it; a
carried site twice, and one that is a message's; a recovered site that is no event's, twice,
and one that is a coin's; a recovery under a shape with a choice. -/
theorem resolution_refuses_the_layers_tests :
    bothRefuse admittedSuite { schnorrDecl with kinds := [.online] } .protocol = true ∧
    bothRefuse admittedSuite { schnorrDecl with grinds := [⟨8, []⟩] } .protocol = true ∧
    bothRefuse admittedSuite { schnorrDecl with commits := [⟨⟨1⟩, ⟨[], []⟩, none, none⟩] }
      .protocol = true ∧
    bothRefuse admittedSuite { schnorrDecl with pins := [⟨⟨[], ⟨12⟩⟩, ⟨1⟩, [0]⟩] }
      .protocol = true ∧
    bothRefuse admittedSuite { interactiveDecl with samples := some ⟨109⟩ } .protocol = true ∧
    bothRefuse admittedSuite { interactiveDecl with kinds := [.online, .offline] }
      .protocol = true ∧
    bothRefuse admittedSuite { interactiveDecl with prover := some 7 } .protocol = true ∧
    bothRefuse admittedSuite { schnorrDecl with entry := ⟨208⟩, retry := some (4, ⟨[], ⟨909⟩⟩) }
      .attempt = true ∧
    bothRefuse admittedSuite { schnorrDecl with entry := ⟨209⟩, retry := some (4, ⟨[], ⟨940⟩⟩) }
      .attempt = true ∧
    bothRefuse admittedSuite
      { schnorrDecl with layout := some ⟨toyLayoutModule, [⟨[], ⟨13⟩⟩, ⟨[], ⟨13⟩⟩], []⟩ }
      .protocol = true ∧
    bothRefuse admittedSuite
      { schnorrDecl with layout := some ⟨toyLayoutModule, [⟨[], ⟨12⟩⟩], []⟩ } .protocol = true ∧
    bothRefuse admittedSuite
      { schnorrDecl with
        layout := some ⟨toyLayoutModule, [⟨[], ⟨13⟩⟩], [(⟨[], ⟨999⟩⟩, ⟨108⟩)]⟩ }
      .protocol = true ∧
    bothRefuse admittedSuite
      { schnorrDecl with
        layout := some ⟨toyLayoutModule, [⟨[], ⟨13⟩⟩],
          [(⟨[], ⟨12⟩⟩, ⟨108⟩), (⟨[], ⟨12⟩⟩, ⟨108⟩)]⟩ } .protocol = true ∧
    bothRefuse admittedSuite
      { schnorrDecl with layout := some ⟨toyLayoutModule, [], [(⟨[], ⟨13⟩⟩, ⟨108⟩)]⟩ }
      .protocol = true ∧
    bothRefuse admittedSuite
      { branchingStreamingDecl with
        layout := some ⟨toyLayoutModule, [⟨[], ⟨513⟩⟩], [(⟨[], ⟨512⟩⟩, ⟨108⟩)]⟩ }
      .protocol = true ∧
    ruleOf (deploy twoLawEncoder admittedTwoLaw
      { twoLawDecl with construction := .derived twoLawSuiteIncomplete none }) = some .callee ∧
    ruleOf (Declaration.resolve twoLawEncoder admittedTwoLaw
      { twoLawDecl with construction := .derived twoLawSuiteIncomplete none }) = some .callee := by
  decide +kernel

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

/-- Whether the transcript of a scheme absorbs a message of a point at an occurrence. -/
def absorbsAt (declaration : Declaration) (at_ : Occurrence) : Option Bool :=
  (linesOf declaration).bind fun L =>
    L.derived.map fun d => (d.transcript deployModel L).absorbs at_.slot .message dPoint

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
The places where `deploy` refuses that no declaration above reaches, each with why:

- a linear type among the prover's held inputs with derived samples, among what a layout that
  is read whole reads, or as the layout's unit (three places): no vocabulary of the tests has a
  linear type. The resolution makes the same three checks.
- a coin whose law has no signature, has operands, or gives another type than the coin's
  (three places): the tests' laws have a signature with no operand, and a typed program gives a
  coin the type of its law. The resolution makes the same three checks.
- the prover and the verifier the same role (two places): `proverAndVerifier` gives two
  different online roles.
- under a layout that is read whole, a message that is not recovered and is not among what the
  proof holds (one place): the list of what the proof holds is made of those messages.
-/

end Zkc.Core.Tests.Deployment
