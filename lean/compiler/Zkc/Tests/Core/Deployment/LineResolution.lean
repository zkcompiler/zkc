import Zkc.Tests.Core.Deployment.LineHelpers

/-!
The resolution of a declaration into data (`Declaration.resolve`), which is what gives a scheme
its lines.

For each place where the resolution refuses that a declaration over the tests' vocabularies
reaches, a declaration refused there, with the place's rule. A row holds the rule, not the
place: the kernel does not tell which place refused. Which place refuses each declaration was
seen with the places numbered in the refusal's key, and the docstrings say what was seen. The
places that no declaration reaches are named at the end, each with why.

Where the deployment's layers (`deploy`) refuse the same declaration the row says so
(`bothRefuse`): the two were written to agree, and the layers are not in front of the
resolution. What the resolution refuses and the layers accept has rows of its own, each beside
a declaration that resolves and differs in the one respect: a role that is not online, a guard
of the reason `abort` that another role than the prover holds, an input of a derived scheme
that the verifier alone holds, and a suite that binds a coin's law to a definition of another
signature.

A row with the rule `callee` for a member that a module lacks does not tell which of two things
refused: the lookup, or the proposition that the tables cover the shape's events, which
refuses with the same rule where a lookup is skipped (seen once, with the lookup of the
layout's members made to skip a miss); the proposition has controls of its own
(`resolution_tables`).
Beside them: the tables of a record cover the entry's events, and do not with an entry removed;
and an occurrence that a line added is at a slot of no table, so it is not absorbed and not
read as the program's value at that site.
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

/-- The exchange in an attempt of the prover, the verifier's check a guard of the reason
`abort`. -/
def verifierAbortsProto : Definition deployVocab :=
  .protocol ⟨322⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .attempt ⟨3109⟩ [0] [] (.mk [50] [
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

/-- The same with its second role the verifier. -/
def abortOnVerifierProto : Definition deployVocab :=
  .protocol ⟨328⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [.attempt ⟨3709⟩ [0] [] (.mk [50]
      (schnorrRound 3710 60 ++ [.op ⟨3700⟩ [] (.apply ⟨326⟩ [0, 1]) []]) [])] [])

def refusalProgram : NamedProgram deployVocab where
  definitions := suiteAndLayoutDefs ++ [toNobodyProto, verifierMessageProto, proverPublicProto,
    heardRequestProto, thirdGetsProto, subRoundProto, singleApplyProto, toThirdProto,
    requestOnlyProto, thirdHearsProto, noResponseProto, verifierOnlyProto, verifierAbortsProto,
    thirdAuthoredProto, twoAuthoredProto, literalAbortProto, abortOnProverProto,
    abortOnVerifierProto, authoredToNobodyProto]

def admittedRefusals : Admitted deployVocab :=
  (admit refusalProgram noAssociation).toOption.get (by decide +kernel)

/-- The rule of a refusal. -/
def ruleOf {V : Vocabulary} {α : Type} : Except (List (ProgramRefusal V)) α → Option Rule
  | .error (refusal :: _) => some refusal.rule
  | _ => none

/-- `deploy` and the resolution both refuse the declaration, with the rule. -/
def bothRefuse (a : Admitted deployVocab) (declaration : Declaration) (rule : Rule) : Bool :=
  ruleOf (deploy deployEncoder a declaration) == some rule &&
    ruleOf (declaration.resolve deployEncoder a) == some rule

/-- `deploy` accepts the declaration and the resolution refuses it, with the rule. -/
def onlyResolutionRefuses (a : Admitted deployVocab) (declaration : Declaration) (rule : Rule) :
    Bool :=
  (deploy deployEncoder a declaration).toOption.isSome &&
    ruleOf (declaration.resolve deployEncoder a) == some rule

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

/-- **The checks of a declaration's fields, of the roles, of the scope and of the session**: the
entry, the fields that no line takes, the fields of an interactive scheme and its scope, an
authored scheme with samples, with one online role, out of scope, without a layout; a derived
scheme with one online role, without a layout, out of scope; a session tag that is empty or
holds a number that is no byte. Each was seen refused at the place of its check. -/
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

/-- **The roles are not chosen**: a message of the verifier to the prover, and a coin of the
prover that the verifier hears, leave no role that alone gives or alone is heard, for a derived
scheme and for an authored one. These are refused where the roles are chosen, before the
entry's events are read. -/
theorem resolution_refuses_unchosen_roles :
    bothRefuse admittedRefusals { schnorrDecl with entry := ⟨309⟩ } .protocol = true ∧
    bothRefuse admittedRefusals { schnorrDecl with entry := ⟨307⟩ } .protocol = true ∧
    bothRefuse admittedRefusals { authoredDecl with entry := ⟨309⟩ } .protocol = true := by
  decide +kernel

/-- **The suite's members**: no start, no absorption, no encoder for an input of the statement
(a point), no encoder for a message that is absorbed (the looped scheme's response, a scalar),
no member for the coin's law; and the definition that derives the samples: of another
signature, no function, not there. Each was seen refused at the place of its lookup. -/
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
(read as it comes, and read whole); no equality for a carried coin (both ways); no read for a
carried coin, where no message lacks one (the exchange without its response, which resolves
under the fixtures' layout); a definition that recovers of another signature. The first was
seen refused at the check of the sites, the next two at the lookup for a message, the three
after at the lookup for a carried coin, the last at the lookup of the recovery. -/
theorem resolution_refuses_layouts :
    bothRefuse admittedSuite
      { schnorrDecl with layout := some ⟨toyLayoutModule, [⟨[], ⟨999⟩⟩], []⟩ } .protocol = true ∧
    bothRefuse admittedSuite
      { schnorrDecl with layout := some ⟨noScalarReadLayout, [], []⟩ } .callee = true ∧
    bothRefuse admittedSuite
      { schnorrDecl with
        layout := some ⟨noScalarReadLayout, [⟨[], ⟨13⟩⟩], [(⟨[], ⟨12⟩⟩, ⟨108⟩)]⟩ } .callee = true ∧
    bothRefuse admittedSuite
      { schnorrDecl with layout := some ⟨noEqualLayout, [⟨[], ⟨13⟩⟩], []⟩ } .callee = true ∧
    bothRefuse admittedSuite
      { schnorrDecl with
        layout := some ⟨noEqualLayout, [⟨[], ⟨13⟩⟩], [(⟨[], ⟨12⟩⟩, ⟨108⟩)]⟩ } .callee = true ∧
    bothRefuse admittedRefusals
      { schnorrDecl with entry := ⟨320⟩, layout := some ⟨noScalarReadLayout, [⟨[], ⟨2904⟩⟩], []⟩ }
      .callee = true ∧
    resolves admittedRefusals
      { schnorrDecl with entry := ⟨320⟩, layout := some ⟨toyLayoutModule, [⟨[], ⟨2904⟩⟩], []⟩ }
      = true ∧
    bothRefuse admittedSuite
      { schnorrDecl with
        layout := some ⟨toyLayoutModule, [⟨[], ⟨13⟩⟩], [(⟨[], ⟨12⟩⟩, ⟨102⟩)]⟩ } .callee = true := by
  decide +kernel

/-- **The events of the entry.** For a derived scheme: a message of the prover to nobody, a coin
of the prover that a third role hears, a request of the verifier that the prover hears. For an
authored scheme: a message of the prover to a third role alone, and to nobody in a protocol of
two roles with no coin (the same protocol without that message resolves:
`resolution_refuses_a_role_offline`), a coin that a role hears (the derived Schnorr exchange),
and a request that a role hears and does not own, in a protocol with no coin. Each was seen
refused at the place for its kind of event, but for the authored message to nobody, whose
place is by what the protocol lacks: it has no coin and no request, and the check of an
authored scheme's events is seen to refuse it (`authored_flow_is_checked`). An authored
scheme's events are read from the last, so a heard request before a heard coin is refused at
the coin's. The two rows with a third role hold their rule and not their place: the check
that every role is online refuses them afterwards with the same rule. -/
theorem resolution_refuses_events :
    bothRefuse admittedRefusals { schnorrDecl with entry := ⟨306⟩ } .protocol = true ∧
    bothRefuse admittedRefusals { schnorrDecl with entry := ⟨319⟩, kinds := thirdOffline }
      .protocol = true ∧
    bothRefuse admittedRefusals { schnorrDecl with entry := ⟨310⟩ } .protocol = true ∧
    bothRefuse admittedRefusals { authoredDecl with entry := ⟨317⟩, kinds := thirdOffline }
      .protocol = true ∧
    bothRefuse admittedRefusals { authoredDecl with entry := ⟨329⟩ } .protocol = true ∧
    bothRefuse admittedSuite { authoredDecl with entry := ⟨200⟩ } .protocol = true ∧
    bothRefuse admittedRefusals { authoredDecl with entry := ⟨318⟩ } .protocol = true := by
  decide +kernel

/-- The check of an authored scheme's events refuses the protocol with a message of the prover
to nobody, and accepts the same protocol without that message. -/
theorem authored_flow_is_checked :
    (admittedRefusals.program.findProtocol ⟨329⟩).map (fun found =>
      ruleOf (checkAuthoredEvents (V := deployVocab) 0 1 ⟨12⟩ (found.1.shape.events [] id))) =
      some (some .protocol) ∧
    (admittedRefusals.program.findProtocol ⟨325⟩).map (fun found =>
      ruleOf (checkAuthoredEvents (V := deployVocab) 0 1 ⟨12⟩ (found.1.shape.events [] id))) =
      some none := by
  decide +kernel

/-- **A role that is not online.** A scheme with a proof has its prover and its verifier and no
other role: a third role that is offline gets the prover's message under the layers, which
accept the scheme, and no role of the scheme would run its part; the resolution refuses it,
derived and authored. The authored protocol with two roles resolves. -/
theorem resolution_refuses_a_role_offline :
    onlyResolutionRefuses admittedRefusals { schnorrDecl with entry := ⟨312⟩, kinds := thirdOffline }
      .protocol = true ∧
    onlyResolutionRefuses admittedRefusals
      { authoredDecl with entry := ⟨324⟩, kinds := thirdOffline } .protocol = true ∧
    resolves admittedRefusals { authoredDecl with entry := ⟨325⟩ } = true := by
  decide +kernel

/-- **A guard of the reason `abort` is the prover's.** The exchange in the prover's attempt with
the verifier's check a guard of that reason: the layers accept it, retried or not, and the
resolution refuses it, where the retried fixture, whose guard of that reason is the prover's,
resolves. A guard reached through an application is read with the application's roles: a
callee whose second role holds one resolves applied with that role the prover, and is refused
applied with that role the verifier. -/
theorem resolution_refuses_an_abort_of_another_role :
    onlyResolutionRefuses admittedRefusals
      { schnorrDecl with entry := ⟨322⟩, retry := some (4, ⟨[], ⟨3109⟩⟩) } .attempt = true ∧
    onlyResolutionRefuses admittedRefusals { schnorrDecl with entry := ⟨322⟩ } .attempt = true ∧
    resolves admittedSuite retrySchnorrDecl = true ∧
    resolves admittedRefusals { schnorrDecl with entry := ⟨327⟩ } = true ∧
    onlyResolutionRefuses admittedRefusals { schnorrDecl with entry := ⟨328⟩ } .attempt = true := by
  decide +kernel

/-- **An input that the verifier alone holds, in a derived scheme.** The transcript absorbs what
both roles hold, so a statement that the prover does not hold would decide the verdict and bind
no challenge: the layers accept the exchange with its statement held so, and the resolution
refuses it, where the exchange with the statement held by both resolves. -/
theorem resolution_refuses_an_unbound_input :
    onlyResolutionRefuses admittedRefusals { schnorrDecl with entry := ⟨321⟩ } .protocol = true ∧
    resolves admittedSuite schnorrDecl = true := by
  decide +kernel

/-- **A law bound to a definition of another signature.** A suite with a member for each law and
one bound to no law resolves. With the law `uniform` bound to the suite's encoder, the layers
take the member bound to no law in its place and accept; the resolution refuses. -/
theorem resolution_refuses_a_law_misbound :
    ((Declaration.resolve twoLawEncoder admittedTwoLaw
      { twoLawDecl with construction := .derived twoLawSuiteBoundAndFree none }).toOption.join
      ).isSome = true ∧
    (deploy twoLawEncoder admittedTwoLaw
      { twoLawDecl with construction := .derived twoLawSuiteMisbound none }).toOption.isSome
      = true ∧
    ruleOf (Declaration.resolve twoLawEncoder admittedTwoLaw
      { twoLawDecl with construction := .derived twoLawSuiteMisbound none }) = some .callee := by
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
