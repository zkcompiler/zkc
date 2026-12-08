import Zkc.Tests.CoreExec.LineCommits

/-!
Native rows for oracle programs as a producer writes them, under no commit line.

Three protocols written by hand in the form that the statements of a source have in a stored
program: a handle is a token that the holder and the reader hold, with the kept part and the
data at the holder; a claim is a linear record of the token, the position and the row at the
reader, with the kept part and the position at the opener; a send is a `commit` request and a
flow of the token; a query is a flow of the rows; an `open` is an `opening` request, a flow of
the proof and a `check` request.

- `askProto` takes a handle and a position, tells the row and returns a claim on it: a handle
  at a port, a claim as a result.
- `useProto` takes a handle, draws a position, applies `askProto` and opens the claim that it
  returns: a claim that crosses an application, opened as a block of one.
- `settleProto` takes a claim and opens it, and `passProto` hands the claim that `askProto`
  returns to it: a claim at a port.
- `spotProto` commits its witness, draws two positions and asks the rows without deferring:
  one opening and one check at two rows, with no claim made.
- `askTwoProto`, `settleTwoProto` and `twoProto` do the same at two positions: the claims
  are a linear sequence that a block returns, that crosses two applications and that is opened
  as one block of two on one token. The core admits that form. The frontend writes one block
  only for the claims that one deferred query bound, and opens claims that reach an `open`
  through a port one by one: nothing at a port says that two claims are on one token.
- `leaveProto` is `useProto` without the opening: the claim that it holds at its end refuses
  it at admission.

The schemes have no commit line, so the requests are the world's, and the kept part, the
proof, the keys and the blinding are the unit. The rows are that the program is admitted and
that the derived schemes of `useProto`, of `passProto` and of `spotProto` resolve, with no
request served.
The token's representation is the point, whose leaf the fixtures' layout and suite have.
-/

namespace Zkc.Core.Tests.CoreExec

open Zkc.Core
open Zkc.Core.Tests.Deployment

/-- The token of the oracle: the point under the sealed name `70`. -/
abbrev oToken : Ty DeployType := .sealed ⟨70⟩ dPoint

/-- What a holder has of a handle: the kept part and the data. -/
abbrev oHeld : Ty DeployType := .tuple (.cons dUnit (.cons dScalar .nil))

/-- The opener's side of a claim: the kept part and the position. -/
abbrev oOwed : Ty DeployType := .tuple (.cons dUnit (.cons dScalar .nil))

/-- The reader's claim: a linear record of the token, the position and the row. -/
abbrev oClaim : Ty DeployType :=
  .record ⟨71⟩ true (.cons oToken (.cons dScalar (.cons dScalar .nil)))

abbrev oSeq (count : Nat) : Ty DeployType := .seq dScalar (some count)

abbrev oCommitOperand : Ty DeployType :=
  .tuple (.cons dUnit (.cons dScalar (.cons dUnit .nil)))
abbrev oCommitResult : Ty DeployType := .tuple (.cons oToken (.cons dUnit .nil))
abbrev oOpeningOperand (count : Nat) : Ty DeployType :=
  .tuple (.cons dUnit (.cons dUnit (.cons (oSeq count) .nil)))
abbrev oCheckOperand (count : Nat) : Ty DeployType :=
  .tuple (.cons dUnit (.cons oToken (.cons (oSeq count) (.cons (oSeq count) (.cons dUnit .nil)))))

/-- The keys of the three requests of the oracle's kind. -/
def oCommitKey : Key := ⟨93⟩
def oOpeningKey : Key := ⟨94⟩
def oCheckKey : Key := ⟨95⟩

/-- A handle and a position in, the told row and a claim on it out (`key = 350`). The row of
the toy kind at a position is the data plus the position. -/
def askProto : Definition deployVocab :=
  .protocol ⟨350⟩ 2 [⟨oToken, [0, 1]⟩, ⟨oHeld, [0]⟩, ⟨dScalar, [0, 1]⟩]
    [⟨dScalar, [0, 1]⟩, ⟨oToken, [0, 1]⟩, ⟨oOwed, [0]⟩, ⟨oClaim, [1]⟩]
    (.mk [0, 1, 2] [
      .op ⟨3800⟩ [10] (.compute [0] (.owned .get [oHeld] [1])) [1],
      .op ⟨3801⟩ [11] (.compute [0] (.owned .get [oHeld] [0])) [1],
      .op ⟨3802⟩ [12] (.compute [0] (.row .add)) [10, 2],
      .op ⟨3803⟩ [13] (.event (.flow .message 0 [1]) dScalar) [12],
      .op ⟨3804⟩ [14] (.compute [0] (.owned .make [oOwed] [])) [11, 2],
      .op ⟨3805⟩ [15] (.compute [1] (.owned .make [oClaim] [])) [0, 2, 13]]
      [13, 0, 14, 15])

/-- The opening of one claim as a block of one, at keys from `k` and names from `v`: the
opener's record `owed` gives the kept part and the position of the `opening` request, its
proof is sent, and the reader's claim `claim` is taken apart into the operand of `check`. -/
def openOne (k v owed claim : Nat) : List (Instruction (ProtocolRaw deployVocab) (List Role)) := [
  .op ⟨k⟩ [v] (.compute [0] (.owned .get [oOwed] [0])) [owed],
  .op ⟨k + 1⟩ [v + 1] (.compute [0] (.owned .get [oOwed] [1])) [owed],
  .op ⟨k + 2⟩ [v + 2] (.compute [0] (.owned .seqFill [oSeq 1] [])) [v + 1],
  .op ⟨k + 3⟩ [v + 3] (.compute [0] (.owned .make [dUnit] [])) [],
  .op ⟨k + 4⟩ [v + 4] (.compute [0] (.owned .make [oOpeningOperand 1] [])) [v + 3, v, v + 2],
  .op ⟨k + 5⟩ [v + 5] (.event (.given (.request oOpeningKey) 0 []) dUnit) [v + 4],
  .op ⟨k + 6⟩ [v + 6] (.event (.flow .message 0 [1]) dUnit) [v + 5],
  .op ⟨k + 7⟩ [v + 7, v + 8, v + 9] (.compute [1] (.owned .take [oClaim] [])) [claim],
  .op ⟨k + 8⟩ [v + 10] (.compute [1] (.owned .seqFill [oSeq 1] [])) [v + 8],
  .op ⟨k + 9⟩ [v + 11] (.compute [1] (.owned .seqFill [oSeq 1] [])) [v + 9],
  .op ⟨k + 10⟩ [v + 12] (.compute [1] (.owned .make [dUnit] [])) [],
  .op ⟨k + 11⟩ [v + 13] (.compute [1] (.owned .make [oCheckOperand 1] []))
    [v + 12, v + 7, v + 10, v + 11, v + 6],
  .op ⟨k + 12⟩ [v + 14] (.event (.given (.request oCheckKey) 1 []) dUnit) [v + 13]]

/-- The steps that the three protocols over a handle share: a position is drawn and
`askProto` tells the row and returns the claim (the names `11` to `14`). -/
def askSteps (k : Nat) : List (Instruction (ProtocolRaw deployVocab) (List Role)) := [
  .op ⟨k⟩ [10] (.event (.given (.coin .scalar) 1 [0]) dScalar) [],
  .op ⟨k + 1⟩ [11, 12, 13, 14] (.apply ⟨350⟩ [0, 1]) [0, 1, 10]]

/-- The verifier's check of the told row against the statement. -/
def rowSteps (k : Nat) : List (Instruction (ProtocolRaw deployVocab) (List Role)) := [
  .op ⟨k⟩ [50] (.compute [1] (.row .base)) [11],
  .op ⟨k + 1⟩ [51] (.compute [1] (.row .same)) [50, 2],
  .guard ⟨k + 2⟩ [1] 51 .reject]

/-- A handle in: a position is drawn, `askProto` tells the row and returns the claim, and
the claim is opened as a block of one (`key = 351`). -/
def useProto : Definition deployVocab :=
  .protocol ⟨351⟩ 2 [⟨oToken, [0, 1]⟩, ⟨oHeld, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1, 2] (askSteps 3900 ++ openOne 3910 20 13 14 ++ rowSteps 3930) [])

/-- A claim in, with the opener's side of it, and its opening (`key = 353`). -/
def settleProto : Definition deployVocab :=
  .protocol ⟨353⟩ 2 [⟨oOwed, [0]⟩, ⟨oClaim, [1]⟩] []
    (.mk [0, 1] (openOne 4100 20 0 1) [])

/-- `useProto` with the opening in `settleProto`: the claim goes from one application to
the next (`key = 354`). -/
def passProto : Definition deployVocab :=
  .protocol ⟨354⟩ 2 [⟨oToken, [0, 1]⟩, ⟨oHeld, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1, 2] (askSteps 4200 ++
      [.op ⟨4210⟩ [] (.apply ⟨353⟩ [0, 1]) [13, 14]] ++ rowSteps 4230) [])

/-- `useProto` without the opening: the claim is held at the end (`key = 355`). -/
def leaveProto : Definition deployVocab :=
  .protocol ⟨355⟩ 2 [⟨oToken, [0, 1]⟩, ⟨oHeld, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1, 2] (askSteps 4300 ++ rowSteps 4330) [])

/-- The witness is committed, two positions are drawn, and the rows are asked without
deferring: one opening and one check at two rows (`key = 352`). -/
def spotProto : Definition deployVocab :=
  .protocol ⟨352⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨4000⟩ [10] (.compute [0] (.owned .make [dUnit] [])) [],
      .op ⟨4001⟩ [11] (.compute [0] (.owned .make [oCommitOperand] [])) [10, 0, 10],
      .op ⟨4002⟩ [12] (.event (.given (.request oCommitKey) 0 []) oCommitResult) [11],
      .op ⟨4003⟩ [13] (.compute [0] (.owned .get [oCommitResult] [0])) [12],
      .op ⟨4004⟩ [14] (.compute [0] (.owned .get [oCommitResult] [1])) [12],
      .op ⟨4005⟩ [15] (.event (.flow .message 0 [1]) oToken) [13],
      .op ⟨4006⟩ [16] (.event (.given (.coin .scalar) 1 [0]) dScalar) [],
      .op ⟨4007⟩ [17] (.event (.given (.coin .scalar) 1 [0]) dScalar) [],
      .op ⟨4008⟩ [18] (.compute [0, 1] (.owned .make [oSeq 2] [])) [16, 17],
      .op ⟨4009⟩ [19] (.compute [0] (.row .add)) [0, 16],
      .op ⟨4010⟩ [20] (.compute [0] (.row .add)) [0, 17],
      .op ⟨4011⟩ [21] (.compute [0] (.owned .make [oSeq 2] [])) [19, 20],
      .op ⟨4012⟩ [22] (.event (.flow .message 0 [1]) (oSeq 2)) [21],
      .op ⟨4013⟩ [23] (.compute [0] (.owned .make [oOpeningOperand 2] [])) [10, 14, 18],
      .op ⟨4014⟩ [24] (.event (.given (.request oOpeningKey) 0 []) dUnit) [23],
      .op ⟨4015⟩ [25] (.event (.flow .message 0 [1]) dUnit) [24],
      .op ⟨4016⟩ [26] (.compute [1] (.owned .make [dUnit] [])) [],
      .op ⟨4017⟩ [27] (.compute [1] (.owned .make [oCheckOperand 2] [])) [26, 15, 18, 22, 25],
      .op ⟨4018⟩ [28] (.event (.given (.request oCheckKey) 1 []) dUnit) [27],
      .op ⟨4019⟩ [29, 30] (.compute [1] (.owned .take [oSeq 2] [])) [22],
      .op ⟨4020⟩ [31] (.compute [1] (.row .base)) [29],
      .op ⟨4021⟩ [32] (.compute [1] (.row .same)) [31, 1],
      .guard ⟨4022⟩ [1] 32 .reject] [])

/-- The opener's side of two claims, and the reader's two claims: sized sequences, the
second linear. -/
abbrev oOwedTwo : Ty DeployType := .seq oOwed (some 2)
abbrev oClaimTwo : Ty DeployType := .seq oClaim (some 2)

/-- A handle and two positions in, the two told rows and a claim on each out (`key = 356`).
The reader makes its claims inside a block, which returns them as one linear sequence. -/
def askTwoProto : Definition deployVocab :=
  .protocol ⟨356⟩ 2 [⟨oToken, [0, 1]⟩, ⟨oHeld, [0]⟩, ⟨oSeq 2, [0, 1]⟩]
    [⟨oSeq 2, [0, 1]⟩, ⟨oOwedTwo, [0]⟩, ⟨oClaimTwo, [1]⟩]
    (.mk [0, 1, 2] [
      .op ⟨4400⟩ [10] (.compute [0] (.owned .get [oHeld] [1])) [1],
      .op ⟨4401⟩ [11] (.compute [0] (.owned .get [oHeld] [0])) [1],
      .op ⟨4402⟩ [12, 13] (.compute [0, 1] (.owned .take [oSeq 2] [])) [2],
      .op ⟨4403⟩ [14] (.compute [0] (.row .add)) [10, 12],
      .op ⟨4404⟩ [15] (.compute [0] (.row .add)) [10, 13],
      .op ⟨4405⟩ [16] (.compute [0] (.owned .make [oSeq 2] [])) [14, 15],
      .op ⟨4406⟩ [17] (.event (.flow .message 0 [1]) (oSeq 2)) [16],
      .op ⟨4407⟩ [18] (.compute [0] (.owned .make [oOwed] [])) [11, 12],
      .op ⟨4408⟩ [19] (.compute [0] (.owned .make [oOwed] [])) [11, 13],
      .op ⟨4409⟩ [20] (.compute [0] (.owned .make [oOwedTwo] [])) [18, 19],
      .block ⟨4410⟩ 0 [30] (.mk [] [
        .op ⟨4411⟩ [21, 22] (.compute [1] (.owned .take [oSeq 2] [])) [17],
        .op ⟨4412⟩ [23] (.compute [1] (.owned .make [oClaim] [])) [0, 12, 21],
        .op ⟨4413⟩ [24] (.compute [1] (.owned .make [oClaim] [])) [0, 13, 22],
        .op ⟨4414⟩ [25] (.compute [1] (.owned .make [oClaimTwo] [])) [23, 24]] [25])]
      [17, 20, 30])

/-- Two claims on one token in, opened as one block: one opening and one check at two rows
(`key = 357`). -/
def settleTwoProto : Definition deployVocab :=
  .protocol ⟨357⟩ 2 [⟨oOwedTwo, [0]⟩, ⟨oClaimTwo, [1]⟩] []
    (.mk [0, 1] [
      .op ⟨4500⟩ [10, 11] (.compute [0] (.owned .take [oOwedTwo] [])) [0],
      .op ⟨4501⟩ [12] (.compute [0] (.owned .get [oOwed] [0])) [10],
      .op ⟨4502⟩ [13] (.compute [0] (.owned .get [oOwed] [1])) [10],
      .op ⟨4503⟩ [14] (.compute [0] (.owned .get [oOwed] [1])) [11],
      .op ⟨4504⟩ [15] (.compute [0] (.owned .make [oSeq 2] [])) [13, 14],
      .op ⟨4505⟩ [16] (.compute [0] (.owned .make [dUnit] [])) [],
      .op ⟨4506⟩ [17] (.compute [0] (.owned .make [oOpeningOperand 2] [])) [16, 12, 15],
      .op ⟨4507⟩ [18] (.event (.given (.request oOpeningKey) 0 []) dUnit) [17],
      .op ⟨4508⟩ [19] (.event (.flow .message 0 [1]) dUnit) [18],
      .op ⟨4509⟩ [20, 21] (.compute [1] (.owned .take [oClaimTwo] [])) [1],
      .op ⟨4510⟩ [22, 23, 24] (.compute [1] (.owned .take [oClaim] [])) [20],
      .op ⟨4511⟩ [25, 26, 27] (.compute [1] (.owned .take [oClaim] [])) [21],
      .op ⟨4512⟩ [28] (.compute [1] (.owned .make [oSeq 2] [])) [23, 26],
      .op ⟨4513⟩ [29] (.compute [1] (.owned .make [oSeq 2] [])) [24, 27],
      .op ⟨4514⟩ [30] (.compute [1] (.owned .make [dUnit] [])) [],
      .op ⟨4515⟩ [31] (.compute [1] (.owned .make [oCheckOperand 2] [])) [30, 22, 28, 29, 19],
      .op ⟨4516⟩ [32] (.event (.given (.request oCheckKey) 1 []) dUnit) [31]] [])

/-- A handle in: two positions are drawn, `askTwoProto` tells the rows and returns the two
claims, and `settleTwoProto` opens them together (`key = 358`). -/
def twoProto : Definition deployVocab :=
  .protocol ⟨358⟩ 2 [⟨oToken, [0, 1]⟩, ⟨oHeld, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1, 2] [
      .op ⟨4600⟩ [10] (.event (.given (.coin .scalar) 1 [0]) dScalar) [],
      .op ⟨4601⟩ [11] (.event (.given (.coin .scalar) 1 [0]) dScalar) [],
      .op ⟨4602⟩ [12] (.compute [0, 1] (.owned .make [oSeq 2] [])) [10, 11],
      .op ⟨4603⟩ [13, 14, 15] (.apply ⟨356⟩ [0, 1]) [0, 1, 12],
      .op ⟨4604⟩ [] (.apply ⟨357⟩ [0, 1]) [14, 15],
      .op ⟨4605⟩ [16, 17] (.compute [1] (.owned .take [oSeq 2] [])) [13],
      .op ⟨4606⟩ [18] (.compute [1] (.row .base)) [16],
      .op ⟨4607⟩ [19] (.compute [1] (.row .same)) [18, 2],
      .guard ⟨4608⟩ [1] 19 .reject] [])

def oracleProgram : NamedProgram deployVocab where
  definitions := suiteAndLayoutDefs ++
    [askProto, useProto, settleProto, passProto, spotProto, askTwoProto, settleTwoProto, twoProto]

/-- The program with the protocol that leaves its claim unopened. -/
def oracleLeaveProgram : NamedProgram deployVocab where
  definitions := suiteAndLayoutDefs ++ [askProto, leaveProto]

/-- The derived scheme of `useProto`, with no commit line. -/
def oracleUseDecl : Declaration := { schnorrDecl with key := ⟨86⟩, entry := ⟨351⟩ }

/-- The derived scheme of `passProto`, with no commit line. -/
def oraclePassDecl : Declaration := { schnorrDecl with key := ⟨88⟩, entry := ⟨354⟩ }

/-- The derived scheme of `spotProto`, with no commit line. -/
def oracleSpotDecl : Declaration := { schnorrDecl with key := ⟨87⟩, entry := ⟨352⟩ }

/-- The derived scheme of `twoProto`, with no commit line. -/
def oracleTwoDecl : Declaration := { schnorrDecl with key := ⟨89⟩, entry := ⟨358⟩ }

/-- What a resolution gives: the number of requests that a line serves, or the check that
refused the declaration with the site of its refusal. -/
private def resolved (a : Admitted deployVocab) (declaration : Declaration) :
    Option (Option Nat) × Option (Resolution.Check × Option Site) :=
  match declaration.resolve deployEncoder a with
  | .ok L => (some (L.map (·.requests.length)), none)
  | .error refusal => (none, some (refusal.check, refusal.site))

/-- The rule and the instruction of the first refusal of an admission. -/
private def refusedBy (program : NamedProgram deployVocab) : Option (Rule × Option Key) :=
  match admit program noAssociation with
  | .error (.definition (.protocol refusal) :: _) =>
      some (refusal.rule, refusal.place.instruction)
  | .error _ => some (.scope, none)
  | .ok _ => none

def runLineOraclesSuite (_ : SuiteEnv) : Nat × Array String := runChecks do
  expectEq "oracle_claim_left_unopened" (refusedBy oracleLeaveProgram)
    (some (.linear, some ⟨4301⟩))
  match admit oracleProgram noAssociation with
  | .error _ => expect "admit_oracleProgram" false "oracleProgram failed to admit"
  | .ok admitted =>
      expectEq "oracle_use_resolves" (resolved admitted oracleUseDecl) (some (some 0), none)
      expectEq "oracle_pass_resolves" (resolved admitted oraclePassDecl) (some (some 0), none)
      expectEq "oracle_spot_resolves" (resolved admitted oracleSpotDecl) (some (some 0), none)
      expectEq "oracle_two_resolves" (resolved admitted oracleTwoDecl) (some (some 0), none)

end Zkc.Core.Tests.CoreExec
