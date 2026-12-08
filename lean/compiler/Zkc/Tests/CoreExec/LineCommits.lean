import Zkc.Tests.CoreExec.LineHelpers

/-!
Native rows for a scheme with a commit line: a toy commitment module, a protocol that commits
to its witness, opens it and has the verifier check the opening, and the same in two rounds
with a line for each round and a check at another number of rows in the second.

The rows are: the resolution finds a member for each request; the prover with its lines served
gives the proof and asks the world nothing, and with its requests asked below it does not
return in a world that gives nothing; the verifier with its lines served accepts the proof and refuses a
changed one with the reason `reject` at the occurrence of its `check`.

The toy commitment of a scalar `w` is the point `g^w`; its kept part and its opening are `w`;
a check holds where the opening has that point and the first row is the opening.
-/

namespace Zkc.Core.Tests.CoreExec

open Zkc.Core
open Zkc.Core.Tests.Deployment

/-! ## A toy commitment module -/

abbrev dUnit : Ty DeployType := .tuple .nil

/-- The token of a line: the point under the line's sealed name. -/
abbrev dToken (name : Nat) : Ty DeployType := .sealed ⟨name⟩ dPoint

abbrev dPositions (count : Nat) : Ty DeployType := .seq .nat (some count)
abbrev dRows (count : Nat) : Ty DeployType := .seq dScalar (some count)

/-- What the module's `commit` gives: the digest and the kept part. -/
abbrev dCommitted : Ty DeployType := .tuple (.cons dPoint (.cons dScalar .nil))

abbrev commitOperand : Ty DeployType := .tuple (.cons dUnit (.cons dScalar (.cons dUnit .nil)))
abbrev commitResult (name : Nat) : Ty DeployType :=
  .tuple (.cons (dToken name) (.cons dScalar .nil))
abbrev openingOperand (count : Nat) : Ty DeployType :=
  .tuple (.cons dUnit (.cons dScalar (.cons (dPositions count) .nil)))
abbrev checkOperand (name count : Nat) : Ty DeployType :=
  .tuple (.cons dUnit (.cons (dToken name)
    (.cons (dPositions count) (.cons (dRows count) (.cons dScalar .nil)))))

/-- `CommitSlot.commit : [unit, scalar, unit] → [(point, scalar)]`: the point `g^w` and `w`. -/
def fnOracleCommit : Definition deployVocab :=
  .fn ⟨160⟩ [dUnit, dScalar, dUnit] [dCommitted] false Summary.empty (.mk [0, 1, 2] [
    .op ⟨1⟩ [3] (.row .base) [1],
    .op ⟨2⟩ [4] (.owned .make [dCommitted] []) [3, 1]] [4])

/-- `CommitSlot.opening` at a number of positions: the kept part. -/
def fnOracleOpening (key count : Nat) : Definition deployVocab :=
  .fn ⟨key⟩ [dUnit, dScalar, dPositions count] [dScalar] false Summary.empty
    (.mk [0, 1, 2] [] [1])

/-- `CommitSlot.check` at a number of rows: the opening has the digest, and the first row is
the opening. -/
def fnOracleCheck (key count : Nat) : Definition deployVocab :=
  .fn ⟨key⟩ [dUnit, dPoint, dPositions count, dRows count, dScalar] [.bool] false Summary.empty
    (.mk [0, 1, 2, 3, 4] [
      .op ⟨1⟩ (5 :: (List.range (count - 1)).map (· + 50)) (.owned .take [dRows count] []) [3],
      .op ⟨2⟩ [6] (.row .base) [4],
      .op ⟨3⟩ [7] (.row .same) [6, 1],
      .op ⟨4⟩ [8] (.row .sameScalar) [5, 4],
      .op ⟨5⟩ [9] (.owned .boolAnd [] []) [7, 8]] [9])

/-- The `answer` of the toy kind, `[scalar, nat] → [scalar]`: the data at every position. -/
def fnOracleAnswer : Definition deployVocab :=
  .fn ⟨163⟩ [dScalar, .nat] [dScalar] false Summary.empty (.mk [0, 1] [] [0])

/-- The toy commitment module: `commit`, and `opening` and `check` at one row and at two. -/
def oracleModule : ModuleRef where
  members := [(CommitSlot.commit, ⟨160⟩), (CommitSlot.opening, ⟨161⟩), (CommitSlot.check, ⟨162⟩),
    (CommitSlot.opening, ⟨165⟩), (CommitSlot.check, ⟨164⟩)]
  lawMembers := []

/-- The module without its `opening` at one row. -/
def oracleModuleNoOpening : ModuleRef where
  members := [(CommitSlot.commit, ⟨160⟩), (CommitSlot.check, ⟨162⟩),
    (CommitSlot.opening, ⟨165⟩), (CommitSlot.check, ⟨164⟩)]
  lawMembers := []

/-- A commit line over the toy module: the sealed name and the three keys from `base`. -/
def oracleLineAt (name base : Nat) : Commitment where
  name := ⟨name⟩
  commit := ⟨base⟩
  opening := ⟨base + 1⟩
  check := ⟨base + 2⟩
  answer := ⟨163⟩
  scheme := oracleModule
  proverKey := none
  verifierKey := none

def oracleLine : Commitment := oracleLineAt 60 81

/-! ## Protocols -/

/-- **One round under a line**, at keys from `k` and names from `v`, with `count` rows: the
prover commits to its witness, gives the token, asks for an opening at `count` positions,
gives the row and the opening; the verifier asks the line's `check` of them. The key of the
`check` is `k + 17`. -/
def oracleRound (k v : Nat) (line : Commitment) (count : Nat) (checked : Ty DeployType := dUnit) :
    List (Instruction (ProtocolRaw deployVocab) (List Role)) := [
  .op ⟨k⟩ [v] (.compute [0] (.owned .make [dUnit] [])) [],
  .op ⟨k + 1⟩ [v + 1] (.compute [0] (.owned .make [commitOperand] [])) [v, 0, v],
  .op ⟨k + 2⟩ [v + 2] (.event (.given (.request line.commit) 0 []) (commitResult line.name.number))
    [v + 1],
  .op ⟨k + 3⟩ [v + 3] (.compute [0] (.owned .get [commitResult line.name.number] [0])) [v + 2],
  .op ⟨k + 4⟩ [v + 4] (.compute [0] (.owned .get [commitResult line.name.number] [1])) [v + 2],
  .op ⟨k + 5⟩ [v + 5] (.event (.flow .message 0 [1]) (dToken line.name.number)) [v + 3],
  .op ⟨k + 6⟩ [v + 6] (.compute [0] (.literal .nat [0])) [],
  .op ⟨k + 7⟩ [v + 7] (.compute [0] (.owned .seqFill [dPositions count] [])) [v + 6],
  .op ⟨k + 8⟩ [v + 8] (.compute [0] (.owned .make [openingOperand count] [])) [v, v + 4, v + 7],
  .op ⟨k + 9⟩ [v + 9] (.event (.given (.request line.opening) 0 []) dScalar) [v + 8],
  .op ⟨k + 10⟩ [v + 10] (.event (.flow .message 0 [1]) dScalar) [0],
  .op ⟨k + 11⟩ [v + 11] (.event (.flow .message 0 [1]) dScalar) [v + 9],
  .op ⟨k + 12⟩ [v + 12] (.compute [1] (.owned .make [dUnit] [])) [],
  .op ⟨k + 13⟩ [v + 13] (.compute [1] (.literal .nat [0])) [],
  .op ⟨k + 14⟩ [v + 14] (.compute [1] (.owned .seqFill [dPositions count] [])) [v + 13],
  .op ⟨k + 15⟩ [v + 15] (.compute [1] (.owned .seqFill [dRows count] [])) [v + 10],
  .op ⟨k + 16⟩ [v + 16] (.compute [1] (.owned .make [checkOperand line.name.number count] []))
    [v + 12, v + 5, v + 14, v + 15, v + 11],
  .op ⟨k + 17⟩ [v + 17] (.event (.given (.request line.check) 1 []) checked) [v + 16]]

/-- A commitment, an opening and its check (`key = 340`). -/
def oracleProto : Definition deployVocab :=
  .protocol ⟨340⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] [] (.mk [0, 1] (oracleRound 3000 10 oracleLine 1) [])

/-- Two rounds, each under its own line: one row in the first, two in the second
(`key = 341`). -/
def oracleRoundsProto : Definition deployVocab :=
  .protocol ⟨341⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] (oracleRound 3100 10 oracleLine 1 ++ oracleRound 3200 40 (oracleLineAt 61 84) 2) [])

/-- The verifier's `check` has a reply that it reads: a Boolean (`key = 342`). -/
def oracleRepliedProto : Definition deployVocab :=
  .protocol ⟨342⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] (oracleRound 3300 10 oracleLine 1 .bool) [])

/-- Another request beside the line's (`key = 343`). -/
def oracleOtherRequestProto : Definition deployVocab :=
  .protocol ⟨343⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] (oracleRound 3400 10 oracleLine 1 ++
      [.op ⟨3450⟩ [70] (.event (.given (.request ⟨99⟩) 0 []) dScalar) [0]]) [])

/-- The verifier commits (`key = 344`). -/
def oracleReaderCommitsProto : Definition deployVocab :=
  .protocol ⟨344⟩ 2 [⟨dScalar, [0, 1]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨3500⟩ [10] (.compute [1] (.owned .make [dUnit] [])) [],
      .op ⟨3501⟩ [11] (.compute [1] (.owned .make [commitOperand] [])) [10, 0, 10],
      .op ⟨3502⟩ [12] (.event (.given (.request ⟨81⟩) 1 []) (commitResult 60)) [11],
      .op ⟨3503⟩ [13] (.event (.flow .message 0 [1]) dScalar) [0]] [])

def commitProgram : NamedProgram deployVocab where
  definitions := suiteAndLayoutDefs ++ [fnOracleCommit, fnOracleOpening 161 1, fnOracleCheck 162 1,
    fnOracleAnswer, fnOracleCheck 164 2, fnOracleOpening 165 2, oracleProto, oracleRoundsProto,
    oracleRepliedProto, oracleOtherRequestProto, oracleReaderCommitsProto]

/-! ## Declarations -/

def oracleDecl : Declaration :=
  { authoredDecl with key := ⟨80⟩, entry := ⟨340⟩, commits := [oracleLine] }

def oracleRoundsDecl : Declaration :=
  { authoredDecl with key := ⟨81⟩, entry := ⟨341⟩, commits := [oracleLine, oracleLineAt 61 84] }

/-- The same entry with no commit line: its requests are asked below. -/
def oracleUnservedDecl : Declaration :=
  { authoredDecl with key := ⟨82⟩, entry := ⟨340⟩ }

/-! ## The rows -/

private def commitLines (a : Admitted deployVocab) (declaration : Declaration) :
    Option (Lines deployVocab) :=
  (declaration.resolve deployEncoder a).toOption.join

/-- A world that answers a request of the unit by the unit, and nothing else. -/
private def unitWorld : Source deployModel := fun _ τ =>
  match τ with
  | .tuple .nil => some ()
  | _ => none

/-- What the prover with its lines served asks of the world, and the proof that it gives. -/
private def servedRecord (L : Lines deployVocab) (witness statement : Nat) :
    Option (List (Option Key × Occurrence) × Option (List Nat)) :=
  (schnorrInputs L.entry.ins witness statement).map fun ins =>
    let run := runProcess deployModel noCoins L.prover
      (L.provesServed deployModel .derived (hideAll deployModel L.prover ins)) 512
    (askedOfWorld run.2,
      match run.1 with
      | .ended (.returned out) => unitsOf deployModel L out.2
      | _ => none)

/-- The key at which the verifier with its lines served stops with the reason `reject`, where
it does, with whether the stop is at the entry's own occurrence of that key, under no line. -/
private def rejectedAt (L : Lines deployVocab) (statement : Nat) (proof : List Nat) :
    Option (Key × Bool) :=
  match linedEnd deployModel 512 schnorrInputs noCoins L statement proof with
  | some (some (.declared .reject at_)) => some (at_.key, at_.path.isEmpty)
  | _ => none

def runLineCommitsSuite (_ : SuiteEnv) : Nat × Array String := runChecks do
  match admit commitProgram noAssociation with
  | .error _ => expect "admit_commitProgram" false "commitProgram failed to admit"
  | .ok admitted =>
      match commitLines admitted oracleDecl with
      | none => expect "commit_line_resolves" false "oracleDecl failed to resolve"
      | some L =>
          expectEq "commit_line_requests"
            (L.commits.length, L.requests.map fun r => (r.key, r.form.slot, r.member.hdr.key))
            (1, [(⟨81⟩, CommitSlot.commit, ⟨160⟩), (⟨82⟩, CommitSlot.opening, ⟨161⟩),
              (⟨83⟩, CommitSlot.check, ⟨162⟩)])
          -- The service answers: the world is asked nothing and gives nothing
          expectEq "commit_line_served_prover" (servedRecord L 7 13) (some ([], some [13, 7, 7]))
          expect "commit_line_served_verifier_accepts" <|
            linedVerify deployModel 512 schnorrInputs noCoins L 13 [13, 7, 7]
          -- A changed token, row or opening: the check's member gives `false`, and the
          -- service stops the verifier at the occurrence of its request
          expectEq "commit_line_check_rejects"
            ([[14, 7, 7], [13, 8, 7], [13, 7, 8], [13, 8, 8]].map (rejectedAt L 13))
            (List.replicate 4 (some (⟨3017⟩, true)))
          -- The role under the scheme's own lines alone asks its requests below: in a world
          -- that gives nothing it does not return
          expectEq "commit_line_unserved_prover_asks_below"
            ((schnorrInputs L.entry.ins 7 13).map fun ins =>
              match (runProcess deployModel noCoins L.prover
                (L.proves deployModel .derived (hideAll deployModel L.prover ins)) 512).1 with
              | .ended (.returned _) => true
              | _ => false)
            (some false)
      -- A line for each round, and the second round's check at two rows
      match commitLines admitted oracleRoundsDecl with
      | none => expect "commit_rounds_resolve" false "oracleRoundsDecl failed to resolve"
      | some L =>
          expectEq "commit_rounds_requests"
            (L.requests.map fun r => (r.key, r.member.hdr.key))
            [(⟨81⟩, ⟨160⟩), (⟨82⟩, ⟨161⟩), (⟨83⟩, ⟨162⟩), (⟨84⟩, ⟨160⟩), (⟨85⟩, ⟨165⟩),
              (⟨86⟩, ⟨164⟩)]
          expectEq "commit_rounds_served_prover" (servedRecord L 7 13)
            (some ([], some [13, 7, 7, 13, 7, 7]))
          expect "commit_rounds_served_verifier_accepts" <|
            linedVerify deployModel 512 schnorrInputs noCoins L 13 [13, 7, 7, 13, 7, 7]
          expectEq "commit_rounds_each_check_rejects"
            ([[13, 7, 8, 13, 7, 7], [13, 7, 7, 13, 7, 8]].map (rejectedAt L 13))
            [some (⟨3117⟩, true), some (⟨3217⟩, true)]
      -- With no commit line the requests are the world's: the verifier's `check` is
      -- acknowledged by a world that answers the unit, whatever the proof holds
      match commitLines admitted oracleUnservedDecl with
      | none => expect "commit_unserved_resolves" false "oracleUnservedDecl failed to resolve"
      | some L =>
          expectEq "commit_unserved_no_request" L.requests.length 0
          expect "commit_unserved_world_acknowledges" <|
            linedVerify deployModel 512 schnorrInputs unitWorld L 13 [13, 7, 8]
      -- What the declaration asks of its modules, with no member looked up
      expectEq "commit_line_asked"
        ((oracleDecl.asks admitted).toOption.join.map fun asked =>
          asked.requested.map fun r => (r.1, r.2.2.slot))
        (some [(⟨[], ⟨3002⟩⟩, CommitSlot.commit), (⟨[], ⟨3009⟩⟩, CommitSlot.opening),
          (⟨[], ⟨3017⟩⟩, CommitSlot.check)])

end Zkc.Core.Tests.CoreExec
