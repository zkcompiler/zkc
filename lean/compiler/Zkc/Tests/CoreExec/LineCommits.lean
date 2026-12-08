import Zkc.Tests.CoreExec.LineHelpers
import Zkc.Core.Scheme.LinesTokens

/-!
Native rows for a scheme with a commit line: two toy commitment modules, a protocol that
commits to its witness, opens it and has the verifier check the opening, and two such rounds
whose oracles are of two types, with a line for each round (its own module and its own
`answer`) and a check at another number of rows in the second.

The rows are: the resolution finds a member for each request; the prover with its lines served
gives the proof and asks the world nothing, and with its requests asked below its proof
holds what the world answered; the verifier with its lines served accepts the proof and refuses a
changed one with the reason `reject` at the occurrence of its `check`.

The toy commitment of a scalar `w` is the point `g^w`; its kept part and its opening are `w`;
a check holds where the opening has that point and the first row is the opening. The toy
commitment of a point is the point, and its kept part and its opening are the point.
-/

namespace Zkc.Core.Tests.CoreExec

open Zkc.Core
open Zkc.Core.Tests.Deployment

/-! ## Two toy commitment modules -/

abbrev dUnit : Ty DeployType := .tuple .nil

/-- The token of a line: the point under the line's sealed name. -/
abbrev dToken (name : Nat) : Ty DeployType := .sealed ⟨name⟩ dPoint

abbrev dPositions (count : Nat) : Ty DeployType := .seq .nat (some count)
abbrev dRows (item : Ty DeployType) (count : Nat) : Ty DeployType := .seq item (some count)

/-- What a module's `commit` gives: the digest and the kept part. -/
abbrev dCommitted (item : Ty DeployType) : Ty DeployType :=
  .tuple (.cons dPoint (.cons item .nil))

abbrev commitOperand (item : Ty DeployType) : Ty DeployType :=
  .tuple (.cons dUnit (.cons item (.cons dUnit .nil)))
abbrev commitResult (name : Nat) (item : Ty DeployType) : Ty DeployType :=
  .tuple (.cons (dToken name) (.cons item .nil))
abbrev openingOperand (item : Ty DeployType) (count : Nat) : Ty DeployType :=
  .tuple (.cons dUnit (.cons item (.cons (dPositions count) .nil)))
abbrev checkOperand (name : Nat) (item : Ty DeployType) (count : Nat) : Ty DeployType :=
  .tuple (.cons dUnit (.cons (dToken name)
    (.cons (dPositions count) (.cons (dRows item count) (.cons item .nil)))))

/-- `CommitSlot.commit` of a scalar, `[unit, scalar, unit] → [(point, scalar)]`: the point
`g^w` and `w`. -/
def fnOracleCommit : Definition deployVocab :=
  .fn ⟨160⟩ [dUnit, dScalar, dUnit] [dCommitted dScalar] false Summary.empty (.mk [0, 1, 2] [
    .op ⟨1⟩ [3] (.row .base) [1],
    .op ⟨2⟩ [4] (.owned .make [dCommitted dScalar] []) [3, 1]] [4])

/-- `CommitSlot.commit` of a point, `[unit, point, unit] → [(point, point)]`: the point, twice. -/
def fnPointCommit : Definition deployVocab :=
  .fn ⟨166⟩ [dUnit, dPoint, dUnit] [dCommitted dPoint] false Summary.empty (.mk [0, 1, 2] [
    .op ⟨1⟩ [3] (.owned .make [dCommitted dPoint] []) [1, 1]] [3])

/-- `CommitSlot.opening` at a number of positions: the kept part. -/
def fnOracleOpening (key : Nat) (item : Ty DeployType) (count : Nat) : Definition deployVocab :=
  .fn ⟨key⟩ [dUnit, item, dPositions count] [item] false Summary.empty (.mk [0, 1, 2] [] [1])

/-- `CommitSlot.check` of a scalar at a number of rows: the opening has the digest, and the
first row is the opening. -/
def fnOracleCheck (key count : Nat) : Definition deployVocab :=
  .fn ⟨key⟩ [dUnit, dPoint, dPositions count, dRows dScalar count, dScalar] [.bool] false
    Summary.empty
    (.mk [0, 1, 2, 3, 4] [
      .op ⟨1⟩ (5 :: (List.range (count - 1)).map (· + 50))
        (.owned .take [dRows dScalar count] []) [3],
      .op ⟨2⟩ [6] (.row .base) [4],
      .op ⟨3⟩ [7] (.row .same) [6, 1],
      .op ⟨4⟩ [8] (.row .sameScalar) [5, 4],
      .op ⟨5⟩ [9] (.owned .boolAnd [] []) [7, 8]] [9])

/-- `CommitSlot.check` of a point at a number of rows: the opening is the digest, and the first
row is the opening. -/
def fnPointCheck (key count : Nat) : Definition deployVocab :=
  .fn ⟨key⟩ [dUnit, dPoint, dPositions count, dRows dPoint count, dPoint] [.bool] false
    Summary.empty
    (.mk [0, 1, 2, 3, 4] [
      .op ⟨1⟩ (5 :: (List.range (count - 1)).map (· + 50))
        (.owned .take [dRows dPoint count] []) [3],
      .op ⟨2⟩ [7] (.row .same) [4, 1],
      .op ⟨3⟩ [8] (.row .same) [5, 4],
      .op ⟨4⟩ [9] (.owned .boolAnd [] []) [7, 8]] [9])

/-- The `answer` of the toy kind at a type of data, `[data, nat] → [data]`: the data at every
position. -/
def fnOracleAnswer (key : Nat) (item : Ty DeployType) : Definition deployVocab :=
  .fn ⟨key⟩ [item, .nat] [item] false Summary.empty (.mk [0, 1] [] [0])

/-- The module of a scalar: `commit`, and `opening` and `check` at one row. -/
def oracleModule : ModuleRef where
  members := [(CommitSlot.commit, ⟨160⟩), (CommitSlot.opening, ⟨161⟩), (CommitSlot.check, ⟨162⟩)]
  lawMembers := []

/-- The module of a scalar without its `opening`. -/
def oracleModuleNoOpening : ModuleRef where
  members := [(CommitSlot.commit, ⟨160⟩), (CommitSlot.check, ⟨162⟩)]
  lawMembers := []

/-- The module of a point: `commit`, and `opening` and `check` at one row and at two, the
definitions at one row first. -/
def pointModule : ModuleRef where
  members := [(CommitSlot.commit, ⟨166⟩), (CommitSlot.opening, ⟨170⟩), (CommitSlot.check, ⟨171⟩),
    (CommitSlot.opening, ⟨167⟩), (CommitSlot.check, ⟨168⟩)]
  lawMembers := []

/-- A commit line of a scalar: the sealed name and the three keys from `base`. -/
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

/-- The commit line of a point: another sealed name, other keys, another module and another
`answer`. -/
def pointLine : Commitment :=
  { oracleLineAt 61 84 with answer := ⟨169⟩, scheme := pointModule }

/-! ## Protocols -/

/-- **One round under a line**, at keys from `k` and names from `v`: the prover commits to
the value named `data` of the type `item`, gives the token, asks for an opening at `count`
positions of the part that the `commit` gave it to keep, gives the row and the opening; the
verifier asks the line's `check` of them. The key of the `commit` is `k + 2`, of the `opening`
`k + 9`, of the `check` `k + 17`. `checked` is the type that the `check` is asked at, `kept`
the type of the kept part that the `commit` is asked at, and `heard` the roles that hear the
`opening`, for the programs that the scheme's rule refuses. -/
def oracleRound (k v : Nat) (line : Commitment) (item : Ty DeployType) (data count : Nat)
    (checked : Ty DeployType := dUnit) (kept : Ty DeployType := item) (heard : List Role := []) :
    List (Instruction (ProtocolRaw deployVocab) (List Role)) := [
  .op ⟨k⟩ [v] (.compute [0] (.owned .make [dUnit] [])) [],
  .op ⟨k + 1⟩ [v + 1] (.compute [0] (.owned .make [commitOperand item] [])) [v, data, v],
  .op ⟨k + 2⟩ [v + 2]
    (.event (.given (.request line.commit) 0 []) (commitResult line.name.number kept)) [v + 1],
  .op ⟨k + 3⟩ [v + 3]
    (.compute [0] (.owned .get [commitResult line.name.number kept] [0])) [v + 2],
  .op ⟨k + 4⟩ [v + 4]
    (.compute [0] (.owned .get [commitResult line.name.number kept] [1])) [v + 2],
  .op ⟨k + 5⟩ [v + 5] (.event (.flow .message 0 [1]) (dToken line.name.number)) [v + 3],
  .op ⟨k + 6⟩ [v + 6] (.compute [0] (.literal .nat [0])) [],
  .op ⟨k + 7⟩ [v + 7] (.compute [0] (.owned .seqFill [dPositions count] [])) [v + 6],
  .op ⟨k + 8⟩ [v + 8] (.compute [0] (.owned .make [openingOperand item count] []))
    [v, if kept = item then v + 4 else data, v + 7],
  .op ⟨k + 9⟩ [v + 9] (.event (.given (.request line.opening) 0 heard) item) [v + 8],
  .op ⟨k + 10⟩ [v + 10] (.event (.flow .message 0 [1]) item) [data],
  .op ⟨k + 11⟩ [v + 11] (.event (.flow .message 0 [1]) item) [v + 9],
  .op ⟨k + 12⟩ [v + 12] (.compute [1] (.owned .make [dUnit] [])) [],
  .op ⟨k + 13⟩ [v + 13] (.compute [1] (.literal .nat [0])) [],
  .op ⟨k + 14⟩ [v + 14] (.compute [1] (.owned .seqFill [dPositions count] [])) [v + 13],
  .op ⟨k + 15⟩ [v + 15] (.compute [1] (.owned .seqFill [dRows item count] [])) [v + 10],
  .op ⟨k + 16⟩ [v + 16]
    (.compute [1] (.owned .make [checkOperand line.name.number item count] []))
    [v + 12, v + 5, v + 14, v + 15, v + 11],
  .op ⟨k + 17⟩ [v + 17] (.event (.given (.request line.check) 1 []) checked) [v + 16]]

/-- A commitment to the witness, an opening and its check (`key = 340`). -/
def oracleProto : Definition deployVocab :=
  .protocol ⟨340⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] (oracleRound 3000 10 oracleLine dScalar 0 1) [])

/-- **Two rounds whose oracles are of two types**, each under its own line: the witness, a
scalar, with one row; then the statement, a point, with two rows (`key = 341`). -/
def oracleRoundsProto : Definition deployVocab :=
  .protocol ⟨341⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1]
      (oracleRound 3100 10 oracleLine dScalar 0 1 ++ oracleRound 3200 40 pointLine dPoint 1 2) [])

/-- The verifier's `check` has a reply that it reads: a Boolean (`key = 342`). -/
def oracleRepliedProto : Definition deployVocab :=
  .protocol ⟨342⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] (oracleRound 3300 10 oracleLine dScalar 0 1 .bool) [])

/-- Another request beside the line's (`key = 343`). -/
def oracleOtherRequestProto : Definition deployVocab :=
  .protocol ⟨343⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] (oracleRound 3400 10 oracleLine dScalar 0 1 ++
      [.op ⟨3450⟩ [70] (.event (.given (.request ⟨99⟩) 0 []) dScalar) [0]]) [])

/-- The verifier commits (`key = 344`). -/
def oracleReaderCommitsProto : Definition deployVocab :=
  .protocol ⟨344⟩ 2 [⟨dScalar, [0, 1]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨3500⟩ [10] (.compute [1] (.owned .make [dUnit] [])) [],
      .op ⟨3501⟩ [11] (.compute [1] (.owned .make [commitOperand dScalar] [])) [10, 0, 10],
      .op ⟨3502⟩ [12] (.event (.given (.request ⟨81⟩) 1 []) (commitResult 60 dScalar)) [11],
      .op ⟨3503⟩ [13] (.event (.flow .message 0 [1]) dScalar) [0]] [])

/-- The `commit` of a line gives a kept part of another type than its `opening` takes: the
requests of the line are of two instances of its module (`key = 345`). -/
def oracleTwoInstancesProto : Definition deployVocab :=
  .protocol ⟨345⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] (oracleRound 3600 10 oracleLine dScalar 0 1 dUnit dPoint) [])

/-- A third role hears the prover's `opening` (`key = 346`). -/
def oracleHeardProto : Definition deployVocab :=
  .protocol ⟨346⟩ 3 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1, 2]⟩] []
    (.mk [0, 1] (oracleRound 3700 10 oracleLine dScalar 0 1 (heard := [2])) [])

def commitProgram : NamedProgram deployVocab where
  definitions := suiteAndLayoutDefs ++ [fnOracleCommit, fnOracleOpening 161 dScalar 1,
    fnOracleCheck 162 1, fnOracleAnswer 163 dScalar, fnPointCommit, fnOracleOpening 167 dPoint 2,
    fnPointCheck 168 2, fnOracleAnswer 169 dPoint, fnOracleOpening 170 dPoint 1,
    fnPointCheck 171 1, oracleProto, oracleRoundsProto, oracleRepliedProto,
    oracleOtherRequestProto, oracleReaderCommitsProto, oracleTwoInstancesProto,
    oracleHeardProto]

/-! ## Declarations -/

def oracleDecl : Declaration :=
  { authoredDecl with key := ⟨80⟩, entry := ⟨340⟩, commits := [oracleLine] }

def oracleRoundsDecl : Declaration :=
  { authoredDecl with key := ⟨81⟩, entry := ⟨341⟩, commits := [oracleLine, pointLine] }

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

/-- A world that answers the two requests of the prover in `oracleProto` by values that the
module does not compute: a `commit` by the token `20` and the kept part `3`, an `opening` by
`4`. -/
private def otherWorld : Source deployModel := fun _ τ =>
  match τ with
  | .tuple (.cons (.sealed _ (.nominal .point)) (.cons (.nominal .scalar) .nil)) =>
      some ((20 : Nat), (3 : Nat), ())
  | .nominal .scalar => some (4 : Nat)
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

/-- The sealed name and the token of an opening whose token is a point. -/
private def openingToken : Lines.Opening deployModel → Option (Key × Nat)
  | ⟨name, .nominal .point, token, _, _, _⟩ => some (name, (token : Nat))
  | _ => none

/-- The openings that the requests of a process are (`Lines.opened`), in order, each request
acknowledged by the unit: `none` for a request that the lines do not open. The walk ends at
any other effect, and at a request that the unit does not answer. -/
private def openingsOf (L : Lines deployVocab) {A : Type} :
    Program deployModel A → Nat → List (Option (Key × Nat))
  | .call (.own (.request service) _ _ ins payload τ) k, limit + 1 =>
      ((L.opened deployModel service ins payload).bind openingToken) ::
        match τ, k with
        | .tuple .nil, k => openingsOf L (k ()) limit
        | _, _ => []
  | _, _ => []

/-- The openings of the checks of the verifier under the scheme's own lines, on a proof. -/
private def verifierOpenings (L : Lines deployVocab) (statement : Nat) (proof : List Nat) :
    Option (List (Option (Key × Nat))) :=
  match schnorrInputs L.entry.ins 0 statement, asUnits deployModel L proof with
  | some ins, some units =>
      some (openingsOf L
        (L.verifies deployModel .derived (hideAll deployModel L.verifier ins) units) 64)
  | _, _ => none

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
          -- Each request of the verifier is a check that the lines open, and its opening
          -- is on the token that the verifier got: the proof's first unit
          expectEq "commit_line_verifier_opens_got_token"
            ([[13, 7, 7], [14, 7, 7]].map (verifierOpenings L 13))
            [some [some (⟨60⟩, 13)], some [some (⟨60⟩, 14)]]
          -- The role under the scheme's own lines alone asks its two requests below: the
          -- world answers them, and the proof holds the world's token and opening
          expectEq "commit_line_unserved_prover_asks_below"
            ((schnorrInputs L.entry.ins 7 13).map fun ins =>
              let run := runProcess deployModel otherWorld L.prover
                (L.proves deployModel .derived (hideAll deployModel L.prover ins)) 512
              ((askedOfWorld run.2).map (·.1),
                match run.1 with
                | .ended (.returned out) => unitsOf deployModel L out.2
                | _ => none))
            (some ([some ⟨81⟩, some ⟨82⟩], some [20, 7, 4]))
      -- A line for each round, of two types of data: each line has its own module and its
      -- own `answer`, and the second round's members are found at two rows, after the
      -- module's definitions at one row
      match commitLines admitted oracleRoundsDecl with
      | none => expect "commit_rounds_resolve" false "oracleRoundsDecl failed to resolve"
      | some L =>
          expectEq "commit_rounds_requests"
            (L.commits.map fun c => (c.line.name, c.answer.hdr.key),
              L.requests.map fun r => (r.line.name, r.key, r.member.hdr.key))
            ([(⟨60⟩, ⟨163⟩), (⟨61⟩, ⟨169⟩)],
              [(⟨60⟩, ⟨81⟩, ⟨160⟩), (⟨60⟩, ⟨82⟩, ⟨161⟩), (⟨60⟩, ⟨83⟩, ⟨162⟩),
                (⟨61⟩, ⟨84⟩, ⟨166⟩), (⟨61⟩, ⟨85⟩, ⟨167⟩), (⟨61⟩, ⟨86⟩, ⟨168⟩)])
          expectEq "commit_rounds_served_prover" (servedRecord L 7 13)
            (some ([], some [13, 7, 7, 13, 13, 13]))
          expect "commit_rounds_served_verifier_accepts" <|
            linedVerify deployModel 512 schnorrInputs noCoins L 13 [13, 7, 7, 13, 13, 13]
          expectEq "commit_rounds_verifier_opens_got_tokens"
            (verifierOpenings L 13 [13, 7, 7, 14, 13, 13])
            (some [some (⟨60⟩, 13), some (⟨61⟩, 14)])
          expectEq "commit_rounds_each_check_rejects"
            ([[13, 7, 8, 13, 13, 13], [13, 7, 7, 13, 13, 14], [13, 7, 7, 14, 13, 13]].map
              (rejectedAt L 13))
            [some (⟨3117⟩, true), some (⟨3217⟩, true), some (⟨3217⟩, true)]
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
