module

public import Quod.Store.Link
public import Quod.Datum.Scheme
public import Quod.Description.Hearer
import QuodTests.Support.KernelRfl

/-!
Examples that go through every boundary of the datum: a three-move protocol with its check,
and the programs that projection gives for it; a generic loop whose slot's type mentions a
family of the definition, with a concrete definition that fills it at a family of tables
that halve by round; a description with a loop that carries a public claim and a private
table; a description that calls another and branches among everyone.
-/

namespace QuodTests.Description.Thread

open Quod.Datum

@[expose] public section

def field : Ty := .primitive key% "field"
def group : Ty := .primitive key% "group"
def noStatics : StaticArgs := ⟨[], []⟩

def function (key : Key) (parameters : List Ty) (result : Ty) : FunctionDecl :=
  ⟨key, ⟨0, []⟩, parameters, result, false, false⟩

def vocabulary : Vocabulary where
  types := [⟨key% "field", true⟩, ⟨key% "group", false⟩]
  functions := [function key% "group.eq" [group, group] .bool,
    function key% "field.add" [field, field] field, function key% "field.mul" [field, field] field,
    function key% "group.exp" [group, field] group, function key% "group.mul" [group, group] group,
    function key% "group.generator" [] group]
  operations := []
  kinds := []

/-! ## A three-move protocol -/

/-- `g ^ z = a * h ^ c`, of the claim `h`, the commitment `a`, the coin `c` and the response
`z`. -/
def check : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [group, group, field, field], .bool, ⟨[], []⟩⟩
  body := .mk [
    .compute group (.function key% "group.generator" noStatics []),
    .compute group (.function key% "group.exp" noStatics [0, 1]),
    .compute group (.function key% "group.exp" noStatics [5, 3]),
    .compute group (.function key% "group.mul" noStatics [5, 0]),
    .compute .bool (.function key% "group.eq" noStatics [2, 0])] 0

def unit : Ty := .tuple []

/-- The public transcript: the commitment, the coin, the response. -/
def transcript : Ty := .tuple [group, field, field]

/-- The prover (role 0) knows `x` with `h = g ^ x`; the public verifier is role 1. At the
start the values in scope are the claim `h`, the prover's witness `x` and the verifier's
empty witness. The output claim and both results are the empty tuple. -/
def schnorr : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [check.signature]
  packages := []
  protocols := []
  signature := {
    naturals := 0
    roles := [⟨false, field, unit, [Core.sample.key], [Core.send.key], []⟩,
      ⟨true, unit, unit, ⟨[], []⟩, [Core.coin.key], []⟩]
    claim := group
    output := unit
    transcript := transcript
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .perform 0 field Core.sample.key ⟨[], [field]⟩ [],
    .own 0 (.compute group (.function key% "group.generator" noStatics [])),
    .own 0 (.compute group (.function key% "group.exp" noStatics [0, 1])),
    .send 0 group 0,
    .coin 1 field,
    .own 0 (.compute field (.function key% "field.mul" noStatics [0, 6])),
    .own 0 (.compute field (.function key% "field.add" noStatics [5, 0])),
    .send 0 field 0,
    .tell 0 [] [10, 4, 3, 0],
    .shared (.compute unit (.tuple []))] [0, 0, 0]

/-! The transcript, role programs and decision for this description. -/

example : (schnorr.view []).map (·.transcript) = .ok schnorr.signature.transcript := by
  kernel_rfl

/-- The result of a role's program: the transcript, the output claim, the role's own result. -/
def result : Ty := .tuple [transcript, unit, .tuple [unit]]

/-- The prover's program, of the claim `h` and the witness `x`. A send is the operation and
the value sent stays the prover's own. -/
def proverProgram : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [check.signature]
  packages := []
  signature := ⟨2, [group, field], result, [Core.sample.key, Core.send.key, Core.getCoin.key]⟩
  body := .mk [
    .op field Core.sample.key ⟨[], [field]⟩ [],
    .compute group (.function key% "group.generator" noStatics []),
    .compute group (.function key% "group.exp" noStatics [0, 1]),
    .op unit Core.send.key ⟨[], [group]⟩ [0],
    .op field Core.getCoin.key ⟨[], [field]⟩ [],
    .compute field (.function key% "field.mul" noStatics [0, 5]),
    .compute field (.function key% "field.add" noStatics [5, 0]),
    .op unit Core.send.key ⟨[], [field]⟩ [0],
    .compute unit (.tuple []),
    .compute transcript (.tuple [6, 4, 2]),
    .compute (.tuple [unit]) (.tuple [1]),
    .compute result (.tuple [1, 2, 0])] 0

example : project schnorr [0] = .ok proverProgram := by kernel_rfl

/-- The verifier's program, of the claim `h` and its empty witness. -/
def verifierProgram : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [check.signature]
  packages := []
  signature := ⟨2, [group, unit], result, [Core.coin.key, Core.receive.key]⟩
  body := .mk [
    .op group Core.receive.key ⟨[], [group]⟩ [],
    .op field Core.coin.key ⟨[], [field]⟩ [],
    .op field Core.receive.key ⟨[], [field]⟩ [],
    .compute unit (.tuple []),
    .compute transcript (.tuple [3, 2, 1]),
    .compute (.tuple [unit]) (.tuple [1]),
    .compute result (.tuple [1, 2, 0])] 0

example : project schnorr [1] = .ok verifierProgram := by kernel_rfl

/-- The decision, of the claim `h` and the transcript: the public values are read off the
transcript, the check is called on them, and a false result is a rejection. -/
def schnorrDecision : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [check.signature]
  packages := []
  signature := ⟨0, [group, transcript], unit, ⟨[], []⟩⟩
  body := .mk [
    .compute group (.project 0 0),
    .compute field (.project 1 1),
    .compute field (.project 2 2),
    .call .bool 0 [] [4, 2, 1, 0],
    .branch unit .boolean 0 [
      ending .reject Core.unit,
      .mk [.compute unit (.tuple [])] 0],
    .compute unit (.tuple [])] 0

example : decision schnorr = .ok schnorrDecision := by kernel_rfl

/-- The hearer of the public verifier: the empty witness, the call of the verifier's program
at the claim and the witness, where the address of each role is its position, and the
transcript of what the program gives. Its operations are the program's. -/
def hearerProgram : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [verifierProgram.signature]
  packages := []
  signature := ⟨0, [group], transcript, [Core.coin.key, Core.receive.key]⟩
  body := .mk [
    .compute unit (.tuple []),
    .call result 0 [.literal 0, .literal 1] [1, 0],
    .compute transcript (.project 0 0)] 0

example : hearerCode vocabulary 2 verifierProgram.signature 1 group transcript =
    hearerProgram := by kernel_rfl

-- The verifier of the three moves only hears.
example : schnorr.passive = .ok () := by kernel_rfl

/-! ## A slot whose type mentions a family -/

/-- The state with `done` rounds done and `left` rounds left: the family's two arguments. -/
def stateAt (done left : Size) : Ty := .parameter 0 [done, left]

/-- `rounds` steps from a state. The step is a slot; its type mentions the family of states.
The natural is the number of rounds. The step's naturals are the rounds done before it and the
rounds after it: it takes the state with one more round left than there are after it, and
gives the state with one more round done. -/
def iterate : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := [⟨2, .any⟩]
  interfaces := []
  slots := [⟨2, [stateAt (.parameter 0) ((Size.parameter 1).add (.literal 1))],
    stateAt ((Size.parameter 0).add (.literal 1)) (.parameter 1), ⟨[], []⟩⟩]
  packages := []
  signature := ⟨1, [stateAt (.literal 0) (.parameter 0)], stateAt (.parameter 0) (.literal 0),
    ⟨[], []⟩⟩
  body := .mk [
    .loop (.tuple [stateAt (.parameter 0) (.literal 0), .sequence unit (.parameter 0)])
      (.parameter 0) (stateAt (.index 0) (.index 1)) 0 [] unit
      (.mk [
        .call (stateAt ((Size.index 0).add (.literal 1)) (.index 1)) 0 [.index 0, .index 1] [0],
        .compute unit (.tuple []),
        .compute (.tuple [stateAt ((Size.index 0).add (.literal 1)) (.index 1), unit])
          (.tuple [1, 0])] 0),
    .compute (stateAt (.parameter 0) (.literal 0)) (.project 0 0)] 0

/-- A table of two to `exponent` field elements. -/
def table (exponent : Size) : Ty := .sequence field (Size.two exponent)

/-- A step that halves a table: with `after` rounds after it, it takes the table of
`2 ^ (after + 1)` items and gives the table of `2 ^ after`. Its naturals are the rounds done
and the rounds after. The primitive is declared at the size of the table that it gives. -/
def halve : Def where
  vocabulary := ⟨[⟨key% "field", true⟩],
    [⟨key% "table.fold", ⟨1, []⟩, [table ((Size.parameter 0).add (.literal 1))],
      table (.parameter 0), false, false⟩], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨2, [table ((Size.parameter 1).add (.literal 1))], table (.parameter 1),
    ⟨[], []⟩⟩
  body := .mk [
    .compute (table (.parameter 1)) (.function key% "table.fold" ⟨[.parameter 1], []⟩ [0])] 0

/-- The family that the generic loop is linked at. Its arguments are the innermost public
naturals, the first outermost: of the rounds done and the rounds left, the innermost is the
rounds left. -/
def tables : Ty := table (.index 0)

/-- The slot's type at the family is, as data, the type of the definition that fills it: the
parameters and the result. The slot's own naturals stay. -/
example :
    iterate.slots.map (fun slot =>
        (slot.parameters.map (Ty.instantiate [.parameter 0, .parameter 1] [tables]),
          Ty.instantiate [.parameter 0, .parameter 1] [tables] slot.result)) =
      [(halve.signature.parameters, halve.signature.result)] := rfl

/-- In `halve`, the primitive's declared types at the static argument of the use are, as data,
the types of `halve`: the table of one more round is the table of twice as many items. -/
example :
    halve.vocabulary.functions.map (fun declaration =>
        (declaration.parameters.map (Ty.instantiate [.parameter 1] []),
          Ty.instantiate [.parameter 1] [] declaration.result)) =
      [(halve.signature.parameters, halve.signature.result)] := rfl
example :
    table ((Size.parameter 1).add (.literal 1)) =
      .sequence field ((Size.literal 2).mul (Size.two (.parameter 1))) := by decide +kernel

/-! ## Rounds: a loop of a description

Rounds of a sum check, at the boundaries. The natural is the number of rounds. The claim is
carried publicly; the prover's table, which halves by round, is carried by the prover alone
and written with the rounds left. Each round the prover sends a message, the verifier a
coin, a check is told, and everyone computes the next claim. -/

def pair : Ty := .tuple [field, field]

/-- The public transcript: a pair of field elements for each round. -/
def roundsTranscript : Ty := .tuple [.sequence pair (.parameter 0)]

/-- The rounds, of one natural, the number of rounds. The prover (role 0) starts with the table
of two to that many items and ends with the table of one; the public verifier is role 1. At
the start the values in scope are the claim, the prover's table and the verifier's empty
witness. The output claim is the last claim. -/
def rounds : Description where
  vocabulary := ⟨[⟨key% "field", true⟩],
    [function key% "field.mul" [field, field] field,
      ⟨key% "round.message", ⟨1, []⟩, [table (.parameter 0)], field, false, false⟩],
    [], []⟩
  families := []
  interfaces := []
  slots := [⟨0, [field, field], .bool, ⟨[], []⟩⟩, halve.signature]
  packages := []
  protocols := []
  signature := {
    naturals := 1
    roles := [
      ⟨false, table (.parameter 0), table (.literal 0), ⟨[], []⟩, [Core.send.key], []⟩,
      ⟨true, unit, unit, ⟨[], []⟩, [Core.coin.key], []⟩]
    claim := field
    output := field
    transcript := roundsTranscript
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .loop (.parameter 0)
      [⟨.everyone, field, 2⟩, ⟨.roles [0], table (.index 1), 1⟩] []
      (.mk [
        .own 0 (.compute field (.function key% "round.message"
          ⟨[(Size.index 1).add (.literal 1)], []⟩ [0])),
        .send 0 field 0,
        .coin 1 field,
        .tell 0 [] [4, 1],
        .shared (.compute field (.function key% "field.mul" noStatics [1, 0])),
        .own 0 (.call (table (.index 1)) 1 [.index 0, .index 1] [4])] [1, 0]),
    .shared (.compute unit (.tuple []))] [3, 2, 0]

example : (rounds.view []).map (·.transcript) = .ok rounds.signature.transcript := by
  kernel_rfl

/-- The verifier's program: its loop carries the claim and not the table, and gives the
round's transcript as the item. -/
def roundsVerifier : Def where
  vocabulary := rounds.vocabulary
  families := []
  interfaces := []
  slots := rounds.slots
  packages := []
  signature := ⟨3, [field, unit], .tuple [roundsTranscript, field, .tuple [unit]],
    [Core.coin.key, Core.receive.key]⟩
  body := .mk [
    .compute (.tuple [field]) (.tuple [1]),
    .loop (.tuple [.tuple [field], .sequence pair (.parameter 0)]) (.parameter 0)
      (.tuple [field]) 0 [] pair
      (.mk [
        .compute field (.project 0 0),
        .op field Core.receive.key ⟨[], [field]⟩ [],
        .op field Core.coin.key ⟨[], [field]⟩ [],
        .compute field (.function key% "field.mul" noStatics [1, 0]),
        .compute pair (.tuple [2, 1]),
        .compute (.tuple [field]) (.tuple [1]),
        .compute (.tuple [.tuple [field], pair]) (.tuple [0, 1])] 0),
    .compute (.tuple [field]) (.project 0 0),
    .compute field (.project 0 0),
    .compute (.sequence pair (.parameter 0)) (.project 2 1),
    .compute unit (.tuple []),
    .compute roundsTranscript (.tuple [1]),
    .compute (.tuple [unit]) (.tuple [1]),
    .compute (.tuple [roundsTranscript, field, .tuple [unit]]) (.tuple [1, 4, 0])] 0

example : project rounds [1] = .ok roundsVerifier := by kernel_rfl

/-- The decision: it reads the sequence of the rounds' transcripts, and the loop reads it
round by round, so that in each round the round's transcript is a value of the body, after
the carried claim. It calls the check and computes the next claim. -/
def roundsDecision : Def where
  vocabulary := rounds.vocabulary
  families := []
  interfaces := []
  slots := rounds.slots
  packages := []
  signature := ⟨1, [field, roundsTranscript], field, ⟨[], []⟩⟩
  body := .mk [
    .compute (.sequence pair (.parameter 0)) (.project 0 0),
    .compute (.tuple [field]) (.tuple [2]),
    .loop (.tuple [.tuple [field], .sequence unit (.parameter 0)]) (.parameter 0)
      (.tuple [field]) 0 [1] unit
      (.mk [
        .compute field (.project 0 0),
        .compute field (.project 2 0),
        .compute field (.project 3 1),
        .call .bool 0 [] [2, 1],
        .branch unit .boolean 0 [
          ending .reject Core.unit,
          .mk [.compute unit (.tuple [])] 0],
        .compute field (.function key% "field.mul" noStatics [3, 2]),
        .compute (.tuple [field]) (.tuple [0]),
        .compute unit (.tuple []),
        .compute (.tuple [.tuple [field], unit]) (.tuple [1, 0])] 0),
    .compute (.tuple [field]) (.project 0 0),
    .compute field (.project 0 0),
    .compute unit (.tuple [])] 1

example : decision rounds = .ok roundsDecision := by kernel_rfl

/-- The prover's loop carries the claim and the table, whose type mentions the round. -/
example :
    (project rounds [0]).map (·.signature) =
      .ok ⟨3, [field, table (.parameter 0)],
        .tuple [roundsTranscript, field, .tuple [table (.literal 0)]],
        [Core.send.key, Core.getCoin.key]⟩ := by kernel_rfl

/-- An item that is a natural below its position and one below the number of items after it,
as a sequence binds the two. -/
def belowBoth : Ty := .tuple [.bounded (.index 0), .bounded (.index 1)]

/-- The item of a sequence at a position that is known statically. The declared types at the
position and the number of items after it are a sequence of one more item than the two, and
the item there. The family reads the two naturals as a sequence binds them. -/
example :
    Core.sequenceGet.parameters.map (Ty.instantiate [.literal 1, .literal 2] [belowBoth]) =
      [.sequence belowBoth (.literal 4)] := rfl
example :
    Ty.instantiate [.literal 1, .literal 2] [belowBoth] Core.sequenceGet.result =
      .tuple [.bounded (.literal 1), .bounded (.literal 2)] := rfl

/-! ## A call and a branch among everyone

The three-move protocol is called; then, by a public coin, the protocol ends or the prover
sends one more value. -/

def outerTranscript : Ty := .tuple [transcript, .bool, .variant [.tuple [], .tuple [field]]]

def outer : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  protocols := [schnorr.signature]
  signature := {
    naturals := 0
    roles := [⟨false, field, field, [Core.sample.key], [Core.send.key], []⟩,
      ⟨true, unit, unit, ⟨[], []⟩, [Core.coin.key], []⟩]
    claim := group
    output := .bool
    transcript := outerTranscript
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .invoke 0 [] [0, 1] 2 [1, 0] unit [unit, unit] transcript,
    .coin 1 .bool,
    .branch .everyone .boolean 0 [⟨.everyone, .bool⟩, ⟨.roles [0], field⟩] [
      .mk [.shared (.compute .bool (.boolean false))] [0, 7],
      .mk [.send 0 field 6, .shared (.compute .bool (.boolean true))] [0, 1]]] [1, 0, 5]

example : (outer.view []).map (·.transcript) = .ok outer.signature.transcript := by
  kernel_rfl

/-- A program's slots are the description's and then one for each call: here the called
description's program for the same roles, and for the decision its decision. -/
example : (project outer [0]).map (·.slots) =
    .ok [schnorr.signature.program (RoleSet.of schnorr.signature [0])] := by kernel_rfl
example : (project outer [0]).map (·.slots) = (project schnorr [0]).map ([·.signature]) := by kernel_rfl
example : (decision outer).map (·.slots) = (decision schnorr).map ([·.signature]) := by kernel_rfl

/-! ## The declarations in scope

A core declaration is in scope of every unit; the unit's vocabulary lists its own only. -/

example : vocabulary.operationInScope? Core.send.key = some Core.send := by decide
example : vocabulary.operation? Core.send.key = none := by decide
example : vocabulary.functionInScope? key% "group.exp" = some (function key% "group.exp" [group, field] group) := by
  decide
example : vocabulary.functionInScope? Core.sequenceGet.key = some Core.sequenceGet := by decide

/-- The item of a sequence at a position of the run: a sequence of field elements of the
length, and a natural below the length; the item's type does not depend on the position. -/
example :
    (Core.sequenceItem.parameters.map (Ty.instantiate [.parameter 0] [field]),
        Ty.instantiate [.parameter 0] [field] Core.sequenceItem.result) =
      ([.sequence field (.parameter 0), .bounded (.parameter 0)], field) := rfl

/-- A coin from bytes is a case: no coin, or the coin. -/
example : Ty.instantiate [] [field] Core.coinDecode.result = .variant [unit, field] := rfl
example : Core.coinDecode.guarded = false := rfl

/-! ## The core's lists are in the order of their keys -/

/-- Whether naturals increase. -/
def increasing : List Nat → Bool
  | first :: second :: rest => decide (first < second) && increasing (second :: rest)
  | _ => true

example : increasing (Core.vocabulary.functions.map (·.key.code)) = true := by decide
example : increasing (Core.vocabulary.operations.filterMap fun declaration =>
    match declaration.key with
    | .declared key => some key.code
    | .ofKind _ _ => none) = true := by decide

/-! ## What a program performs, and its interface

What a role says in public is an operation of every program that holds the role, the program
of all the roles too. The interface of a program is computed from the records of the roles,
and it is what the program performs. -/

/-- The statements of a body that are operations, by key. -/
def operationsOf : Body → List OperationKey
  | .mk statements _ => statements.filterMap fun
    | .op _ key _ _ => some key
    | _ => none

/-- Two lists hold the same keys. -/
def sameKeys (left right : List OperationKey) : Bool :=
  left.all right.contains && right.all left.contains

/-- A reading of the program of a set of roles, where the description has one. -/
def ofProgram {α : Type} (description : Description) (roles : List Nat) (read : Def → α) :
    Option α :=
  (project description roles).toOption.map read

/-- The interface of the program of a set of roles is what its body performs: no exchange is
declared that the program does not perform. -/
def interfaceIsPerformed (description : Description) (roles : List Nat) : Bool :=
  ofProgram description roles (fun program =>
    sameKeys program.signature.interface.keys (operationsOf program.body)) == some true

-- All the roles: the sample, and what is said in public, the coin among it.
example : ofProgram schnorr [0, 1] (operationsOf ·.body) =
    some [Core.sample.key, Core.send.key, Core.coin.key, Core.send.key] := by decide +kernel
example : ofProgram schnorr [0, 1] (·.signature.interface) =
    some [Core.sample.key, Core.send.key, Core.coin.key] := by decide +kernel

-- For every set of roles, the interface is what the body performs: no exchange is declared
-- that the program does not perform.
example : [[], [0], [1], [0, 1]].all (interfaceIsPerformed schnorr) = true := by decide +kernel

-- No role: the program only hears.
example : ofProgram schnorr [] (·.signature.interface) =
    some [Core.receive.key, Core.getCoin.key] := by decide +kernel

/-- A third role only listens while roles 0 and 1 run the three-move protocol. -/
def watched : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  protocols := [schnorr.signature]
  signature := {
    naturals := 0
    roles := [⟨false, field, unit, [Core.sample.key], [Core.send.key], []⟩,
      ⟨true, unit, unit, ⟨[], []⟩, [Core.coin.key], []⟩,
      ⟨false, unit, unit, ⟨[], []⟩, [], []⟩]
    claim := group
    output := unit
    transcript := .tuple [transcript]
    decisionInterface := ⟨[], []⟩ }
  body := .mk [.invoke 0 [] [0, 1] 3 [2, 1] unit [unit, unit] transcript] [2, 1, 0, 4]

-- Roles 0 and 1 are all the roles of the called description. Whether a third role listens
-- or not, they call the same program of it.
example : (project watched [0, 1]).map (·.slots) =
    (project schnorr [0, 1]).map ([·.signature]) := by kernel_rfl
example : (project watched [0, 1, 2]).map (·.slots) =
    (project schnorr [0, 1]).map ([·.signature]) := by kernel_rfl
example : ofProgram watched [0, 1] (·.slots.map (·.interface)) =
    some [⟨[Core.sample.key, Core.send.key, Core.coin.key], []⟩] := by decide +kernel

-- The third role's slot is the called description's program of no role.
example : (project watched [2]).map (·.slots) = (project schnorr []).map ([·.signature]) := by kernel_rfl

/-- One role plays both roles of the called description: role 0 proves to itself, with an
empty witness of its own for the verifier that it plays. -/
def alone : Description :=
  { watched with
    signature := { watched.signature with
      roles := [⟨false, field, unit, [Core.sample.key], [Core.send.key, Core.coin.key], []⟩,
        ⟨false, unit, unit, ⟨[], []⟩, [], []⟩,
        ⟨false, unit, unit, ⟨[], []⟩, [], []⟩] }
    body := .mk [
      .own 0 (.compute unit (.tuple [])),
      .invoke 0 [] [0, 0] 4 [3, 0] unit [unit, unit] transcript] [2, 1, 6, 5] }

-- Every set of roles has a program. Role 0 calls the called description's program of both
-- its roles; a role that plays none calls its program of no role.
example : [[], [0], [1], [2], [0, 1], [0, 1, 2]].all
    (fun roles => (project alone roles).toOption.isSome) = true := by decide +kernel
example : (project alone [0]).map (·.slots) = (project schnorr [0, 1]).map ([·.signature]) := by kernel_rfl
example : (project alone [1]).map (·.slots) = (project schnorr []).map ([·.signature]) := by kernel_rfl
example : ofProgram alone [0] (·.signature.interface) =
    some [Core.sample.key, Core.send.key, Core.coin.key] := by decide +kernel

/-- The naturals of the calls of a body. -/
def callNaturals : Body → List (List Size)
  | .mk statements _ => statements.filterMap fun
    | .call _ _ naturals _ => some naturals
    | _ => none

-- The called program gets the addresses of the roles that play its own.
example : ofProgram watched [0, 1] (callNaturals ·.body) =
    some [[.parameter 0, .parameter 1]] := by decide +kernel
example : ofProgram alone [0] (callNaturals ·.body) =
    some [[.parameter 0, .parameter 0]] := by decide +kernel

/-! ## A private send names its channel

A dealer gives one bit to each of two roles. With the receivers swapped, the dealer's program
is another program: the channel of each send is in it. -/

def delivery (swapped : Bool) : Description where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  protocols := []
  signature := {
    naturals := 0
    roles := [⟨false, unit, unit, ⟨[], []⟩, [], [1, 2]⟩,
      ⟨false, unit, .bool, ⟨[], []⟩, [], []⟩,
      ⟨false, unit, .bool, ⟨[], []⟩, [], []⟩]
    claim := unit
    output := unit
    transcript := unit
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .own 0 (.compute .bool (.boolean false)),
    .own 0 (.compute .bool (.boolean true)),
    .sendTo 0 (if swapped then 2 else 1) .bool 1,
    .sendTo 0 (if swapped then 1 else 2) .bool 1]
    ([7, 6] ++ (if swapped then [0, 1] else [1, 0]))

/-- The operations of a body with their naturals. -/
def channelsOf : Body → List (OperationKey × List Size)
  | .mk statements _ => statements.filterMap fun
    | .op _ key statics _ => some (key, statics.naturals)
    | _ => none

example : ofProgram (delivery false) [0] (channelsOf ·.body) =
    some [(Core.sendTo.key, [.parameter 0, .parameter 1]),
     (Core.sendTo.key, [.parameter 0, .parameter 2])] := by decide +kernel
example : ofProgram (delivery true) [0] (channelsOf ·.body) =
    some [(Core.sendTo.key, [.parameter 0, .parameter 2]),
     (Core.sendTo.key, [.parameter 0, .parameter 1])] := by decide +kernel
example : ofProgram (delivery false) [1] (channelsOf ·.body) =
    some [(Core.receiveFrom.key, [.parameter 0, .parameter 1])] := by decide +kernel

-- The dealer and the first receiver together: the send between them is a binding, the other
-- stays on its channel.
example : ofProgram (delivery false) [0, 1] (channelsOf ·.body) =
    some [(Core.sendTo.key, [.parameter 0, .parameter 2])] := by decide +kernel

-- All three: no operation is left.
example : ofProgram (delivery false) [0, 1, 2] (channelsOf ·.body) = some [] := by decide +kernel

example : [[], [0], [1], [2], [0, 1], [1, 2], [0, 1, 2]].all
    (interfaceIsPerformed (delivery false)) = true := by decide +kernel

/-! Two roles each send a bit to a third. Which of them sends first is in the third role's
program: it gets on the channel of the first sender, then on that of the second. So the two
orders give the receiver two programs. -/

def gathering (zeroFirst : Bool) : Description where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  protocols := []
  signature := {
    naturals := 0
    roles := [⟨false, unit, unit, ⟨[], []⟩, [], [1]⟩,
      ⟨false, unit, .bool, ⟨[], []⟩, [], []⟩,
      ⟨false, unit, unit, ⟨[], []⟩, [], [1]⟩]
    claim := unit
    output := unit
    transcript := unit
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .own 0 (.compute .bool (.boolean false)),
    .own 2 (.compute .bool (.boolean true)),
    (if zeroFirst then .sendTo 0 1 .bool 1 else .sendTo 2 1 .bool 0),
    (if zeroFirst then .sendTo 2 1 .bool 1 else .sendTo 0 1 .bool 2)] [7, 6, 1, 4]

example : ofProgram (gathering true) [1] (channelsOf ·.body) =
    some [(Core.receiveFrom.key, [.parameter 0, .parameter 1]),
     (Core.receiveFrom.key, [.parameter 2, .parameter 1])] := by decide +kernel
example : ofProgram (gathering false) [1] (channelsOf ·.body) =
    some [(Core.receiveFrom.key, [.parameter 2, .parameter 1]),
     (Core.receiveFrom.key, [.parameter 0, .parameter 1])] := by decide +kernel

/-- The decision calls the called description's decision on its part of the transcript, and
at the branch opens the transcript's case in the arm that the coin selects. A transcript
whose case is of the other arm is rejected: whoever gives the transcript can give such a
one. -/
def outerDecision : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [schnorr.signature.decision]
  packages := []
  signature := ⟨0, [group, outerTranscript], .bool, ⟨[], []⟩⟩
  body := .mk [
    .compute transcript (.project 0 0),
    .call unit 0 [] [2, 0],
    .compute .bool (.project 2 1),
    .compute (.variant [.tuple [], .tuple [field]]) (.project 3 2),
    .branch (.tuple [.bool]) .boolean 1 [
      .mk [.branch (.tuple [.bool]) .variant 0 [
        .mk [.compute .bool (.boolean false), .compute (.tuple [.bool]) (.tuple [0])] 0,
        ending .reject (.tuple [.bool])]] 0,
      .mk [.branch (.tuple [.bool]) .variant 0 [
        ending .reject (.tuple [.bool]),
        .mk [.compute field (.project 0 0), .compute .bool (.boolean true),
          .compute (.tuple [.bool]) (.tuple [0])] 0]] 0],
    .compute .bool (.project 0 0)] 0

example : decision outer = .ok outerDecision := by kernel_rfl

/-! ## A kind whose length changes with the round

A codeword is an oracle message: its length is a natural of the kind and the type of its items
a family. In a round of a loop its length is written over the round. -/

def codeword : KindDecl where
  key := key% "codeword"
  statics := ⟨1, [.data]⟩
  payload := .sequence (.parameter 0 []) (.parameter 0)
  index := .bounded (.parameter 0)
  answer := .parameter 0 []
  read := Core.sequenceItem.key
  readArgs := ⟨[.parameter 0], [.parameter 0 []]⟩

/-- The length at a round: two to the size of the last codeword and the rounds after it. -/
def lengthAt : Size := Size.two ((Size.parameter 0).add (.index 1))

/-- What is sent at the round and the handle that the send binds: the kind's declared types at
the static arguments of the use. The handle keeps the arguments, so a query through it is
typed at the round's length. -/
example :
    (codeword.operation .send).parameters.map (Ty.instantiate [lengthAt] [field]) =
      [.sequence field lengthAt] := rfl
example :
    Ty.instantiate [lengthAt] [field] (codeword.operation .send).reply =
      .handle key% "codeword" [lengthAt] [field] := rfl
example :
    ((codeword.operation .query).parameters.map (Ty.instantiate [lengthAt] [field]),
        Ty.instantiate [lengthAt] [field] (codeword.operation .query).reply) =
      ([.handle key% "codeword" [lengthAt] [field], .bounded lengthAt], field) := rfl

/-- A handle at a round, with the round's two naturals given: every function on written types
goes into a handle's arguments. Written over the rounds after, the handle is in scope under
the two public naturals of a round, and not under one. -/
example :
    (Ty.handle key% "codeword" [lengthAt] [field]).atRound (.literal 2) (.literal 3) =
      .handle key% "codeword" [Size.two ((Size.parameter 0).add (.literal 3))] [field] := rfl
example : (Ty.handle key% "codeword" [lengthAt] [field]).wellScoped 1 [] 2 = true := rfl
example : (Ty.handle key% "codeword" [lengthAt] [field]).wellScoped 1 [] 1 = false := rfl
example : (Ty.handle key% "codeword" [lengthAt] [field]).wellScoped 0 [] 2 = false := rfl

/-- Two handles of one kind at different lengths are different types, and the comparison of
written types is decided by evaluation. -/
example :
    Ty.handle key% "codeword" [.literal 8] [field] ≠ Ty.handle key% "codeword" [.literal 4] [field] := by
  decide

/-- The three operations of a kind and a declared operation never share a name. -/
example : (codeword.operation .query).key ≠ OperationKey.declared key% "codeword" := by decide

/-- The linked loop: the generic definition at the family of tables, its step filled. -/
def linked (iterateDigest halveLinked : Digest) : Linked :=
  ⟨iterateDigest, 0, [tables], [], [⟨halveLinked, []⟩], [], []⟩

end

end QuodTests.Description.Thread
