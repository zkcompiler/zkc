module

public import Quod.Store.Link
public import Quod.Datum.Scheme
public import Quod.Description.Project

/-!
Examples that go through every boundary of the datum: a three-move protocol with its check,
and the programs that projection gives for it; a generic loop whose slot's type mentions a
family of the definition, with a concrete definition that fills it at a family whose items
halve; a description with a loop that carries a public claim and a private table; a
description that calls another and branches among everyone.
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

/-! What the three functions of `Quod.Description.Project` give for this description. -/

example : schnorr.body.transcript = schnorr.signature.transcript := rfl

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

example : project schnorr [0] = .ok proverProgram := rfl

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

example : project schnorr [1] = .ok verifierProgram := rfl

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

example : decision schnorr = .ok schnorrDecision := rfl

/-! ## A slot whose type mentions a family -/

/-- The state at step `i` of a run of size `n`: the family's two arguments. -/
def stateAt (size step : NatExpr) : Ty := .parameter 0 [size, step]

/-- `rounds` steps from a state. The step is a slot; its type mentions the family of states.
Naturals: the size and the number of rounds. The step's naturals: the size and the round. -/
def iterate : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := [⟨2, .any⟩]
  interfaces := []
  slots := [⟨2, [stateAt (.parameter 0) (.parameter 1)],
    stateAt (.parameter 0) (.add (.parameter 1) (.literal 1)), ⟨[], []⟩⟩]
  packages := []
  signature := ⟨2, [stateAt (.parameter 0) (.literal 0)], stateAt (.parameter 0) (.parameter 1), ⟨[], []⟩⟩
  body := .mk [
    .loop (.tuple [stateAt (.parameter 0) (.parameter 1), .sequence (.tuple []) (.parameter 1)])
      (.parameter 1) (stateAt (.parameter 0) (.index 0)) 0 (.tuple [])
      (.mk [
        .call (stateAt (.parameter 0) (.add (.index 0) (.literal 1))) 0
          [.parameter 0, .index 0] [0],
        .compute (.tuple []) (.tuple []),
        .compute (.tuple [stateAt (.parameter 0) (.add (.index 0) (.literal 1)), .tuple []])
          (.tuple [1, 0])] 0),
    .compute (stateAt (.parameter 0) (.parameter 1)) (.project 0 0)] 0

/-- `n / 2 ^ i` field elements. -/
def table (size step : NatExpr) : Ty := .sequence field (.div size (.pow (.literal 2) step))

/-- A step that halves a table. The primitive gives `(n / 2 ^ i) / 2` items; the result's type
says `n / 2 ^ (i + 1)`, so the value is recast. -/
def halve : Def where
  vocabulary := ⟨[⟨key% "field", true⟩],
    [⟨key% "table.fold", ⟨1, []⟩, [.sequence field (.parameter 0)],
      .sequence field (.div (.parameter 0) (.literal 2)), false, false⟩], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨2, [table (.parameter 0) (.parameter 1)],
    table (.parameter 0) (.add (.parameter 1) (.literal 1)), ⟨[], []⟩⟩
  body := .mk [
    .compute (.sequence field (.div (.div (.parameter 0) (.pow (.literal 2) (.parameter 1))) (.literal 2)))
      (.function key% "table.fold" ⟨[.div (.parameter 0) (.pow (.literal 2) (.parameter 1))], []⟩ [0]),
    .compute (table (.parameter 0) (.add (.parameter 1) (.literal 1)))
      (.recast (.sequence field
        (.div (.div (.parameter 0) (.pow (.literal 2) (.parameter 1))) (.literal 2))) 0)] 0

/-- The family that the generic loop is linked at: its arguments are the innermost public
naturals, the first outermost. -/
def tables : Ty := table (.index 1) (.index 0)

/-- The slot's type at the family is, as data, the type of the definition that fills it: the
parameters and the result. The slot's own naturals stay. -/
example :
    iterate.slots.map (fun slot =>
        (slot.parameters.map (Ty.instantiate [.parameter 0, .parameter 1] [tables]),
          Ty.instantiate [.parameter 0, .parameter 1] [tables] slot.result)) =
      [(halve.signature.parameters, halve.signature.result)] := rfl

/-- In `halve`, the primitive's declared result at the static argument of the use is the type
that the first statement binds; it is not the declared result of `halve`, which is why the
second statement recasts. -/
example :
    Ty.instantiate [.div (.parameter 0) (.pow (.literal 2) (.parameter 1))] []
        (.sequence field (.div (.parameter 0) (.literal 2))) =
      .sequence field (.div (.div (.parameter 0) (.pow (.literal 2) (.parameter 1))) (.literal 2)) :=
  rfl

/-! ## Rounds: a loop of a description

Rounds of a sum check, at the boundaries. The naturals are the size `n` and the number of
rounds `r`. The claim is carried publicly; the prover's table, whose size halves, is carried
by the prover alone. Each round the prover sends a message, the verifier a coin, a check is
told, and everyone computes the next claim. -/

def pair : Ty := .tuple [field, field]

def roundsTranscript : Ty := .tuple [.sequence pair (.parameter 1)]

def rounds : Description where
  vocabulary := ⟨[⟨key% "field", true⟩],
    [function key% "field.mul" [field, field] field,
      ⟨key% "round.message", ⟨1, []⟩, [.sequence field (.parameter 0)], field, false, false⟩],
    [], []⟩
  families := []
  interfaces := []
  slots := [⟨0, [field, field], .bool, ⟨[], []⟩⟩, halve.signature]
  packages := []
  protocols := []
  signature := {
    naturals := 2
    roles := [
      ⟨false, table (.parameter 0) (.literal 0), table (.parameter 0) (.parameter 1),
        ⟨[], []⟩, [Core.send.key], []⟩,
      ⟨true, unit, unit, ⟨[], []⟩, [Core.coin.key], []⟩]
    claim := field
    output := field
    transcript := roundsTranscript
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .loop (.parameter 1)
      [⟨.everyone, field, 2⟩, ⟨.roles [0], table (.parameter 0) (.index 0), 1⟩]
      (.mk [
        .own 0 (.compute field (.function key% "round.message"
          ⟨[.div (.parameter 0) (.pow (.literal 2) (.index 0))], []⟩ [0])),
        .send 0 field 0,
        .coin 1 field,
        .tell 0 [] [4, 1],
        .shared (.compute field (.function key% "field.mul" noStatics [1, 0])),
        .own 0 (.call (table (.parameter 0) (.add (.index 0) (.literal 1))) 1
          [.parameter 0, .index 0] [4])] [1, 0]),
    .shared (.compute unit (.tuple []))] [3, 2, 0]

example : rounds.body.transcript = rounds.signature.transcript := rfl

/-- The verifier's program: its loop carries the claim and not the table, and gives the
round's transcript as the item. -/
def roundsVerifier : Def where
  vocabulary := rounds.vocabulary
  families := []
  interfaces := []
  slots := rounds.slots
  packages := []
  signature := ⟨4, [field, unit], .tuple [roundsTranscript, field, .tuple [unit]],
    [Core.coin.key, Core.receive.key]⟩
  body := .mk [
    .compute (.tuple [field]) (.tuple [1]),
    .loop (.tuple [.tuple [field], .sequence pair (.parameter 1)]) (.parameter 1)
      (.tuple [field]) 0 pair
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
    .compute (.sequence pair (.parameter 1)) (.project 2 1),
    .compute unit (.tuple []),
    .compute roundsTranscript (.tuple [1]),
    .compute (.tuple [unit]) (.tuple [1]),
    .compute (.tuple [roundsTranscript, field, .tuple [unit]]) (.tuple [1, 4, 0])] 0

example : project rounds [1] = .ok roundsVerifier := rfl

/-- The decision: it reads the sequence of the rounds' transcripts, and in each round the
round's transcript by position, calls the check and computes the next claim. -/
def roundsDecision : Def where
  vocabulary := rounds.vocabulary
  families := []
  interfaces := []
  slots := rounds.slots
  packages := []
  signature := ⟨2, [field, roundsTranscript], field, ⟨[], []⟩⟩
  body := .mk [
    .compute (.sequence pair (.parameter 1)) (.project 0 0),
    .compute (.tuple [field]) (.tuple [2]),
    .loop (.tuple [.tuple [field], .sequence unit (.parameter 1)]) (.parameter 1)
      (.tuple [field]) 0 unit
      (.mk [
        .compute field (.project 0 0),
        .compute pair (.function key% "sequence.get" ⟨[.parameter 1, .index 0], [pair]⟩ [3]),
        .compute field (.project 0 0),
        .compute field (.project 1 1),
        .call .bool 0 [] [3, 1],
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

example : decision rounds = .ok roundsDecision := rfl

/-- The prover's loop carries the claim and the table, whose type mentions the round. -/
example :
    (project rounds [0]).map (·.signature) =
      .ok ⟨4, [field, table (.parameter 0) (.literal 0)],
        .tuple [roundsTranscript, field, .tuple [table (.parameter 0) (.parameter 1)]],
        [Core.send.key, Core.getCoin.key]⟩ := rfl

/-- The item of a sequence, as the decision uses it in a round: the declared types at the
statics of the use are the sequence's type as the round sees it and the round's transcript. -/
example :
    Core.sequenceGet.parameters.map
        (Ty.instantiate [.parameter 1, .index 0] [.tuple [field, .bounded (.index 0)]]) =
      [.sequence (.tuple [field, .bounded (.index 0)]) (.parameter 1)] := rfl
example :
    Ty.instantiate [.parameter 1, .index 0] [.tuple [field, .bounded (.index 0)]]
        Core.sequenceGet.result = .tuple [field, .bounded (.index 0)] := rfl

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
    .call 0 [] [0, 1] 2 [1, 0] unit [unit, unit] transcript,
    .coin 1 .bool,
    .branch .everyone .boolean 0 [⟨.everyone, .bool⟩, ⟨.roles [0], field⟩] [
      .mk [.shared (.compute .bool (.boolean false))] [0, 6],
      .mk [.send 0 field 5, .shared (.compute .bool (.boolean true))] [0, 1]]] [1, 0, 5]

example : outer.body.transcript = outer.signature.transcript := rfl

/-- A program's slots are the description's and then one for each call: here the called
description's program for the same roles, and for the decision its decision. -/
example : (project outer [0]).map (·.slots) =
    .ok [schnorr.signature.program (RoleSet.of schnorr.signature [0])] := rfl
example : (project outer [0]).map (·.slots) = (project schnorr [0]).map ([·.signature]) := rfl
example : (decision outer).map (·.slots) = (decision schnorr).map ([·.signature]) := rfl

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
    some [Core.sample.key, Core.send.key, Core.coin.key, Core.send.key] := by decide
example : ofProgram schnorr [0, 1] (·.signature.interface) =
    some [Core.sample.key, Core.send.key, Core.coin.key] := by decide

-- For every set of roles, the interface is what the body performs: no exchange is declared
-- that the program does not perform.
example : [[], [0], [1], [0, 1]].all (interfaceIsPerformed schnorr) = true := by decide

-- No role: the program only hears.
example : ofProgram schnorr [] (·.signature.interface) =
    some [Core.receive.key, Core.getCoin.key] := by decide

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
  body := .mk [.call 0 [] [0, 1] 3 [2, 1] unit [unit, unit] transcript] [2, 1, 0, 3]

-- Roles 0 and 1 are all the roles of the called description. Whether a third role listens
-- or not, they call the same program of it.
example : (project watched [0, 1]).map (·.slots) =
    (project schnorr [0, 1]).map ([·.signature]) := rfl
example : (project watched [0, 1, 2]).map (·.slots) =
    (project schnorr [0, 1]).map ([·.signature]) := rfl
example : ofProgram watched [0, 1] (·.slots.map (·.interface)) =
    some [⟨[Core.sample.key, Core.send.key, Core.coin.key], []⟩] := by decide

-- The third role's slot is the called description's program of no role.
example : (project watched [2]).map (·.slots) = (project schnorr []).map ([·.signature]) := rfl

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
      .call 0 [] [0, 0] 4 [3, 0] unit [unit, unit] transcript] [2, 1, 5, 4] }

-- Every set of roles has a program. Role 0 calls the called description's program of both
-- its roles; a role that plays none calls its program of no role.
example : [[], [0], [1], [2], [0, 1], [0, 1, 2]].all
    (fun roles => (project alone roles).toOption.isSome) = true := by decide
example : (project alone [0]).map (·.slots) = (project schnorr [0, 1]).map ([·.signature]) := rfl
example : (project alone [1]).map (·.slots) = (project schnorr []).map ([·.signature]) := rfl
example : ofProgram alone [0] (·.signature.interface) =
    some [Core.sample.key, Core.send.key, Core.coin.key] := by decide

/-- The naturals of the calls of a body. -/
def callNaturals : Body → List (List NatExpr)
  | .mk statements _ => statements.filterMap fun
    | .call _ _ naturals _ => some naturals
    | _ => none

-- The called program gets the addresses of the roles that play its own.
example : ofProgram watched [0, 1] (callNaturals ·.body) =
    some [[.parameter 0, .parameter 1]] := by decide
example : ofProgram alone [0] (callNaturals ·.body) =
    some [[.parameter 0, .parameter 0]] := by decide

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
def channelsOf : Body → List (OperationKey × List NatExpr)
  | .mk statements _ => statements.filterMap fun
    | .op _ key statics _ => some (key, statics.naturals)
    | _ => none

example : ofProgram (delivery false) [0] (channelsOf ·.body) =
    some [(Core.sendTo.key, [.parameter 0, .parameter 1]),
     (Core.sendTo.key, [.parameter 0, .parameter 2])] := by decide
example : ofProgram (delivery true) [0] (channelsOf ·.body) =
    some [(Core.sendTo.key, [.parameter 0, .parameter 2]),
     (Core.sendTo.key, [.parameter 0, .parameter 1])] := by decide
example : ofProgram (delivery false) [1] (channelsOf ·.body) =
    some [(Core.receiveFrom.key, [.parameter 0, .parameter 1])] := by decide

-- The dealer and the first receiver together: the send between them is a binding, the other
-- stays on its channel.
example : ofProgram (delivery false) [0, 1] (channelsOf ·.body) =
    some [(Core.sendTo.key, [.parameter 0, .parameter 2])] := by decide

-- All three: no operation is left.
example : ofProgram (delivery false) [0, 1, 2] (channelsOf ·.body) = some [] := by decide

example : [[], [0], [1], [2], [0, 1], [1, 2], [0, 1, 2]].all
    (interfaceIsPerformed (delivery false)) = true := by decide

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
     (Core.receiveFrom.key, [.parameter 2, .parameter 1])] := by decide
example : ofProgram (gathering false) [1] (channelsOf ·.body) =
    some [(Core.receiveFrom.key, [.parameter 2, .parameter 1]),
     (Core.receiveFrom.key, [.parameter 0, .parameter 1])] := by decide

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

example : decision outer = .ok outerDecision := rfl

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

/-- The length at a round: the size halved once for each round before it. -/
def lengthAt : NatExpr := .div (.parameter 0) (.pow (.literal 2) (.index 0))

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

/-- A handle at the round, moved under one more binder and with the size given: every function
on written types goes into a handle's arguments. -/
example :
    (Ty.handle key% "codeword" [lengthAt] [field]).atIndex (.literal 3) =
      .handle key% "codeword" [.div (.parameter 0) (.pow (.literal 2) (.literal 3))] [field] := rfl
example : (Ty.handle key% "codeword" [lengthAt] [field]).wellScoped 1 [] 1 = true := rfl
example : (Ty.handle key% "codeword" [lengthAt] [field]).wellScoped 1 [] 0 = false := rfl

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
